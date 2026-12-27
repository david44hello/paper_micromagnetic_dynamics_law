-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.WallLaw
public import MicromagneticDynamicsLaw.Equality
public import MicromagneticDynamicsLaw.Envelope
public import MicromagneticDynamicsLaw.FiniteRoot
public import MicromagneticDynamicsLaw.Joint

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}

/-- Normalized mean of squared pointwise Euclidean norms. -/
def meanSquare (T : ℝ) (ν : Measure S) [SigmaFinite ν] (f : ℝ × ℝ × S → Vec) :=
  (∫ t in (0 : ℝ)..T, ∫ z, ‖f (t,z)‖ ^ 2 ∂Noether.cyl ν) / T

def motion (m : Path ν T) (c : ℝ) :=
  meanSquare T ν (fun z => m.p z + c • m.x z)

def profile (m : Path ν T) (k : ℝ) :=
  meanSquare T ν (fun z => m.x z + k • tangent (m.q.m z) m.axis.z)

theorem meanSquare_eq (hT : 0 < T) (u : Field (filmMeasure T ν))
    {f : ℝ × ℝ × S → Vec} (hf : ∀ᵐ z ∂filmMeasure T ν, u z = f z) :
    meanSquare T ν f = ‖u‖ ^ 2 := by
  have hi : Integrable (fun z => ‖u z‖ ^ 2) (filmMeasure T ν) := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℝ) u u)
  have he : (fun z => ‖u z‖ ^ 2) =ᵐ[filmMeasure T ν] (fun z => ‖f z‖ ^ 2) :=
    hf.mono fun z hz => congrArg (fun v : Vec => ‖v‖ ^ 2) hz
  rw [norm_formula, integral_congr_ae he, window_integral hT (hi.congr he)]
  rfl

theorem motion_eq (hT : 0 < T) (m : Path ν T) (c : ℝ) :
    motion m c = ‖m.p + c • m.x‖ ^ 2 := by
  apply meanSquare_eq hT
  filter_upwards [Lp.coeFn_add m.p (c • m.x), Lp.coeFn_smul c m.x] with z ha hb
  simp only [ha, Pi.add_apply, hb, Pi.smul_apply]

theorem profile_eq (hT : 0 < T) (m : Path ν T) (k : ℝ) :
    profile m k = ‖m.x + k • m.axis.axial‖ ^ 2 := by
  apply meanSquare_eq hT
  filter_upwards [Lp.coeFn_add m.x (k • m.axis.axial), Lp.coeFn_smul k m.axis.axial,
    m.axis.axial_ae] with z ha hb hc
  simp only [ha, Pi.add_apply, hb, Pi.smul_apply, hc]

/-- Integrate a common longitudinal mass even when the shape depends on
both time and transverse position. -/
theorem mean_of_lines [IsFiniteMeasure ν] (hT : 0 < T)
    {f : ℝ × ℝ × S → ℝ} {b : ℝ} (hi : Integrable f (filmMeasure T ν))
    (h : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν,
      Integrable (fun x => f (t,x,y)) → (∫ x, f (t,x,y)) = b) :
    (∫ w, f w ∂filmMeasure T ν) = ν.real univ * b := by
  rw [window_integral hT hi]
  unfold filmMeasure window at hi
  rw [integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hT))
    ENNReal.ofReal_ne_top] at hi
  have he : (∫ t in (0 : ℝ)..T, ∫ z, f (t,z) ∂Noether.cyl ν) =
      ∫ _t in (0 : ℝ)..T, ν.real univ * b := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    apply integral_congr_ae
    filter_upwards [h, hi.prod_right_ae] with t ht ht'
    rw [integral_prod_symm _ ht']
    refine Eq.trans (b := ∫ _ : S, b ∂ν) (integral_congr_ae ?_) ?_
    · filter_upwards [ht, ht'.prod_left_ae] with y hy hy'
      exact hy hy'
    · rw [integral_const, smul_eq_mul]
  rw [he, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_div_cancel_left₀ _ hT.ne']

/-- The wall geometry used for weak solutions. No temporal chain rule,
Robin regularity or power equality is required. -/
structure Geometry (m : Path ν T) : Prop where
  positive : 0 < T
  area : 0 < m.Sarea
  dx : m.q.Tangent m.x
  dt : m.q.Tangent m.p
  ends : m.Ends

/-- Force balance and the weak energy inequality. The parameter δ is the
internal energy change divided by load times window length. -/
structure Weak (m : Path ν T) (α s H δ : ℝ) : Prop extends Geometry m where
  force : s * m.phase + α * s * m.correlation = m.load H
  energy : α * s * m.dissipation ≤ m.load H * (m.speed - δ)

/-- Weak azimuthal balance, with τ the averaged torque. -/
def Rotation (m : Path ν T) (α s τ : ℝ) : Prop :=
  2 * m.Sarea * s * m.speed = τ + α * s * ⟪m.axis.rot, m.p⟫

def loss (m : Path ν T) (α s H δ : ℝ) :=
  defect α s (m.load H) (m.speed - δ) m.dissipation

lemma Geometry.load_pos (g : Geometry m) (hH : 0 < H) : 0 < m.load H :=
  mul_pos (mul_pos (by norm_num) g.area) hH

lemma Weak.loss_nonneg (h : Weak m α s H δ) (hH : 0 < H) : 0 ≤ loss m α s H δ := by
  rw [loss, defect, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ (h.load_pos hH),
    mul_comm (m.speed - δ)]
  exact h.energy

variable [IsFiniteMeasure ν]

theorem Geometry.jump (g : Geometry m) : ⟪m.axis.axial, m.x⟫ = -(2 * m.Sarea) := by
  rw [m.axis.axial_pair m.x g.dx]
  refine (mean_of_lines (b := -2) g.positive (m.axis.axial_integrable m.x g.dx) ?_).trans
    (by unfold Path.Sarea; ring)
  filter_upwards [Path.on_window g.ends] with t ht
  filter_upwards [ht] with y hy
  obtain ⟨f, _, ha, hd, hl, hr⟩ := hy
  intro hi
  exact integrate_trace f _ ha hd hi hl hr

theorem Geometry.compatibility (g : Geometry m) :
    4 * m.Sarea ^ 2 ≤ m.stiffness * (m.Sarea * m.width) :=
  m.axis.stiffness_width _ _ g.area g.jump

theorem Geometry.positive_pair (g : Geometry m) :
    0 < m.stiffness ∧ 0 < m.width := by
  have h : 0 < m.stiffness * (m.Sarea * m.width) :=
    lt_of_lt_of_le (by have := g.area; positivity) g.compatibility
  have hX : 0 ≤ m.stiffness := sq_nonneg _
  have hw := pos_of_mul_pos_right h hX
  exact ⟨pos_of_mul_pos_left h hw.le, pos_of_mul_pos_right hw g.area.le⟩

theorem Geometry.profile_expansion (g : Geometry m) (k : ℝ) :
    profile m k = m.stiffness - 4 * m.Sarea * k + k^2 * (m.Sarea * m.width) := by
  rw [profile_eq g.positive, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm m.axis.axial m.x, g.jump, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, m.axis.axial_norm, ← m.axis.width_formula m.Sarea g.area,
    Path.stiffness, Path.width]
  ring

/-- Exact averaged Modica--Mortola residual, including the normalization by T. -/
theorem Geometry.profile_min (g : Geometry m) :
    profile m (2 / m.width) = m.stiffness - 4 * m.Sarea / m.width := by
  rw [profile_eq g.positive]
  exact m.axis.profile_gap _ _ g.area g.jump

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {J : Noether.TestSpace ν}

omit [IsFiniteMeasure ν] in
theorem geometry_of_regular (h : m.Regular F J) (he : m.Ends) : Geometry m :=
  ⟨h.positive, h.area, (Path.tangent_space_time h).1, (Path.tangent_space_time h).2, he⟩

/-- On regular solutions all weak inputs follow from the equation and
the natural boundary condition. The defect is identically zero. -/
theorem of_regular (h : m.Regular F J) (he : m.Ends) (hH : 0 < H)
    (hd : m.Driven α 0 s 0 H 0 0) :
    let d := m.change F / (m.load H * T)
    Weak m α s H d ∧ Rotation m α s m.torque ∧ loss m α s H d = 0 := by
  have g := geometry_of_regular h he
  have hf := g.load_pos hH
  unfold Path.Driven at hd
  rw [zero_smul] at hd
  obtain ⟨hb,hp,hr⟩ := m.axis.tests _ _ _ _ _ _ _ h.area hd (Path.noether h) g.jump
  rw [Path.power h] at hp
  intro d
  have hd' : m.load H * d = m.change F / T := by
    dsimp only [d]
    rw [← div_div, mul_div_assoc', mul_div_cancel₀ _ hf.ne']
  have hp' : α * s * m.dissipation = m.load H * (m.speed - d) := by
    rw [mul_sub, hd', Path.load, Path.speed, Path.dissipation]
    linarith only [hp]
  refine ⟨⟨g,hb,hp'.le⟩,hr,?_⟩
  rw [loss, defect, div_mul_eq_mul_div, hp', mul_div_cancel_left₀ _ hf.ne', sub_self]

end MicromagneticDynamicsLaw.Limits
