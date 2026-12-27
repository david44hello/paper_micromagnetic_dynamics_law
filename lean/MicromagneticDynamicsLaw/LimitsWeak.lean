-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsJoint
public import MicromagneticDynamicsLaw.WallLimits

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {J : Noether.TestSpace ν}

/-- The actual internal energy shift for a film. -/
def shift (m : Path ν T) (F : Noether.Film ν K) (H : ℝ) :=
  m.change F / (m.load H * T)

/-- Integrated weak inequality on the unnormalized time interval. -/
def Dissipates (m : Path ν T) (F : Noether.Film ν K) (α s H : ℝ) :=
  m.change F + α * s * (T * m.dissipation) ≤ m.load H * (T * m.speed)

omit [CompleteSpace K] in
theorem weak_of_energy (g : Geometry m) (hH : 0 < H)
    (hb : s * m.phase + α * s * m.correlation = m.load H)
    (hd : Dissipates m F α s H) : Weak m α s H (shift m F H) := by
  have hf := g.load_pos hH
  have hT := g.positive
  have he : m.load H * shift m F H = m.change F / T := by
    rw [shift, ← div_div, mul_div_assoc', mul_div_cancel₀ _ hf.ne']
  refine ⟨g,hb,?_⟩
  rw [mul_sub, he]
  apply le_of_mul_le_mul_left _ hT
  rw [mul_sub, mul_div_cancel₀ _ hT.ne']
  unfold Dissipates at hd
  linarith only [hd]

/-- Theorem 1.1(b) on the same weak window used in Theorem 1.2. -/
theorem Weak.pure_field [IsFiniteMeasure ν] (h : Weak m α s H δ)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) :
    let B := m.load H
    let f := floorValue α s B m.stiffness m.phase
    let base := α / (1+α^2) * (B / (s*m.stiffness))
    base ≤ f ∧ f ≤ m.speed - δ ∧
    (f = base ↔ s * m.phase = B / (1+α^2)) ∧
    (m.speed - δ = f ↔ loss m α s H δ = 0 ∧
      ∃ c b : ℝ, ∀ᵐ z ∂filmMeasure T ν,
        m.p z = (-c) • m.x z + b • MicromagneticDynamicsLaw.J (m.q.m z) (m.x z)) := by
  have hx : m.x ≠ 0 := by
    intro hz
    have := h.positive_pair.1
    simp [Path.stiffness,hz] at this
  obtain ⟨hl,he⟩ := mobility m.x m.p α s (m.load H) (m.speed - δ) ha hs (h.load_pos hH)
    hx h.dx h.force h.energy
  obtain ⟨hb,hb'⟩ := second_equality _ _ _ _ m.phase ha hs (h.load_pos hH) h.positive_pair.1
  exact ⟨hb,hl,hb',he⟩

def besselError (m : Path ν T) (c b : ℝ) :=
  meanSquare T ν (fun z => m.p z + c • m.x z - b • MicromagneticDynamicsLaw.J (m.q.m z) (m.x z))

theorem besselError_eq (m : Path ν T) (hT : 0 < T) (c b : ℝ) :
    besselError m c b = ‖m.p + c • m.x - b • m.q.turn m.x‖ ^ 2 := by
  apply meanSquare_eq hT
  filter_upwards [Lp.coeFn_sub (m.p + c • m.x) (b • m.q.turn m.x),
    Lp.coeFn_add m.p (c • m.x), Lp.coeFn_smul c m.x, Lp.coeFn_smul b (m.q.turn m.x),
    m.q.turn_ae m.x] with z h1 h2 h3 h4 h5
  simp only [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, h5]

variable {ι : Type*} {t : ι → ℝ} {M : ∀ i, Path ν (t i)} {l : Filter ι}
  {d : ι → ℝ} {X W V P D u cap B : ℝ}

omit [CompleteSpace K] in
theorem shift_limit (H : ℝ) (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0)) :
    Tendsto (fun i => shift (M i) F H) l (𝓝 0) := by
  simpa only [shift, Path.load, Path.Sarea, div_div, zero_div, mul_comm (t _)]
    using he.div_const (2 * ν.real univ * H)

variable [l.NeBot]

/-- No width limit is needed for the general non-aligned mobility law. -/
theorem weak_pure_limit [IsFiniteMeasure ν] (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : ∀ᶠ i in l, Weak (M i) α s H (d i))
    (hd : Tendsto d l (𝓝 0)) (hX : 0 < X)
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hp : Tendsto (fun i => (M i).phase) l (𝓝 P))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    let Fz := 2 * ν.real univ * H
    let f := floorValue α s Fz X P
    let base := α / (1+α^2) * (Fz / (s*X))
    base ≤ f ∧ f ≤ V ∧ (f = base ↔ s * P = Fz / (1+α^2)) ∧
    (V = f ↔ Tendsto (fun i => loss (M i) α s H (d i)) l (𝓝 0) ∧
      Tendsto (fun i => besselError (M i) ((Fz-s*P)/(α*s)/X) (P/X)) l (𝓝 0)) := by
  intro Fz f base
  have hA : 0 < ν.real univ := h.exists.choose_spec.area
  have hf : 0 < Fz := by unfold Fz; positivity
  obtain ⟨hb,hb'⟩ := second_equality _ _ _ _ P ha hs hf hX
  refine ⟨hb, floor_limit ha hs hf hv hd hx hp hX (h.mono fun _ hi => hi.floor ha hs hH),hb',?_⟩
  have he := mobility_equality_limit (ν := fun i => filmMeasure (t i) ν)
    (fun i => (M i).q) (fun i => (M i).x) (fun i => (M i).p)
    (fun i => (M i).speed) d α s Fz X P V ha hs hf hX
    (h.mono fun _ hi => hi.dx) (h.mono fun _ hi => hi.force)
    (h.mono fun _ hi => hi.energy) hv hd hx hp
  refine he.trans (and_congr Iff.rfl (tendsto_congr' ?_))
  filter_upwards [h] with i hi
  exact (besselError_eq _ hi.positive _ _).symm

/-- The long-time torque ceiling requires neither a phase nor a
stiffness limit. Here τ is the weak azimuthal torque. -/
theorem weak_capacity_limit (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {τ : ι → ℝ} (h : ∀ᶠ i in l, Weak (M i) α s H (d i) ∧ Rotation (M i) α s (τ i))
    (hd : Tendsto d l (𝓝 0)) (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V))
    (ht : Tendsto (fun i => τ i / (2 * ν.real univ * s)) l (𝓝 B)) (hc : |B| ≤ cap) :
    V^2 + (V - B)^2 / α^2 ≤ H * W / (2*s) / α * V ∧
    0 ≤ V ∧ V ≤ envelope α (H * W / (2*s)) cap := by
  refine quadratic_limit ha hv ht hd ((hw.const_mul H).div_const (2*s)) ?_ hc ?_
  · filter_upwards [h] with i hi
    have hw' : 0 ≤ (M i).width := div_nonneg (sq_nonneg _) hi.1.area.le
    exact div_nonneg (mul_nonneg hH.le hw') (by positivity)
  · exact h.mono fun _ hi => hi.1.quadratic ha hs hi.2

/-- Weak current drive, without an inner-variation identity. The sign
and both implications only use the dissipative inequality and flux bound. -/
theorem weak_pinning (ha : 0 < α)
    (h : ∀ᶠ i in l, 0 < (M i).Sarea ∧
      α * (M i).dissipation ≤ -u * (M i).phase - d i)
    (he : Tendsto d l (𝓝 0)) (hp : Tendsto (fun i => (M i).phase) l (𝓝 P))
    (hd : Tendsto (fun i => (M i).dissipation) l (𝓝 D))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    u * P ≤ 0 ∧ (P = 0 → D = 0) ∧ (D = 0 → V = 0) := by
  have hA : 0 < ν.real univ := h.exists.choose_spec.1
  apply pinning α u P D W _ V ha hA (ge_of_tendsto hd (.of_forall fun _ => sq_nonneg _))
  · simpa only [sub_zero] using le_of_tendsto_of_tendsto (hd.const_mul α)
      ((hp.const_mul (-u)).sub he) (h.mono fun _ hi => hi.2)
  · exact le_of_tendsto_of_tendsto ((hv.const_mul (2*ν.real univ)).pow 2)
      ((hw.const_mul (ν.real univ)).mul hd)
      (h.mono fun i hi => (M i).axis.flux_bound _ _ hi.1)

/-- Adding the driven force balance gives the quantitative phase ceiling. -/
theorem weak_current_limit (ha : 0 < α) (hs : 0 < s)
    (h : ∀ᶠ i in l, 0 < (M i).Sarea ∧ (M i).q.Tangent (M i).x ∧
      α * (M i).dissipation ≤ -u * (M i).phase - d i ∧
      s * (M i).phase + α * s * (M i).correlation = 0)
    (he : Tendsto d l (𝓝 0)) (hp : Tendsto (fun i => (M i).phase) l (𝓝 P))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hd : Tendsto (fun i => (M i).dissipation) l (𝓝 D))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    u * P ≤ 0 ∧ |P| ≤ α / (1 + α^2) * |u| * X ∧ (P = 0 → D = 0) ∧ (D = 0 → V = 0) := by
  have hA : 0 < ν.real univ := h.exists.choose_spec.1
  refine adiabatic_limit ha hs hA hp hx hd hw hv he
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ => sq_nonneg _)
    (h.mono fun _ hi => hi.2.2.1) (h.mono fun i hi => (M i).axis.flux_bound _ _ hi.1) ?_
  filter_upwards [h] with i hi
  refine ⟨_,hi.2.2.2,?_⟩
  simpa only [Path.correlation,Path.phase,Path.stiffness,Path.dissipation,neg_sq] using
    (M i).q.bessel (M i).x (M i).p hi.2.1

end MicromagneticDynamicsLaw.Limits
