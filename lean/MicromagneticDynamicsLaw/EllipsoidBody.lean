-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix ContDiff
namespace MicromagneticDynamicsLaw.Ellipsoid

/-- Open ellipsoid in principal coordinates. -/
def body (a b c : ℝ) : Set Vec :=
  {x | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 + (x 2 / c) ^ 2 < 1}

theorem body_open (a b c : ℝ) : IsOpen (body a b c) := by
  unfold body
  exact isOpen_lt (by fun_prop) continuous_const

theorem body_nonempty (a b c : ℝ) : (body a b c).Nonempty := by
  exact ⟨0, by simp [body]⟩

variable {a b c μ₀ Ms γe T : ℝ} {Ω : Set Vec} {N : Demag}

theorem body_bounded (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Bornology.IsBounded (body a b c) := by
  apply (Metric.isBounded_closedBall (x := (0 : Vec)) (r := √(a ^ 2 + b ^ 2 + c ^ 2))).subset
  intro x hx
  change (x 0 / a) ^ 2 + (x 1 / b) ^ 2 + (x 2 / c) ^ 2 < 1 at hx
  have h {r s : ℝ} (hs : 0 < s) (hr : (r / s) ^ 2 ≤ 1) : r ^ 2 ≤ s ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), one_mul] at hr
    exact hr
  have hx₀ := h (r := x 0) ha (by linarith [sq_nonneg (x 1 / b), sq_nonneg (x 2 / c)])
  have hx₁ := h (r := x 1) hb (by linarith [sq_nonneg (x 0 / a), sq_nonneg (x 2 / c)])
  have hx₂ := h (r := x 2) hc (by linarith [sq_nonneg (x 0 / a), sq_nonneg (x 1 / b)])
  rw [Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    ← real_inner_self_eq_norm_sq, dot_three, ← sq, ← sq, ← sq]
  exact add_le_add (add_le_add hx₀ hx₁) hx₂

theorem body_volume_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < volume.real (body a b c) := by
  have hh : 0 < volume (body a b c) := (body_open a b c).measure_pos volume (body_nonempty a b c)
  exact ENNReal.toReal_pos hh.ne' (body_bounded ha hb hc).measure_lt_top.ne

theorem spin_smooth (T : ℝ) : ContDiff ℝ ∞ (spin T) := by
  unfold spin meridian
  fun_prop

theorem velocity_smooth (T : ℝ) : ContDiff ℝ ∞ (velocity T) := by
  unfold velocity forward
  fun_prop

/-- Uniform spins and velocities have zero spatial derivative, hence zero
exchange density and zero normal derivative in every direction. -/
theorem spatial_derivative (u : ℝ → Vec) (t : ℝ) (x : Vec) :
    HasFDerivAt (uniform u t) (0 : Vec →L[ℝ] Vec) x :=
  hasFDerivAt_const _ _

/-- The spatial gradients of the spin and its time derivative vanish identically. -/
theorem spatial_gradient (u : ℝ → Vec) (t : ℝ) :
    fderiv ℝ (uniform u t) = fun _ => (0 : Vec →L[ℝ] Vec) :=
  funext fun x => (spatial_derivative u t x).fderiv

theorem finite_volume (hV : 0 < volume.real Ω) : IsFiniteMeasure (volume.restrict Ω) := by
  apply isFiniteMeasure_restrict.mpr
  intro ht
  simp [measureReal_def, ht] at hV

/-- Inclusion of constant spins into spatial L² on Ω. -/
def uniformL2 (hV : 0 < volume.real Ω) : Vec →L[ℝ] Lp Vec 2 (volume.restrict Ω) := by
  letI := finite_volume hV
  exact Lp.constL 2 (volume.restrict Ω) ℝ

theorem uniformL2_repr (hV : 0 < volume.real Ω) (u : ℝ → Vec) (t : ℝ) :
    (uniformL2 hV (u t) : Vec → Vec) =ᵐ[volume.restrict Ω] uniform u t := by
  let _ := finite_volume hV
  exact Lp.coeFn_const 2 (volume.restrict Ω) (u t)

theorem uniformL2_derivative (hV : 0 < volume.real Ω) (T t : ℝ) :
    HasDerivAt (fun s => uniformL2 hV (spin T s)) (uniformL2 hV (velocity T t)) t :=
  (uniformL2 hV).hasFDerivAt.comp_hasDerivAt t (spin_derivative T t)

theorem uniformL2_memLp (hV : 0 < volume.real Ω) {u : ℝ → Vec} (hu : Continuous u)
    (T : ℝ) (p : ENNReal) :
    MemLp (fun t => uniformL2 hV (u t)) p (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  have hc : Continuous (fun t => uniformL2 hV (u t)) := (uniformL2 hV).continuous.comp hu
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-- Time integrability of the spatial L² fields. The gradient terms in the
corresponding first-order spatial norms are zero by `spatial_gradient`. -/
theorem spin_regularity (hV : 0 < volume.real Ω) (T : ℝ) :
    MemLp (fun t => uniformL2 hV (spin T t)) ⊤ (volume.restrict (Set.Icc (0 : ℝ) T)) ∧
    MemLp (fun t => uniformL2 hV (velocity T t)) 2 (volume.restrict (Set.Icc (0 : ℝ) T)) :=
  ⟨uniformL2_memLp hV (spin_smooth T).continuous T ⊤,
    uniformL2_memLp hV (velocity_smooth T).continuous T 2⟩

/-- The uniform interior field law for ellipsoids, stated only on constant
unit magnetizations. No value of the field outside the body is prescribed. -/
def UniformDemagLaw (Ω : Set Vec) (N : Demag) (Ms : ℝ)
    (Hd : (Vec → Vec) → Vec → Vec) : Prop :=
  ∀ m : Vec, ‖m‖ = 1 → ∀ x ∈ Ω, Hd (fun _ => m) x = internal N Ms m

/-- Stray-field energy given by the interior pairing. -/
def demagEnergy (Ω : Set Vec) (μ₀ Ms : ℝ) (Hd : (Vec → Vec) → Vec → Vec)
    (m : Vec → Vec) : ℝ :=
  -(μ₀ * Ms / 2) * ∫ x in Ω, ⟪m x, Hd m x⟫

variable {Hd : (Vec → Vec) → Vec → Vec}

theorem UniformDemagLaw.energy_eq (h : UniformDemagLaw Ω N Ms Hd)
    (hΩ : MeasurableSet Ω) (μ₀ : ℝ) {m : Vec} (hm : ‖m‖ = 1) :
    demagEnergy Ω μ₀ Ms Hd (fun _ => m) = energy N μ₀ Ms (volume.real Ω) m := by
  have he : (∫ x in Ω, ⟪m, Hd (fun _ => m) x⟫) = ∫ _x in Ω, ⟪m, internal N Ms m⟫ := by
    apply setIntegral_congr_fun hΩ
    intro x hx
    exact congrArg (fun z : Vec => ⟪m, z⟫) (h m hm x hx)
  rw [demagEnergy, he, setIntegral_const, smul_eq_mul, energy, internal, inner_neg_right,
    real_inner_smul_right]
  ring

theorem UniformDemagLaw.energy_change (h : UniformDemagLaw Ω N Ms Hd)
    (hΩ : MeasurableSet Ω) (μ₀ : ℝ) (hT : 0 < T) :
    demagEnergy Ω μ₀ Ms Hd (uniform (spin T) T) -
      demagEnergy Ω μ₀ Ms Hd (uniform (spin T) 0) = 0 := by
  unfold uniform
  rw [h.energy_eq hΩ μ₀ (spin_unit T T), h.energy_eq hΩ μ₀ (spin_unit T 0)]
  exact Ellipsoid.energy_change N μ₀ Ms _ hT

/-- The field-only Gilbert equation with the supplied interior field, at
each point in the body and with the actual time derivative of the spin. -/
theorem UniformDemagLaw.gilbert (h : UniformDemagLaw Ω N Ms Hd) (hμ : 0 < μ₀)
    (hγ : 0 < γe) (α T t : ℝ) {x : Vec} (hx : x ∈ Ω) :
    Gilbert (uniform (spin T) t x) (deriv (fun s => uniform (spin T) s x) t) 0
      (uniform (pulse N Ms α (μ₀ * γe) T) t x + Hd (uniform (spin T) t) x)
      0 α 0 (μ₀ * γe) 0 := by
  unfold uniform
  rw [h (spin T t) (spin_unit T t) x hx, (spin_derivative T t).deriv]
  exact Ellipsoid.gilbert N Ms α (mul_pos hμ hγ).ne' T t

end MicromagneticDynamicsLaw.Ellipsoid
