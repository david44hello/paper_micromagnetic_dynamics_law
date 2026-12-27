-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Chiral
public import MicromagneticDynamicsLaw.Inputs.Published

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Chiral

open Set Real

def transform (u : ℝ) := ∫ t in u..1, Real.sqrt (1 - t ^ 2)

theorem transform_derivative (u : ℝ) :
    HasDerivAt transform (-Real.sqrt (1 - u ^ 2)) u := by
  have hc : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable u 1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem transform_eq (θ : ℝ) (hθ : θ ∈ Icc 0 π) :
    transform (cos θ) = (θ - sin (2*θ)/2) / 2 := by
  have hc : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) := by fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := θ)
    (f := cos) (f' := fun x => -sin x) (fun x _ => hasDerivAt_cos x)
    continuous_sin.neg.continuousOn hc
  have he : (∫ x in (0:ℝ)..θ, ((fun t : ℝ => Real.sqrt (1 - t ^ 2)) ∘ cos) x *
      -sin x) = ∫ x in (0:ℝ)..θ, -(sin x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hθ.1] at hx
    have hs := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hθ.2)
    simp only [Function.comp_apply, ← sin_sq, sqrt_sq hs]
    ring
  rw [he, intervalIntegral.integral_neg, integral_sin_sq, cos_zero, sin_zero] at h
  unfold transform
  rw [intervalIntegral.integral_symm, ← h, sin_two_mul]
  ring

/-- Normal directional weight, with a zero value on the zero-gradient set. -/
def weight {Ω : Set Vec} (w grad : Field (volume.restrict Ω)) (x : Vec) :=
  if ‖grad x‖ = 0 then (0 : ℝ) else ‖w x‖ / ‖grad x‖

def levels (Ω : Set Vec) (g : Vec → ℝ) (w grad : Field (volume.restrict Ω)) (t : ℝ) :=
  ∫ x in Ω ∩ {r | g r = t}, weight w grad x ∂Published.area

/-- Theorem 1.2(d), for a precisely represented axial component on the
fundamental cell. The input d in the coarea formula is given by the Sobolev
chain rule for the transform, and w is the planar part of grad. -/
theorem coarea_bound {Ω : Set Vec} {q : Spin (volume.restrict Ω)} (a : Axis q)
    (w grad : Field (volume.restrict Ω)) (Di Db : ℝ)
    (hm : ∀ᵐ r ∂volume.restrict Ω, ‖w r‖ ≤ ‖grad r‖)
    (hco : Published.WeightedCoarea Ω (fun x => transform ⟪a.z, q.m x⟫)
      (fun x => Real.sqrt (1 - ⟪a.z, q.m x⟫ ^ 2) * ‖grad x‖) (Ioc 0 (π/2))) :
    let A := levels Ω (fun x => transform ⟪a.z, q.m x⟫) w grad
    IntegrableOn A (Ioc 0 (π/2)) ∧
      |a.torque Di Db w| ≤ 2 * Real.sqrt (Di ^ 2 + Db ^ 2) * ∫ t in Ioc 0 (π/2), A t := by
  have hi : Integrable (fun r => ‖a.rot r‖ * ‖w r‖) (volume.restrict Ω) :=
    (Lp.memLp a.rot).norm.integrable_mul (Lp.memLp w).norm
  have hwt : Measurable (weight w grad) := by
    have hw := (Lp.stronglyMeasurable w).measurable
    have hg := (Lp.stronglyMeasurable grad).measurable
    exact Measurable.ite (measurableSet_eq_fun hg.norm measurable_const)
      measurable_const (hw.norm.div hg.norm)
  have hn : ∀ x, 0 ≤ weight w grad x := by intro x; unfold weight; split <;> positivity
  have he : (fun r => ‖a.rot r‖ * ‖w r‖) =ᵐ[volume.restrict Ω]
      fun x => weight w grad x * (Real.sqrt (1 - ⟪a.z, q.m x⟫ ^ 2) * ‖grad x‖) := by
    filter_upwards [hm, a.rot_sq_ae] with r hr hrot
    simp only [weight, ← hrot, Real.sqrt_sq (norm_nonneg _)]
    split
    · next hz =>
        rw [le_antisymm (hr.trans hz.le) (norm_nonneg _), mul_zero, zero_mul]
    · next hz => field_simp
  obtain ⟨ha, hb⟩ := hco _ hwt hn (hi.congr he)
  refine ⟨ha, ?_⟩
  have h := a.directional_bound Di Db w
  rw [integral_congr_ae he, hb] at h
  exact h

theorem constant_area (A : ℝ → ℝ) (S : ℝ)
    (hA : ∀ᵐ t ∂volume.restrict (Ioc 0 (π/2)), A t = S) :
    (∫ t in Ioc 0 (π/2), A t) = π/2 * S := by
  rw [integral_congr_ae hA]
  simp [Real.volume_real_Ioc_of_le (by positivity : 0 ≤ π / 2)]

end MicromagneticDynamicsLaw.Chiral
