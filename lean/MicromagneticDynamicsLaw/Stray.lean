-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Axis
public import MicromagneticDynamicsLaw.Projection

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : Spin μ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Axis
variable (a : Axis q)

def fixedAxis : Spin μ := ⟨fun _ => a.z, aestronglyMeasurable_const,
  Filter.Eventually.of_forall (fun _ => a.unit)⟩

/-- The part of the spin orthogonal to the fixed axis. -/
def transverse : Field μ := -(a.fixedAxis.turn a.rot)

theorem transverse_ae : ∀ᵐ r ∂μ, a.transverse r = q.m r - ⟪a.z, q.m r⟫ • a.z := by
  filter_upwards [a.fixedAxis.turn_ae a.rot, a.generator,
    Lp.coeFn_neg (a.fixedAxis.turn a.rot)] with r ht hr hn
  exact (show a.transverse r = -(a.fixedAxis.turn a.rot r) by exact hn).trans (by
    rw [ht, hr]; change -J a.z (J a.z _) = _; rw [J_sq _ _ a.unit, neg_neg]; rfl)

theorem transverse_norm : ‖a.transverse‖ = ‖a.rot‖ := by
  have h : a.fixedAxis.Tangent a.rot := by
    filter_upwards [a.generator] with r hr
    change ⟪a.z, a.rot r⟫ = 0
    rw [hr, real_inner_comm, J_orth_left]
  rw [transverse, norm_neg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (a.fixedAxis.isometry _ h)

theorem rot_transverse : ⟪a.rot, a.transverse⟫ = 0 := by
  rw [transverse, inner_neg_right, a.fixedAxis.orth, neg_zero]

/-- Term I of Theorem 1.2(b). Z can be any isometric embedding, in
particular extension by zero into the exterior. K is the gradient subspace. -/
theorem term_one (Z : Field μ →ₗᵢ[ℝ] E) (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (c : ℝ) (hc : 0 ≤ c) :
    |c * ⟪Z a.rot, K.starProjection (Z a.transverse)⟫| ≤
      c / 2 * ∫ r, (1 - ⟪a.z, q.m r⟫ ^ 2) ∂μ := by
  have h := (Projection.projection_torque K (Z a.transverse) (Z a.rot)
    (by rw [Z.inner_map_map, a.rot_transverse])
    (by rw [Z.norm_map, Z.norm_map, a.transverse_norm])).1
  have hw := a.width_integral 1
  rw [width, div_one, div_one] at hw
  rw [Z.norm_map, a.transverse_norm] at h
  rw [← hw, abs_mul, abs_of_nonneg hc]
  linarith [mul_le_mul_of_nonneg_left h hc]

/-- If the only gradient orthogonal to the axis is zero, the estimate
is strict on nonzero transverse fields. -/
theorem strict_term_one (Z : Field μ →ₗᵢ[ℝ] E) (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (hn : a.rot ≠ 0)
    (horizontal : Submodule ℝ E) (hrot : Z a.rot ∈ horizontal)
    (htr : Z a.transverse ∈ horizontal) (hzero : Disjoint K horizontal) :
    |⟪Z a.rot, K.starProjection (Z a.transverse)⟫| < ‖a.rot‖ ^ 2 / 2 := by
  obtain ⟨hle,heq⟩ := Projection.projection_torque K (Z a.transverse) (Z a.rot)
    (by rw [Z.inner_map_map, a.rot_transverse])
    (by rw [Z.norm_map, Z.norm_map, a.transverse_norm])
  rw [Z.norm_map, a.transverse_norm] at hle heq
  refine lt_of_le_of_ne hle fun h => ?_
  have hz := Submodule.disjoint_def.mp hzero _
    (K.starProjection_apply_mem (Z a.transverse)) (by
      rcases heq.mp h with he | he
      · rw [he]; exact horizontal.smul_mem _ (horizontal.add_mem htr hrot)
      · rw [he]; exact horizontal.smul_mem _ (horizontal.sub_mem htr hrot))
  rw [hz, inner_zero_right, abs_zero] at h
  exact (ne_of_lt (by positivity : (0 : ℝ) < ‖a.rot‖ ^ 2 / 2)) h

theorem term_two (h : Field μ) (c : ℝ) (hc : 0 ≤ c) :
    |c * ⟪a.rot, h⟫| ≤ c * Real.sqrt (∫ r, (1 - ⟪a.z, q.m r⟫ ^ 2) ∂μ) * ‖h‖ := by
  have hw := a.width_integral 1
  rw [width, div_one, div_one] at hw
  rw [← hw, Real.sqrt_sq (norm_nonneg _), abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hc

/-- Reflection cancellation holds at each time at which the stated parities hold. -/
theorem parity (h : Field μ) (R : X → X) (hr : MeasurePreserving R μ μ)
    (heven : ∀ᵐ x ∂μ, a.rot (R x) = a.rot x)
    (hodd : ∀ᵐ x ∂μ, h (R x) = -h x) : ⟪a.rot, h⟫ = 0 := by
  rw [L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℝ) a.rot h
  have hchange := MeasureTheory.integral_map hr.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x => ⟪a.rot x, h x⟫) (Measure.map R μ) by
      rw [hr.map_eq]; exact hi.aestronglyMeasurable)
  rw [hr.map_eq] at hchange
  have hneg : (∫ x, ⟪a.rot (R x), h (R x)⟫ ∂μ) = -(∫ x, ⟪a.rot x, h x⟫ ∂μ) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [heven, hodd] with x hx hy
    simp only [hx, hy, inner_neg_right]
  linarith

end Axis

end MicromagneticDynamicsLaw
