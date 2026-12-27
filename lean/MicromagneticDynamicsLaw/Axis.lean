-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Fields

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The axis is constant. The azimuthal generator, unlike the spin itself,
is square integrable even on a wall with tails in the axial direction. -/
structure Axis (q : Spin μ) where
  z : Vec
  unit : ‖z‖ = 1
  rot : Field μ
  generator : ∀ᵐ r ∂μ, rot r = J z (q.m r)

namespace Axis
variable {q : Spin μ} (a : Axis q)

def axial : Field μ := q.turn a.rot

lemma tangent_rot : q.Tangent a.rot := by
  filter_upwards [a.generator] with r hr
  rw [hr, real_inner_comm, J_orth]

lemma axial_ae : ∀ᵐ r ∂μ, a.axial r = tangent (q.m r) a.z := by
  filter_upwards [q.turn_ae a.rot, a.generator, q.unit] with r h hrot hm
  have anti : J a.z (q.m r) = -J (q.m r) a.z := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    exact (cross_anticomm _ _).symm
  change q.turn _ _ = _
  rw [h, hrot, anti, map_neg, J_sq _ _ hm, neg_neg]

theorem axial_pair (p : Field μ) (hp : q.Tangent p) :
    ⟪a.axial, p⟫ = ∫ r, ⟪a.z, p r⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.axial_ae, hp] with r ha ht
  rw [ha, tangent_pair _ _ _ ht]

theorem axial_integrable (p : Field μ) (hp : q.Tangent p) :
    Integrable (fun r => ⟪a.z, p r⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) a.axial p).congr
  filter_upwards [a.axial_ae, hp] with r ha ht
  simp only [ha, tangent_pair _ _ _ ht]

def width (S : ℝ) := ‖a.rot‖ ^ 2 / S
def velocity (S : ℝ) (p : Field μ) := ⟪a.axial, p⟫ / (2 * S)

theorem width_integral (S : ℝ) :
    a.width S = (∫ r, (1 - ⟪a.z, q.m r⟫ ^ 2) ∂μ) / S := by
  rw [width, norm_formula]
  congr 1
  apply integral_congr_ae
  filter_upwards [a.generator, q.unit] with r hrot hm
  rw [hrot, ← real_inner_self_eq_norm_sq, J_inner _ _ _ a.unit,
    real_inner_self_eq_norm_sq, hm, real_inner_comm a.z (q.m r), one_pow, sq]

theorem velocity_formula (S : ℝ) (hs : 0 < S) (p : Field μ) :
    2 * S * a.velocity S p = ⟪a.axial, p⟫ :=
  mul_div_cancel₀ _ (by positivity)

theorem width_formula (S : ℝ) (hs : 0 < S) : S * a.width S = ‖a.rot‖ ^ 2 :=
  mul_div_cancel₀ _ hs.ne'

theorem axial_norm : ‖a.axial‖ ^ 2 = ‖a.rot‖ ^ 2 :=
  q.isometry _ a.tangent_rot

theorem flux_bound (p : Field μ) (S : ℝ) (hs : 0 < S) :
    (2 * S * a.velocity S p) ^ 2 ≤ S * a.width S * ‖p‖ ^ 2 := by
  rw [a.velocity_formula S hs, a.width_formula S hs, ← a.axial_norm]
  exact pair_cs _ _

/-- The end-state jump controls the product of stiffness and transverse mass. -/
theorem stiffness_width (x : Field μ) (S : ℝ) (hs : 0 < S)
    (hj : ⟪a.axial, x⟫ = -(2 * S)) :
    4 * S ^ 2 ≤ ‖x‖ ^ 2 * (S * a.width S) := by
  have h := pair_cs a.axial x
  rw [hj, a.axial_norm] at h
  rw [a.width_formula S hs]
  linarith

theorem profile_gap (x : Field μ) (S : ℝ) (hs : 0 < S)
    (hj : ⟪a.axial, x⟫ = -(2 * S)) :
    ‖x + (2 / a.width S) • a.axial‖ ^ 2 = ‖x‖ ^ 2 - 4 * S / a.width S := by
  have hw : a.width S ≠ 0 := by
    intro he
    have h := a.stiffness_width x S hs hj
    rw [he, mul_zero, mul_zero] at h
    nlinarith
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm a.axial x, hj,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, a.axial_norm, ← a.width_formula S hs]
  field_simp
  ring

end Axis

end MicromagneticDynamicsLaw
