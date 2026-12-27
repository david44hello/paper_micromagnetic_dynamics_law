-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Axis
public import MicromagneticDynamicsLaw.Profile

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Sharp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : Spin μ}

theorem translation_gap (x p : Field μ) (α s F v : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hf : 0 < F) (hx : x ≠ 0)
    (hb : α * s * (-⟪x, p⟫) = F) (he : α * s * ‖p‖^2 = F * v) :
    let c := F / (α*s*‖x‖^2)
    v - c = α*s/F * ‖p + c • x‖^2 := by
  let c := F / (α*s*‖x‖^2)
  have h1 : α * s * c * ‖x‖ ^ 2 = F := by
    unfold c
    field_simp [norm_ne_zero_iff.mpr hx]
  change v - c = _
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm x p, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, div_mul_eq_mul_div, eq_div_iff hf.ne']
  change (v - c) * F = α * s * (‖p‖ ^ 2 + 2 * (c * ⟪x,p⟫) + c ^ 2 * ‖x‖ ^ 2)
  linear_combination -he - c * h1 + 2 * c * hb

theorem profile_difference (a : Axis q) (x : Field μ) (α s S F : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hS : 0 < S) (hx : x ≠ 0)
    (hw : 0 < a.width S) (hj : ⟪a.axial, x⟫ = -(2 * S)) :
    F * a.width S / (4 * S * α * s) - F / (α*s*‖x‖^2) =
      (F * a.width S / (4 * S * α * s * ‖x‖^2)) *
        ‖x + (2 / a.width S) • a.axial‖ ^ 2 := by
  rw [a.profile_gap _ _ hS hj]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Joint finite-window equality at zero energy change, defect and
averaged phase slip. The two residual equations hold in L², hence a.e. -/
theorem joint (a : Axis q) (x p : Field μ) (α s S F v : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hf : 0 < F) (hS : 0 < S)
    (hb : α * s * (-⟪x, p⟫) = F) (he : α * s * ‖p‖^2 = F * v)
    (hj : ⟪a.axial, x⟫ = -(2 * S)) :
    let c := F / (α*s*‖x‖^2)
    (v = c ∧ v = F * a.width S / (4 * S * α * s)) ↔
      p = (-c) • x ∧ x = (-(2 / a.width S)) • a.axial := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at hj
    linarith
  have hw : 0 < a.width S := by
    by_contra! hn
    have h := a.stiffness_width x S hS hj
    have hn' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖x‖) (mul_nonpos_of_nonneg_of_nonpos hS.le hn)
    nlinarith
  have h1 := translation_gap x p α s F v ha hs hf hx hb he
  have h2 := profile_difference a x α s S F ha hs hS hx hw hj
  have hk : 0 < F * a.width S / (4 * S * α * s * ‖x‖^2) := by positivity
  have hh : 0 < α*s/F := by positivity
  intro c
  have eq1 : v = c ↔ p = (-c) • x := by
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hh.ne', sq_eq_zero_iff, norm_eq_zero,
      add_eq_zero_iff_eq_neg, neg_smul]
  have eq2 : F * a.width S / (4 * S * α * s) = c ↔ x = (-(2/a.width S)) • a.axial := by
    rw [← sub_eq_zero, h2, mul_eq_zero, or_iff_right hk.ne', sq_eq_zero_iff, norm_eq_zero,
      add_eq_zero_iff_eq_neg, neg_smul]
  rw [← eq1, ← eq2]
  exact ⟨fun ⟨h,k⟩ => ⟨h,k.symm.trans h⟩, fun ⟨h,k⟩ => ⟨h,h.trans k.symm⟩⟩

end MicromagneticDynamicsLaw.Sharp
