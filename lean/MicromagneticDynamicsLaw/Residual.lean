-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared distance from the projection onto two orthogonal equal-length vectors. -/
def remainder (x y p : E) : E :=
  p - (⟪x, p⟫ / ‖x‖ ^ 2) • x - (⟪y, p⟫ / ‖x‖ ^ 2) • y

theorem norm_shift (x y p : E) (hxy : ⟪x, y⟫ = 0) (heq : ‖y‖ ^ 2 = ‖x‖ ^ 2)
    (a b : ℝ) :
    ‖p - a • x - b • y‖ ^ 2 =
      ‖p‖ ^ 2 - 2 * a * ⟪x, p⟫ - 2 * b * ⟪y, p⟫ + (a^2 + b^2) * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hxy, show ⟪y, x⟫ = 0 by rw [real_inner_comm, hxy], real_inner_comm x p,
    real_inner_comm y p, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, heq]
  ring

theorem residual_gap (x y p : E) (hxy : ⟪x, y⟫ = 0) (heq : ‖y‖ ^ 2 = ‖x‖ ^ 2)
    (hx : x ≠ 0) :
    ‖p‖ ^ 2 = (⟪x, p⟫ ^ 2 + ⟪y, p⟫ ^ 2) / ‖x‖ ^ 2 + ‖remainder x y p‖ ^ 2 := by
  unfold remainder
  rw [norm_shift x y p hxy heq]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

/-- Bessel's two-vector inequality, including the zero vector case. -/
theorem bessel_pair (x y p : E) (hxy : ⟪x, y⟫ = 0) (heq : ‖y‖ ^ 2 = ‖x‖ ^ 2) :
    ⟪x, p⟫ ^ 2 + ⟪y, p⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖p‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx] at heq
    simp [hx, heq]
  rw [mul_comm, ← div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))]
  linarith [residual_gap x y p hxy heq hx, sq_nonneg ‖remainder x y p‖]

theorem bessel_pair_eq (x y p : E) (hxy : ⟪x, y⟫ = 0) (heq : ‖y‖ ^ 2 = ‖x‖ ^ 2)
    (hx : x ≠ 0) :
    ⟪x, p⟫ ^ 2 + ⟪y, p⟫ ^ 2 = ‖x‖ ^ 2 * ‖p‖ ^ 2 ↔ ∃ a b : ℝ, p = a • x + b • y := by
  constructor
  · intro h
    have hr := residual_gap x y p hxy heq hx
    rw [h, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))] at hr
    have hz : remainder x y p = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact ⟨_, _, (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hz)).trans (add_comm _ _)⟩
  · rintro ⟨a, b, rfl⟩
    rw [← real_inner_self_eq_norm_sq (a • x + b • y)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hxy, show ⟪y, x⟫ = 0 by rw [real_inner_comm, hxy], real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, heq]
    ring

/-- A nonzero rotating and translating velocity realizes equality. -/
example (x y : E) (hxy : ⟪x, y⟫ = 0) (heq : ‖y‖ ^ 2 = ‖x‖ ^ 2) (hx : x ≠ 0) :
    ⟪x, x + y⟫ ^ 2 + ⟪y, x + y⟫ ^ 2 = ‖x‖ ^ 2 * ‖x + y‖ ^ 2 :=
  (bessel_pair_eq x y _ hxy heq hx).2 ⟨1, 1, by simp⟩

end MicromagneticDynamicsLaw
