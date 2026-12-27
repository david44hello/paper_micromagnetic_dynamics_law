-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]

private lemma reflection_apply_eq_add_sub (x : E) :
    K.reflection x = K.starProjection x + K.starProjection x - x := by
  rw [K.reflection_apply]
  rw [two_nsmul]

private lemma half_reflection_eq (x : E) :
    (K.starProjection - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) x =
      (1 / 2 : ℝ) • K.reflection x := by
  have hsub : (K.starProjection - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) x =
      K.starProjection x - (1 / 2 : ℝ) • x := by
    simp
  rw [hsub, reflection_apply_eq_add_sub, smul_sub, smul_add, ← add_smul,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul ℝ]

private lemma norm_half_shift_apply (x : E) :
    ‖(K.starProjection - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) x‖ = (1 / 2 : ℝ) * ‖x‖ := by
  rw [half_reflection_eq, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    K.reflection.norm_map]

theorem half_shift [Nontrivial E] :
    ‖K.starProjection - (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ E)‖ = 1 / 2 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound
    · norm_num
    · intro x
      exact le_of_eq (norm_half_shift_apply K x)
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have h := ContinuousLinearMap.le_opNorm
      (K.starProjection - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) x
    rw [norm_half_shift_apply] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)

private lemma reflection_eq_iff (f u : E) :
    K.reflection f = u ↔ K.starProjection f = (1 / 2 : ℝ) • (f + u) := by
  rw [reflection_apply_eq_add_sub]
  constructor
  · intro h
    have h2 : K.starProjection f + K.starProjection f = f + u := by
      rw [← h]
      abel
    calc K.starProjection f
        = ((1 / 2 : ℝ) + 1 / 2) • K.starProjection f := by
            rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul ℝ]
      _ = (1 / 2 : ℝ) • (K.starProjection f + K.starProjection f) := by
            rw [add_smul, smul_add]
      _ = (1 / 2 : ℝ) • (f + u) := by rw [h2]
  · intro h
    rw [h, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul ℝ]
    abel

theorem projection_torque (f j : E) (ho : ⟪j, f⟫ = 0) (hn : ‖j‖ = ‖f‖) :
    |⟪j, K.starProjection f⟫| ≤ ‖f‖ ^ 2 / 2 ∧
    (|⟪j, K.starProjection f⟫| = ‖f‖ ^ 2 / 2 ↔
      K.starProjection f = (1 / 2 : ℝ) • (f + j) ∨
      K.starProjection f = (1 / 2 : ℝ) • (f - j)) := by
  have hinner : ⟪j, K.reflection f⟫ = 2 * ⟪j, K.starProjection f⟫ := by
    rw [reflection_apply_eq_add_sub, inner_sub_right, inner_add_right, ho]
    ring
  have hnorm : ‖K.reflection f‖ = ‖f‖ := K.reflection.norm_map f
  have hsub : ‖j - K.reflection f‖ ^ 2 = 2 * ‖f‖ ^ 2 - 4 * ⟪j, K.starProjection f⟫ := by
    rw [norm_sub_sq_real, hn, hnorm, hinner]
    ring
  have hadd : ‖j + K.reflection f‖ ^ 2 = 2 * ‖f‖ ^ 2 + 4 * ⟪j, K.starProjection f⟫ := by
    rw [norm_add_sq_real, hn, hnorm, hinner]
    ring
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    constructor
    · linarith [sq_nonneg ‖j + K.reflection f‖]
    · linarith [sq_nonneg ‖j - K.reflection f‖]
  · have hnn : 0 ≤ ‖f‖ ^ 2 / 2 := by positivity
    rw [abs_eq hnn, sub_eq_add_neg, ← reflection_eq_iff K, ← reflection_eq_iff K]
    apply or_congr
    · calc ⟪j, K.starProjection f⟫ = ‖f‖ ^ 2 / 2
          ↔ ‖j - K.reflection f‖ ^ 2 = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
        _ ↔ j - K.reflection f = 0 := by rw [sq_eq_zero_iff, norm_eq_zero]
        _ ↔ K.reflection f = j := by rw [sub_eq_zero, eq_comm]
    · calc ⟪j, K.starProjection f⟫ = -(‖f‖ ^ 2 / 2)
          ↔ ‖j + K.reflection f‖ ^ 2 = 0 := ⟨fun h => by linarith, fun h => by linarith⟩
        _ ↔ j + K.reflection f = 0 := by rw [sq_eq_zero_iff, norm_eq_zero]
        _ ↔ K.reflection f = -j := by
            constructor
            · intro h
              calc K.reflection f = j + K.reflection f - j := by abel
                _ = 0 - j := by rw [h]
                _ = -j := by abel
            · intro h
              rw [h]
              abel

end MicromagneticDynamicsLaw.Projection
