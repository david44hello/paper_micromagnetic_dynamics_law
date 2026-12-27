-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FullSpace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.FullSpace

open FullSpace

theorem spin_loss (f : Fields) :
    ‖normal.turn f‖ ^ 2 = ‖f‖ ^ 2 - ‖axis 2 f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_congr_ae
  filter_upwards [normal.turn_ae f,normal.unit,axis_ae 2 f] with x hx hu he
  rw [hx, J_inner _ _ _ hu, real_inner_comm (f x) (normal.m x), he]
  simp [normal, e, EuclideanSpace.inner_single_right, sq]

/-- The full-space half bound is strict for every nonzero square-integrable
field. A nonzero axial component already makes the quarter turn shorter. -/
theorem strict_all (f : Fields) (hn : f ≠ 0) :
    |⟪normal.turn f, gradients.starProjection f⟫| < ‖f‖ ^ 2 / 2 := by
  by_cases ht : normal.Tangent f
  · exact strict_torque f ht hn
  have hz : axis 2 f ≠ 0 := fun e => ht ((horizontal_iff _).mp e)
  have h : ‖normal.turn f‖ < ‖f‖ := by
    by_contra! hle
    have hh := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [spin_loss] at hh
    linarith [show 0 < ‖axis 2 f‖ ^ 2 by positivity]
  let P := gradients.starProjection -
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Fields
  have he : ⟪normal.turn f, P f⟫ = ⟪normal.turn f, gradients.starProjection f⟫ := by
    simp [P,inner_sub_right, real_inner_smul_right,
      show ⟪normal.turn f,f⟫ = 0 by rw [real_inner_comm,normal.orth]]
  rw [← he]
  have : Nontrivial Fields := ⟨f, 0, hn⟩
  have hp : ‖P‖ = 1 / 2 := Projection.half_shift gradients
  calc
    _ ≤ ‖normal.turn f‖ * ‖P f‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖normal.turn f‖ * (‖P‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (P.le_opNorm f) (norm_nonneg _)
    _ < ‖f‖ * (‖P‖ * ‖f‖) :=
      mul_lt_mul_of_pos_right h (by rw [hp]; positivity)
    _ = _ := by rw [hp]; ring

end MicromagneticDynamicsLaw.FullSpace
