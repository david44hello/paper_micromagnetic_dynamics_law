-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

variable {Ω : Set Vec} {μ₀ Ms α γe T : ℝ} {N : Demag}

theorem impulse_nonneg (N : Demag) (Ω : Set Vec) (μ₀ Ms α γe : ℝ) (hT : 0 < T) :
    0 ≤ impulse N Ω μ₀ Ms α γe T :=
  mul_nonneg (Real.sqrt_nonneg _) hT.le

/-- With Ny > Nx this is the unique positive crossing time of the vector floor. -/
def criticalTime (N : Demag) (μ₀ Ms γe : ℝ) : ℝ :=
  16 * N.gap / (γe * μ₀ * Ms * (N.gap ^ 2 + N.offset ^ 2))

theorem criticalTime_pos (hN : N.Nx < N.Ny) (hμ : 0 < μ₀) (hM : 0 < Ms)
    (hγ : 0 < γe) : 0 < criticalTime N μ₀ Ms γe := by
  have hd : 0 < N.gap := sub_pos.mpr hN
  unfold criticalTime
  positivity

/-- Factored difference of the two squared impulses. -/
theorem impulse_gap (N : Demag) (hΩ : 0 < volume.real Ω) (hμ : 0 < μ₀)
    (hγ : 0 < γe) (hT : 0 < T) (Ms α : ℝ) :
    impulse N Ω μ₀ Ms α γe T ^ 2 - (√(1 + α ^ 2) / γe * π) ^ 2 =
      (μ₀ * Ms * T / (8 * γe)) *
        (T * (γe * μ₀ * Ms * (N.gap ^ 2 + N.offset ^ 2)) - 16 * N.gap) := by
  rw [triaxial_cost N hΩ hμ hγ hT, mul_pow (√(1 + α ^ 2) / γe), div_pow,
    Real.sq_sqrt (by positivity)]
  unfold Demag.gap Demag.offset
  field_simp
  ring

/-- On this oriented meridian, any strict improvement forces Ny > Nx. -/
theorem beats_implies_gap (hΩ : 0 < volume.real Ω) (hμ : 0 < μ₀) (hM : 0 < Ms)
    (hγ : 0 < γe) (hT : 0 < T)
    (hb : impulse N Ω μ₀ Ms α γe T < √(1 + α ^ 2) / γe * π) : N.Nx < N.Ny := by
  have hk : 0 < μ₀ * Ms * T / (8 * γe) := by positivity
  rw [← sq_lt_sq₀ (impulse_nonneg N Ω μ₀ Ms α γe hT) (by positivity),
    ← sub_neg, impulse_gap N hΩ hμ hγ hT, ← mul_zero (μ₀ * Ms * T / (8 * γe)),
    mul_lt_mul_iff_right₀ hk, sub_neg] at hb
  have hp : 0 < 16 * N.gap := lt_of_le_of_lt (by positivity) hb
  exact sub_pos.mp (pos_of_mul_pos_right hp (by norm_num))

theorem beats_iff (hN : N.Nx < N.Ny) (hΩ : 0 < volume.real Ω) (hμ : 0 < μ₀)
    (hM : 0 < Ms) (hγ : 0 < γe) (hT : 0 < T) (α : ℝ) :
    impulse N Ω μ₀ Ms α γe T < √(1 + α ^ 2) / γe * π ↔ T < criticalTime N μ₀ Ms γe := by
  have hd : 0 < N.gap := sub_pos.mpr hN
  have hk : 0 < μ₀ * Ms * T / (8 * γe) := by positivity
  rw [← sq_lt_sq₀ (impulse_nonneg N Ω μ₀ Ms α γe hT) (by positivity),
    ← sub_neg, impulse_gap N hΩ hμ hγ hT, ← mul_zero (μ₀ * Ms * T / (8 * γe)),
    mul_lt_mul_iff_right₀ hk, sub_neg,
    criticalTime, lt_div_iff₀ (by positivity)]

theorem meets_iff (hN : N.Nx < N.Ny) (hΩ : 0 < volume.real Ω) (hμ : 0 < μ₀)
    (hM : 0 < Ms) (hγ : 0 < γe) (hT : 0 < T) (α : ℝ) :
    impulse N Ω μ₀ Ms α γe T = √(1 + α ^ 2) / γe * π ↔ T = criticalTime N μ₀ Ms γe := by
  have hd : 0 < N.gap := sub_pos.mpr hN
  have hk : 0 < μ₀ * Ms * T / (8 * γe) := by positivity
  rw [← sq_eq_sq₀ (impulse_nonneg N Ω μ₀ Ms α γe hT) (by positivity),
    ← sub_eq_zero, impulse_gap N hΩ hμ hγ hT, mul_eq_zero, or_iff_right hk.ne',
    sub_eq_zero, criticalTime, eq_div_iff (by positivity)]

/-- The beating holds for every sufficiently small positive switching time. -/
theorem small_time_beats (hN : N.Nx < N.Ny) (hΩ : 0 < volume.real Ω) (hμ : 0 < μ₀)
    (hM : 0 < Ms) (hγ : 0 < γe) (α : ℝ) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), impulse N Ω μ₀ Ms α γe T <
      √(1 + α ^ 2) / γe * angleChange Ω T (uniform (spin T)) := by
  filter_upwards [Ioo_mem_nhdsGT (criticalTime_pos hN hμ hM hγ)] with T hT
  rw [full_reversal hΩ hT.1]
  exact (beats_iff hN hΩ hμ hM hγ hT.1 α).mpr hT.2

/-- A positive remainder after completing the square proves strict separation
from the universal dissipative floor for this family at every positive time. -/
theorem above_dissipative (N : Demag) (hΩ : 0 < volume.real Ω) (hμ : 0 < μ₀)
    (hγ : 0 < γe) (hT : 0 < T) (Ms : ℝ) (hα : 0 ≤ α) :
    α / γe * π < impulse N Ω μ₀ Ms α γe T := by
  rw [← sq_lt_sq₀ (by positivity) (impulse_nonneg N Ω μ₀ Ms α γe hT), ← sub_pos,
    triaxial_cost N hΩ hμ hγ hT]
  have hp : 0 < π ^ 2 - 8 := by nlinarith [pi_gt_three]
  calc
    0 < (π ^ 2 - 8) / γe ^ 2 +
        (μ₀ * Ms * T * N.gap - 8 / γe) ^ 2 / 8 +
        (μ₀ * Ms * T * N.offset) ^ 2 / 8 := by positivity
    _ = _ := by
      unfold Demag.gap Demag.offset
      field_simp
      ring

/-- Comparison of the three benchmark impulses and the ratios of the
dissipative benchmark to the vector and axial benchmarks, respectively. -/
theorem hierarchy (hα : 0 < α) (hγ : 0 < γe) {Δ : ℝ} (hΔ : 0 < Δ) :
    let D := α / γe * Δ
    let S := √(1 + α ^ 2) / γe * Δ
    let A := (1 + α ^ 2) / (α * γe) * Δ
    D < S ∧ S < A ∧ D / S = α / √(1 + α ^ 2) ∧ D / A = α ^ 2 / (1 + α ^ 2) := by
  have hr : (√(1 + α ^ 2)) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : α < √(1 + α ^ 2) := by
    rw [← sq_lt_sq₀ hα.le (by positivity), hr]
    linarith
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · gcongr
  · calc
      _ < √(1 + α ^ 2) / γe * Δ * (√(1 + α ^ 2) / α) := by
        exact lt_mul_of_one_lt_right (by positivity) ((one_lt_div hα).mpr hlt)
      _ = _ := by
        field_simp
        nlinarith
  · field_simp
  · field_simp

end MicromagneticDynamicsLaw.Ellipsoid
