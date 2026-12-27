-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Triaxial

theorem meridian_cost (A B C α : ℝ) :
    (∫ x in (0 : ℝ)..Real.pi,
      ((A - B * Real.sin x) ^ 2 +
        (α * A - C * Real.sin x * Real.cos x) ^ 2)) =
      Real.pi * ((1 + α ^ 2) * A ^ 2 + B ^ 2 / 2 + C ^ 2 / 8) - 4 * A * B := by
  let F : ℝ → ℝ := fun x =>
    ((1 + α ^ 2) * A ^ 2 + B ^ 2 / 2 + C ^ 2 / 8) * x +
      2 * A * B * Real.cos x -
      (B ^ 2 / 2 + C ^ 2 / 8) * (Real.sin x * Real.cos x) -
      α * A * C * (Real.sin x * Real.sin x) +
      C ^ 2 / 4 * (Real.sin x * Real.sin x * Real.sin x * Real.cos x)
  have hderiv : ∀ x : ℝ,
      HasDerivAt F
        ((A - B * Real.sin x) ^ 2 + (α * A - C * Real.sin x * Real.cos x) ^ 2) x := by
    intro x
    have hsin := Real.hasDerivAt_sin x
    have hcos := Real.hasDerivAt_cos x
    have h1 := (hasDerivAt_id x).const_mul ((1 + α ^ 2) * A ^ 2 + B ^ 2 / 2 + C ^ 2 / 8)
    have h2 := hcos.const_mul (2 * A * B)
    have h3 := (hsin.mul hcos).const_mul (B ^ 2 / 2 + C ^ 2 / 8)
    have h4 := (hsin.mul hsin).const_mul (α * A * C)
    have h5 := (((hsin.mul hsin).mul hsin).mul hcos).const_mul (C ^ 2 / 4)
    have hF := (((h1.add h2).sub h3).sub h4).add h5
    convert hF using 1
    · rfl
    · simp only [Pi.mul_apply]
      linear_combination (B ^ 2 / 2 + C ^ 2 / 8 + C ^ 2 / 4 * Real.sin x ^ 2) *
        Real.sin_sq_add_cos_sq x
  have hcont : Continuous
      (fun x : ℝ => (A - B * Real.sin x) ^ 2 + (α * A - C * Real.sin x * Real.cos x) ^ 2) :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_sin)).pow 2).add
      ((continuous_const.sub
        ((continuous_const.mul Real.continuous_sin).mul Real.continuous_cos)).pow 2)
  have hint : IntervalIntegrable
      (fun x : ℝ => (A - B * Real.sin x) ^ 2 + (α * A - C * Real.sin x * Real.cos x) ^ 2)
      volume (0 : ℝ) Real.pi :=
    hcont.intervalIntegrable 0 Real.pi
  have hEq :
      (∫ x in (0 : ℝ)..Real.pi,
        ((A - B * Real.sin x) ^ 2 +
          (α * A - C * Real.sin x * Real.cos x) ^ 2)) =
        F Real.pi - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint
  rw [hEq]
  dsimp only [F]
  rw [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
  ring

end MicromagneticDynamicsLaw.Triaxial
