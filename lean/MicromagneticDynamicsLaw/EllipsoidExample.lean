-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidBody
public import MicromagneticDynamicsLaw.EllipsoidBounds
public import MicromagneticDynamicsLaw.EllipsoidFactors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

open Set

private theorem kernel_difference {s : ℝ} (hs : 0 < s) :
    kernel 2 1 3 1 s - kernel 2 1 3 2 s =
      9 / ((s + 1) * (s + 4) * (√(s + 4) * √(s + 1) * √(s + 9))) := by
  norm_num [kernel, weight, axisScale]
  field_simp
  ring

/-- On the first unit interval the difference is at least 9/100. -/
private theorem kernel_lower (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
    9 / 100 ≤ kernel 2 1 3 1 s - kernel 2 1 3 2 s := by
  obtain ⟨h₀, h₁⟩ := hs
  rw [kernel_difference h₀]
  have hx : (s + 1) * (s + 4) ≤ 2 * 5 := by gcongr <;> linarith
  have hy : √(s + 4) * √(s + 1) * √(s + 9) ≤ 10 := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      Real.sqrt_le_iff]
    constructor
    · norm_num
    calc
      _ ≤ (5 : ℝ) * 2 * 10 := by gcongr <;> linarith
      _ = _ := by norm_num
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc
    _ ≤ (2 : ℝ) * 5 * 10 := by gcongr
    _ = _ := by norm_num

/-- A rigorous gap estimate for semiaxes (2,1,3), without decimal approximations. -/
theorem sample_gap : 9 / 100 ≤ (factors 2 1 3).gap := by
  have hi : IntegrableOn (kernel 2 1 3 1) (Ioi (0 : ℝ)) :=
    kernel_integrable (by norm_num) (by norm_num) (by norm_num) (by simp)
  have hj : IntegrableOn (kernel 2 1 3 2) (Ioi (0 : ℝ)) :=
    kernel_integrable (by norm_num) (by norm_num) (by norm_num) (by simp)
  let f := fun s => kernel 2 1 3 1 s - kernel 2 1 3 2 s
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := hi.sub hj
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    change 0 ≤ kernel 2 1 3 1 s - kernel 2 1 3 2 s
    rw [kernel_difference hs]
    positivity
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hx => hx.1
  dsimp only [Demag.gap, factors, factor]
  rw [← integral_sub hi hj]
  calc
    9 / 100 = 9 / 100 * volume.real (Ioc (0 : ℝ) 1) := by norm_num [Real.volume_real_Ioc]
    _ ≤ ∫ s in Ioc (0 : ℝ) 1, f s :=
      setIntegral_ge_of_const_le_real measurableSet_Ioc (by finiteness) kernel_lower
        (hf.mono_set hsub)
    _ ≤ ∫ s in Ioi (0 : ℝ), f s :=
      setIntegral_mono_set hf hp (Filter.Eventually.of_forall fun _ hx => hsub hx)

/-- This exact semiaxis tensor beats the vector bound even at unit duration
when μ₀, Ms and γe are normalized to one. -/
theorem sample_time : 1 < criticalTime (factors 2 1 3) 1 1 1 := by
  let N := factors 2 1 3
  have hx : 0 < N.Nx := factor_pos (by norm_num) (by norm_num) (by norm_num) (by simp)
  have hy : 0 < N.Ny := factor_pos (by norm_num) (by norm_num) (by norm_num) (by simp)
  have hz : 0 < N.Nz := factor_pos (by norm_num) (by norm_num) (by norm_num) (by simp)
  have ht : N.Nx + N.Ny + N.Nz = 1 := factors_trace (by norm_num) (by norm_num) (by norm_num)
  have hg : 9 / 100 ≤ N.gap := sample_gap
  have h₁ : 0 < N.gap := by linarith
  have h₂ : N.gap < 1 := by unfold Demag.gap; linarith
  have h₃ : -1 < N.offset := by unfold Demag.offset; linarith
  have h₄ : N.offset < 1 := by unfold Demag.offset; linarith
  change 1 < criticalTime N 1 1 1
  rw [criticalTime, lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos h₁ (sub_pos.mpr h₂),
    mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)]

theorem sample_separation :
    (1 / 5 : ℝ) * π < impulse (factors 2 1 3) (body 2 1 3) 1 1 (1 / 5) 1 1 ∧
      impulse (factors 2 1 3) (body 2 1 3) 1 1 (1 / 5) 1 1 < √(1 + (1 / 5) ^ 2) * π := by
  have hΩ : 0 < volume.real (body 2 1 3) :=
    body_volume_pos (by norm_num) (by norm_num) (by norm_num)
  have hN : (factors 2 1 3).Nx < (factors 2 1 3).Ny :=
    factors_gap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · simpa only [div_one] using above_dissipative (factors 2 1 3) hΩ zero_lt_one
      zero_lt_one zero_lt_one 1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  · simpa only [div_one] using (beats_iff hN hΩ zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (1 / 5)).mpr sample_time

end MicromagneticDynamicsLaw.Ellipsoid
