-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

/-! The thickness is 2a. The kernel takes angular frequency k, whereas the
Fourier transform in Mathlib takes frequency k / (2π). -/

/-- Interior response to the two oppositely signed surface charges.
The zero mode is filled in by its continuous value. -/
def kernel (a k z : ℝ) : ℝ :=
  if k = 0 then z else exp (-(|k| * a)) * sinh (|k| * z) / |k|

theorem kernel_neg (a k z : ℝ) : kernel a k (-z) = -kernel a k z := by
  by_cases hk : k = 0 <;> simp [kernel, hk, sinh_neg, neg_div]

theorem kernel_even (a k z : ℝ) : kernel a (-k) z = kernel a k z := by
  simp [kernel]

theorem kernel_nonneg {a k z : ℝ} (hz : 0 ≤ z) : 0 ≤ kernel a k z := by
  unfold kernel
  split
  · exact hz
  · exact div_nonneg (mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr
      (mul_nonneg (abs_nonneg _) hz))) (abs_nonneg _)

theorem drop_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - exp (-u) ∧ 1 - exp (-u) ≤ u := by
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)), by linarith [add_one_le_exp (-u)]⟩

theorem abs_kernel_le_drop {a k z : ℝ} (hk : k ≠ 0) (hz : |z| ≤ a) :
    |kernel a k z| ≤ (1 - exp (-(2 * |k| * |z|))) / (2 * |k|) := by
  rw [kernel, ite_eq_right hk, abs_div, abs_abs, abs_mul, abs_of_pos (exp_pos _),
      abs_sinh, abs_mul, abs_abs]
  have h := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz (abs_nonneg k)))
  calc
    _ ≤ exp (-(|k| * |z|)) * sinh (|k| * |z|) / |k| := by
      gcongr
    _ = _ := by
      rw [sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add,
        neg_add_cancel, exp_zero, show -(|k| * |z|) + -(|k| * |z|) = -(2 * |k| * |z|) by ring]
      ring

theorem abs_kernel_le {a k z : ℝ} (hz : |z| ≤ a) : |kernel a k z| ≤ |z| := by
  by_cases hk : k = 0
  · simp [kernel, hk]
  refine (abs_kernel_le_drop hk hz).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  linarith [(drop_bounds (u := 2 * |k| * |z|) (by positivity)).2]

theorem kernel_continuous (a k : ℝ) : Continuous (kernel a k) := by
  unfold kernel
  split <;> fun_prop

/-- The signed thickness integral, with sign reversed on the lower half. -/
def weight (a k : ℝ) : ℝ :=
  if k = 0 then a ^ 2 else (1 - exp (-(|k| * a))) ^ 2 / k ^ 2

theorem kernel_integral (a k : ℝ) :
    2 * (∫ z in (0 : ℝ)..a, kernel a k z) = weight a k := by
  by_cases hk : k = 0
  · simp [hk, kernel, weight, integral_id]
    ring
  have hk' : |k| ≠ 0 := abs_ne_zero.mpr hk
  let F := fun z : ℝ => exp (-(|k| * a)) * cosh (|k| * z) / |k| ^ 2
  have hF (z : ℝ) : HasDerivAt F (kernel a k z) z := by
    unfold F
    convert ((((hasDerivAt_id' z).const_mul |k|).cosh).const_mul
      (exp (-(|k| * a)))).div_const (|k| ^ 2) using 1
    rw [kernel, ite_eq_right hk]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hF z)
    ((kernel_continuous a k).intervalIntegrable _ _), weight, ite_eq_right hk]
  simp only [F, mul_zero, cosh_zero, mul_one, sq_abs]
  rw [cosh_eq, ← mul_div_assoc, mul_add, ← exp_add, neg_add_cancel, exp_zero]
  ring

example : 2 * (∫ z in (0 : ℝ)..1, kernel 1 1 z) = (1 - exp (-1)) ^ 2 := by
  simp [kernel_integral, weight]

/-- Dimensionless thickness density at positive frequency. -/
def density (u : ℝ) : ℝ := (1 - exp (-u)) ^ 2 / u ^ 2

theorem density_nonneg (u : ℝ) : 0 ≤ density u := by
  unfold density
  positivity

theorem density_integrable : IntegrableOn density (Ioi 0) := by
  refine (integrable_inv_one_add_sq.integrableOn.const_mul 2).mono' ?_ ?_
  · unfold density
    exact (by fun_prop : Measurable (fun u : ℝ => (1 - exp (-u)) ^ 2 / u ^ 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  change 0 < u at hu
  have h₁ := (drop_bounds hu.le).1
  have h₂ := (drop_bounds hu.le).2
  have h₃ : 1 - exp (-u) ≤ 1 := by linarith [exp_pos (-u)]
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _), density, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_one]
  have hl : (1 - exp (-u)) ^ 2 ≤ u ^ 2 := by gcongr
  have hr : (1 - exp (-u)) ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg u)]

private def fr (x : ℝ) := x⁻¹ * (exp (-x) - exp (-(2 * x)))

private theorem fr_integrable : IntegrableOn fr (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
  · unfold fr
    exact Measurable.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
  change 0 < u at hu
  rw [Real.norm_eq_abs, fr, show -(2 * u) = -u + -u by ring, exp_add,
    ← mul_one_sub, ← div_eq_inv_mul]
  obtain ⟨hp, hle⟩ := drop_bounds hu.le
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hu]
  gcongr

private theorem fr_value : ∫ u in Ioi 0, fr u = log 2 := by
  have h : Continuous (fun x : ℝ => exp (-x)) := by fun_prop
  have h₀ : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hI := Frullani.integral_Ioi_eq (h.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (a := 1) (b := 2) (by norm_num) (by norm_num) h₀ tendsto_exp_neg_atTop_nhds_zero
    (by simp only [smul_eq_mul, one_mul]; exact fr_integrable)
  simpa [fr, smul_eq_mul] using hI

/-- Frullani's formula after integration by parts. Both endpoint terms vanish. -/
theorem density_value : (∫ u in Ioi 0, density u) = 2 * log 2 := by
  let F (u : ℝ) := (1 - exp (-u)) ^ 2 / u
  have h₀ : ContinuousWithinAt F (Ici 0) 0 := by
    change Tendsto F (𝓝[≥] 0) (𝓝 (F 0))
    rw [show F 0 = 0 by simp [F]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds nhdsWithin_le_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_nonneg (sq_nonneg _) hu
    filter_upwards [self_mem_nhdsWithin] with u hu
    rcases (show 0 ≤ u from hu).eq_or_lt with h | h
    · simp [F, ← h]
    change (1 - exp (-u)) ^ 2 / u ≤ u
    rw [div_le_iff₀ h, ← sq]
    exact pow_le_pow_left₀ (drop_bounds h.le).1 (drop_bounds h.le).2 2
  have htop : Tendsto F atTop (𝓝 0) := by
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_exp_neg_atTop_nhds_zero).pow 2 |>.div_atTop tendsto_id
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (2 * fr u - density u) u := by
    intro u hu
    have hn : u ≠ 0 := (mem_Ioi.mp hu).ne'
    unfold F
    convert ((((hasDerivAt_id' u).neg.exp.const_sub 1).pow 2).div
      (hasDerivAt_id' u) hn) using 1
    rw [density, fr, show -(2 * u) = -u + -u by ring, exp_add]
    field_simp
    simp only [Pi.pow_apply, Pi.neg_apply]
    ring
  have he := integral_Ioi_of_hasDerivAt_of_tendsto h₀ hd
    ((fr_integrable.const_mul 2).sub density_integrable) htop
  rw [integral_sub (fr_integrable.const_mul 2) density_integrable, integral_const_mul,
    fr_value, show F 0 = 0 by simp [F]] at he
  linarith

theorem half_lt_log_two : 1 / 2 < log 2 := by
  have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem integral_of_even (f : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) :
    (∫ x, f x) = 2 * ∫ x in Ioi 0, f x := by
  rw [← integral_comp_abs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change f x = f |x|
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, hf]

theorem density_abs_value : (∫ x : ℝ, density |x|) = 4 * log 2 := by
  rw [integral_comp_abs, density_value]
  ring

theorem density_abs_integrable : Integrable (fun x : ℝ => density |x|) := by
  by_contra h
  have he := density_abs_value
  rw [integral_undef h] at he
  linarith [half_lt_log_two]

end MicromagneticDynamicsLaw.Fourier
