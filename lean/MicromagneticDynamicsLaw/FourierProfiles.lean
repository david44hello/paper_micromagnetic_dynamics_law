-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierKernel

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

/-! The transverse envelope and the derivative of the perpendicular component
are treated via their L¹ masses. No table of Fourier transforms is required. -/

def sech (x : ℝ) := (cosh x)⁻¹

theorem sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (cosh_pos _)

theorem sech_le_one (x : ℝ) : sech x ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh _)

theorem sech_sq (x : ℝ) : sech x ^ 2 = 1 - tanh x ^ 2 := by
  rw [sech, tanh_eq_sinh_div_cosh]
  have h := (cosh_pos x).ne'
  field_simp
  linarith [cosh_sq_sub_sinh_sq x]

theorem tanh_deriv (x : ℝ) : HasDerivAt tanh (sech x ^ 2) x := by
  rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
  convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1
  rw [sech, ← sq, ← sq (sinh x), cosh_sq_sub_sinh_sq, inv_pow, one_div]

theorem tanh_top : Tendsto tanh atTop (𝓝 1) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.pow 2
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add h) (by norm_num)
  norm_num only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, add_zero, div_one] at he
  apply he.congr'
  filter_upwards with x
  simp only [Pi.div_apply, tanh_eq, exp_neg]
  have hp := exp_pos x
  field_simp

theorem sech_primitive (x : ℝ) :
    HasDerivAt (fun t => 2 * arctan (exp t)) (sech x) x := by
  convert ((hasDerivAt_exp x).arctan.const_mul 2) using 1
  rw [sech, cosh_eq, exp_neg]
  have hp := exp_pos x
  field_simp
  ring

theorem sech_mass : (∫ x, sech x) = π := by
  have ht : Tendsto (fun t => 2 * arctan (exp t)) atTop (𝓝 (2 * (π / 2))) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop |>.comp
      tendsto_exp_atTop).const_mul _
  rw [integral_of_even sech (by simp [sech]),
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => sech_primitive x)
      (fun x _ => (sech_pos x).le) ht, exp_zero, arctan_one]
  ring

theorem sech_sq_mass : (∫ x, sech x ^ 2) = 2 := by
  rw [integral_of_even _ (by simp [sech]),
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => tanh_deriv x)
      (fun x _ => sq_nonneg _) tanh_top, tanh_zero]
  ring

/-- Dimensionless coordinates of the twisted wall, in the order x, y, z. -/
theorem twisted_unit (x z : ℝ) :
    (sech z * sech x) ^ 2 + (tanh z * sech x) ^ 2 + (-tanh x) ^ 2 = 1 := by
  simp only [mul_pow, sech_sq]
  ring

def envelope (d x : ℝ) := sech (x / d)

/-- Negative of the x derivative of the wall's perpendicular component. -/
def charge (d x : ℝ) := sech (x / d) ^ 2 / d

theorem wall_derivative (d x : ℝ) :
    HasDerivAt (fun y => -tanh (y / d)) (-charge d x) x := by
  simpa [charge, div_eq_mul_inv, Function.comp_def] using!
    ((tanh_deriv (x / d)).comp x ((hasDerivAt_id' x).div_const d)).neg

theorem envelope_mass {d : ℝ} (hd : 0 < d) : (∫ x, envelope d x) = d * π := by
  unfold envelope
  rw [Measure.integral_comp_div, abs_of_pos hd, smul_eq_mul, sech_mass]

theorem envelope_sq_mass {d : ℝ} (hd : 0 < d) :
    (∫ x, envelope d x ^ 2) = 2 * d := by
  unfold envelope
  rw [Measure.integral_comp_div (fun x => sech x ^ 2) d, abs_of_pos hd,
    smul_eq_mul, sech_sq_mass, mul_comm]

theorem charge_mass {d : ℝ} (hd : 0 < d) : (∫ x, charge d x) = 2 := by
  unfold charge
  rw [integral_div, show (∫ x, sech (x / d) ^ 2) = 2 * d from envelope_sq_mass hd,
    mul_div_cancel_right₀ _ hd.ne']

theorem envelope_L1 {d : ℝ} (hd : 0 < d) : Integrable (envelope d) := by
  by_contra h
  exact (mul_pos hd pi_pos).ne ((integral_undef h).symm.trans (envelope_mass hd))

theorem charge_L1 {d : ℝ} (hd : 0 < d) : Integrable (charge d) := by
  by_contra h
  exact (by norm_num : (0 : ℝ) ≠ 2) ((integral_undef h).symm.trans (charge_mass hd))

theorem envelope_L2 {d : ℝ} (hd : 0 < d) : MemLp (envelope d) 2 := by
  rw [memLp_two_iff_integrable_sq (envelope_L1 hd).aestronglyMeasurable]
  by_contra h
  exact (by positivity : 0 < 2 * d).ne ((integral_undef h).symm.trans (envelope_sq_mass hd))

theorem charge_L2 {d : ℝ} (hd : 0 < d) : MemLp (charge d) 2 := by
  refine (envelope_L2 hd).of_le_mul (c := d⁻¹) (charge_L1 hd).aestronglyMeasurable ?_
  filter_upwards with x
  have hp := sech_pos (x / d)
  rw [charge, envelope, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp, abs_of_pos (by positivity), div_eq_inv_mul]
  gcongr
  exact pow_le_of_le_one hp.le (sech_le_one _) (by norm_num)

end MicromagneticDynamicsLaw.Fourier
