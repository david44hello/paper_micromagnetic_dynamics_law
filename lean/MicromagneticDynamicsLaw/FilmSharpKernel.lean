-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FourierPoisson
public import MicromagneticDynamicsLaw.FourierProfiles
public import MicromagneticDynamicsLaw.Multiplier

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

/-! Translate the slab to [0,h]. The variable k is angular frequency in x.
For a longitudinal input with Fourier amplitude one, the equation for
the x derivative of the potential has source -k² times the slab indicator. -/

def slab (h : ℝ) : ℝ → ℝ := (Icc 0 h).indicator (fun _ => 1)

def poisson (k t : ℝ) := |k| / 2 * exp (-|k| * |t|)

def response (k h z : ℝ) := ∫ c in Icc 0 h, poisson k (z - c)

theorem green_source (k z c : ℝ) :
    poisson k (z - c) = -(k ^ 2) * green |k| c z := by
  by_cases hk : k = 0
  · simp [poisson, hk]
  rw [poisson, green, ite_eq_right (abs_ne_zero.mpr hk)]
  have h := abs_ne_zero.mpr hk
  field_simp
  simp [sq_abs]

theorem slab_L1 (h : ℝ) : Integrable (slab h) :=
  (integrableOn_const (measure_Icc_lt_top (a := (0 : ℝ)) (b := h)).ne).integrable_indicator
    measurableSet_Icc

theorem slab_L2 (h : ℝ) : MemLp (slab h) 2 := by
  exact memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (.inr measure_Icc_lt_top.ne)

theorem slab_mass {h : ℝ} (hh : 0 ≤ h) : (∫ z, slab h z * slab h z) = h := by
  have e : ∀ z, slab h z * slab h z = slab h z := by
    intro z
    by_cases hz : z ∈ Icc 0 h <;> simp [slab, hz]
  simp_rw [e]
  rw [slab, integral_indicator measurableSet_Icc, setIntegral_const]
  simp [Real.volume_real_Icc_of_le hh]

/-- The formula on both faces as well as in the slab. -/
theorem response_interior (k : ℝ) {h z : ℝ} (hz : z ∈ Icc 0 h) :
    response k h z = 1 - (exp (-|k| * z) + exp (-|k| * (h - z))) / 2 := by
  let L (c : ℝ) := exp (-|k| * (z - c)) / 2
  let R (c : ℝ) := -exp (-|k| * (c - z)) / 2
  have hi : Continuous (fun c => poisson k (z - c)) := by unfold poisson; fun_prop
  have hl (c : ℝ) (hc : c ∈ uIcc 0 z) :
      HasDerivAt L (poisson k (z - c)) c := by
    rw [uIcc_of_le hz.1] at hc
    unfold L
    convert (((((hasDerivAt_id' c).const_sub z).const_mul (-|k|)).exp).div_const 2) using 1
    rw [poisson, abs_of_nonneg (sub_nonneg.mpr hc.2)]
    ring
  have hr (c : ℝ) (hc : c ∈ uIcc z h) :
      HasDerivAt R (poisson k (z - c)) c := by
    rw [uIcc_of_le hz.2] at hc
    unfold R
    convert (((((hasDerivAt_id' c).sub_const z).const_mul (-|k|)).exp).neg.div_const 2) using 1
    rw [poisson, abs_of_nonpos (sub_nonpos.mpr hc.1), neg_sub]
    ring
  rw [response, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hz.1.trans hz.2),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 z)
      (hi.intervalIntegrable z h),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hl (hi.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hr (hi.intervalIntegrable _ _)]
  simp only [L, R, sub_self, mul_zero, exp_zero, sub_zero]
  ring

/-- The value at zero follows from the zero source, without dividing by k. -/
theorem response_zero (h z : ℝ) : response 0 h z = 0 := by simp [response, poisson]

/-- Thickness times the effective multiplier, for nonzero angular frequency. -/
theorem response_integral {k h : ℝ} (hk : k ≠ 0) (hh : 0 < h) :
    (∫ z in Icc 0 h, response k h z) = h * Multiplier.demag k h := by
  let D (z : ℝ) := 1 - (exp (-|k| * z) + exp (-|k| * (h - z))) / 2
  let F (z : ℝ) := z + (exp (-|k| * z) - exp (-|k| * (h - z))) / (2 * |k|)
  have hk' := abs_ne_zero.mpr hk
  have hd (z : ℝ) : HasDerivAt F (D z) z := by
    unfold F
    convert (hasDerivAt_id' z).add ((((hasDerivAt_id' z).const_mul (-|k|)).exp.sub
      (((hasDerivAt_id' z).const_sub h).const_mul (-|k|)).exp).div_const (2 * |k|)) using 1
    unfold D
    field_simp
    ring
  have hc : Continuous D := by unfold D; fun_prop
  rw [setIntegral_congr_fun measurableSet_Icc (show EqOn (response k h) D (Icc 0 h)
    from fun z hz => response_interior k hz), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hh.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) (hc.intervalIntegrable _ _)]
  simp only [F, Multiplier.demag, sub_zero, sub_self, mul_zero, exp_zero, neg_mul, neg_zero]
  field_simp
  ring


theorem poisson_bound (k t : ℝ) : |poisson k t| ≤ |k| / 2 := by
  rw [poisson, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (abs_nonneg _)))

/-- Weak equation on the entire transverse line. Both the interior and
the exterior response are given by the same Poisson convolution. -/
theorem response_weak (k h : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    (∫ z, response k h z * helmholtz k φ z) = -(k ^ 2) * ∫ c in Icc 0 h, φ c := by
  have hd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have ht : Continuous (helmholtz k φ) :=
    (hd.continuous_deriv le_rfl).sub (continuous_const.mul hφ.continuous)
  have hi : Integrable (helmholtz k φ) :=
    ht.integrable_of_hasCompactSupport (hc.deriv.deriv.sub
      (HasCompactSupport.mul_left (f := fun _ => k ^ 2) hc))
  have hj : IntegrableOn (fun _ : ℝ => |k| / 2) (Icc 0 h) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hi' : Integrable (fun p : ℝ × ℝ => poisson k (p.1 - p.2) * helmholtz k φ p.1)
      (volume.prod (volume.restrict (Icc 0 h))) := by
    refine (hi.mul_prod hj).mono (Continuous.aestronglyMeasurable ?_) ?_
    · unfold poisson
      fun_prop
    filter_upwards with p
    simp only [norm_mul, Real.norm_eq_abs]
    rw [mul_comm, abs_of_nonneg (show 0 ≤ |k| / 2 by positivity)]
    exact mul_le_mul_of_nonneg_left (poisson_bound _ _) (abs_nonneg _)
  simp_rw [response, ← integral_mul_const]
  rw [integral_integral_swap (f := fun z c => poisson k (z - c) * helmholtz k φ z) hi',
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with c
  have he : helmholtz k φ = helmholtz |k| φ := by ext; simp [helmholtz]
  simp_rw [green_source, he, mul_assoc, integral_const_mul, green_weak _ _ hφ hc]

example : (∫ z in Icc (0 : ℝ) 1, response 1 1 z) = exp (-1) := by
  rw [response_integral (by norm_num) (by norm_num)]
  simp [Multiplier.demag]

end MicromagneticDynamicsLaw.FilmSharp
