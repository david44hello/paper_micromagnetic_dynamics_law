-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Profile
public import MicromagneticDynamicsLaw.FourierProfiles

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Sharp

open Set Real

theorem linear_ode_zero {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ x, HasDerivAt f (g x * f x) x) {x : ℝ} (hx : f x = 0) :
    ∀ y, f y = 0 := by
  let G (y : ℝ) := ∫ t in (0 : ℝ)..y, g t
  have hG (y : ℝ) : HasDerivAt G (g y) y :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hu (y : ℝ) : HasDerivAt (fun z => f z * exp (-G z)) 0 y := by
    apply ((hf y).mul (hG y).neg.exp).congr_deriv
    simp only [Pi.neg_apply]
    ring
  intro y
  have h := is_const_of_deriv_eq_zero (fun z => (hu z).differentiableAt)
    (fun z => (hu z).deriv) y x
  simp only [hx, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right (exp_pos _).ne'

/-- The logistic profile cannot meet a pole at a finite coordinate. -/
lemma nonpolar (f : ℝ → ℝ) (Δ : ℝ) (hb : ∀ x, |f x| ≤ 1)
    (hd : ∀ x, HasDerivAt f (-(1 - f x ^ 2) / Δ) x)
    (hl : Tendsto f atBot (𝓝 1)) (hr : Tendsto f atTop (𝓝 (-1))) :
    ∀ x, |f x| < 1 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  intro x
  apply lt_of_le_of_ne (hb x)
  intro he
  rcases (abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp he with hp | hp
  · have hz := linear_ode_zero (f := fun t => 1-f t) (g := fun t => (1+f t)/Δ)
      (by fun_prop) (fun t => ((hd t).const_sub 1).congr_deriv (by ring))
      (x := x) (by simp [hp])
    have ht : Tendsto f atTop (𝓝 1) := tendsto_const_nhds.congr
      (fun t => sub_eq_zero.mp (hz t))
    have := tendsto_nhds_unique ht hr
    norm_num at this
  · have hz := linear_ode_zero (f := fun t => 1+f t) (g := fun t => -(1-f t)/Δ)
      (by fun_prop) (fun t => ((hd t).const_add 1).congr_deriv (by ring))
      (x := x) (by simp [hp])
    have ht : Tendsto f atBot (𝓝 (-1)) := tendsto_const_nhds.congr
      (fun t => by have := hz t; change (-1 : ℝ) = f t; linarith)
    have := tendsto_nhds_unique hl ht
    norm_num at this

/-- An a.e. equation with continuous right side gives a classical derivative
for the absolutely continuous scalar representative. -/
lemma continuous_rhs {f g : ℝ → ℝ}
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hg : Continuous g) (hd : ∀ᵐ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt f (g x) x := by
  have hs : f = fun y => (∫ t in (0:ℝ)..y, g t) + f 0 := by
    ext y
    have hi : (∫ t in (0:ℝ)..y, g t) = ∫ t in (0:ℝ)..y, deriv f t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with t ht
      exact fun _ => ht.deriv.symm
    rw [hi, (hac 0 y).integral_deriv_eq_sub, sub_add_cancel]
  rw [hs]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).add_const _

theorem logistic_shape (f : ℝ → ℝ) (Δ : ℝ) (hΔ : 0 < Δ)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hb : ∀ x, |f x| ≤ 1) (h : ∀ᵐ x, HasDerivAt f (-(1 - f x ^ 2) / Δ) x)
    (hl : Tendsto f atBot (𝓝 1)) (hr : Tendsto f atTop (𝓝 (-1))) :
    ∃ c : ℝ, ∀ x, f x = -Real.tanh ((x - c) / Δ) := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hac (x-1) (x+1)).continuousOn.continuousAt
      (mem_of_superset (Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
        Icc_subset_uIcc)
  have hd : ∀ x, HasDerivAt f (-(1 - f x ^ 2) / Δ) x :=
    continuous_rhs hac (by fun_prop) h
  exact Profile.profile_shape f Δ hΔ (nonpolar _ _ hb hd hl hr) hd

/-- A transverse component has the same center and the same width as the
axial component. In particular its ratio to the transverse envelope is constant. -/
theorem transverse_shape (v : ℝ → ℝ) (Δ c : ℝ)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval v a b)
    (h : ∀ᵐ x, HasDerivAt v (-tanh ((x-c)/Δ) * v x / Δ) x) :
    ∀ x, v x = (cosh ((x-c)/Δ))⁻¹ * v c := by
  have hc : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hac (x-1) (x+1)).continuousOn.continuousAt
      (mem_of_superset (Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1))
        Icc_subset_uIcc)
  have hd : ∀ x, HasDerivAt v (-tanh ((x-c)/Δ) * v x / Δ) x :=
    continuous_rhs hac (by
      have hc' : Continuous Real.tanh := continuous_iff_continuousAt.mpr
        fun x => (Fourier.tanh_deriv x).continuousAt
      exact ((hc'.comp (show Continuous (fun x : ℝ => (x-c)/Δ) by fun_prop)).neg.mul hc).div_const Δ) h
  have hw (x : ℝ) : HasDerivAt (fun t => cosh ((t-c)/Δ) * v t) 0 x := by
    have ha := (((hasDerivAt_id' x).sub_const c).div_const Δ).cosh
    apply (ha.mul (hd x)).congr_deriv
    simp only [tanh_eq_sinh_div_cosh]
    have hcosh := (cosh_pos ((x-c)/Δ)).ne'
    by_cases hΔ : Δ = 0
    · simp [hΔ]
    field_simp
    ring
  intro x
  have hh := is_const_of_deriv_eq_zero (fun z => (hw z).differentiableAt)
    (fun z => (hw z).deriv) x c
  rw [← div_eq_inv_mul, eq_div_iff (cosh_pos _).ne', mul_comm]
  simpa using hh

end MicromagneticDynamicsLaw.Sharp
