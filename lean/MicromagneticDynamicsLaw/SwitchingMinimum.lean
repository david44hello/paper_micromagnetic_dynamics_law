-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingLog
public import MicromagneticDynamicsLaw.SwitchingSharp

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real

namespace ConstantPulse

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {T α γ s a b : ℝ}

/-- Angle as a function of the logarithmic half-angle coordinate. -/
def polar (x : ℝ) := 2 * arctan (exp x)

lemma polar_range (x : ℝ) : polar x ∈ Ioo 0 π := by
  unfold polar
  constructor
  · exact mul_pos two_pos (arctan_pos.mpr (exp_pos _))
  · linarith [arctan_lt_pi_div_two (exp x)]

lemma polar_inverse (ha : a ∈ Ioo 0 π) : polar (logTan a) = a := by
  have h1 : 0 < a/2 := by linarith [ha.1]
  have h2 : a/2 < π/2 := by linarith [ha.2]
  rw [polar, logTan, exp_log (tan_pos_of_pos_of_lt_pi_div_two h1 h2),
    arctan_tan (by linarith [pi_pos]) h2]
  ring

lemma polar_deriv (x : ℝ) : HasDerivAt polar (sin (polar x)) x := by
  have h := ((hasDerivAt_arctan (exp x)).comp x (hasDerivAt_exp x)).const_mul 2
  convert h using 1
  · rfl
  rw [sin_eq_two_mul_tan_half_div_one_add_tan_half_sq, polar, mul_div_cancel_left₀ _ two_ne_zero,
    tan_arctan]
  ring

def slope (a b T : ℝ) := (logTan b - logTan a) / T

def angle (a b T t : ℝ) := polar (logTan a + slope a b T * t)

def speed (a b T t : ℝ) := slope a b T * sin (angle a b T t)

def field (a b T α γ : ℝ) := -axialFactor α γ * slope a b T

def path (μ : Measure Vec) [IsFiniteMeasure μ] (a b T α γ : ℝ) :=
  Spiral.curve μ (angle a b T) (speed a b T) α γ

lemma angle_deriv (a b T t : ℝ) : HasDerivAt (angle a b T) (speed a b T t) t := by
  have h : HasDerivAt (fun x => logTan a + slope a b T * x) (slope a b T) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (slope a b T)).const_add (logTan a))
  rw [speed, mul_comm]
  exact (polar_deriv _).comp t h

theorem strong (hv : 0 < V μ) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (a b : ℝ) : Strong (path μ a b T α γ) T α γ s := by
  have hc : Continuous (angle a b T) :=
    continuous_iff_continuousAt.mpr fun t => (angle_deriv a b T t).continuousAt
  exact Spiral.strong hv ht ha hg hs (fun _ _ => polar_range _)
    (fun t _ => angle_deriv a b T t) (continuous_const.mul (continuous_sin.comp hc)).continuousOn

theorem axial (a b T α γ : ℝ) :
    (path μ a b T α γ).Axial axis (fun _ => field a b T α γ) T := by
  filter_upwards [Spiral.axial (μ := μ) (angle a b T) (speed a b T) α γ T] with t h
  have hs : 0 < sin (angle a b T t) := sin_pos_of_mem_Ioo (polar_range _)
  have he : Spiral.amplitude (angle a b T t) (speed a b T t) α γ = field a b T α γ := by
    rw [Spiral.amplitude, speed, ← mul_assoc, mul_div_cancel_right₀ _ hs.ne']
    rfl
  rw [he] at h
  exact h

lemma impulse (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ) (a b : ℝ) :
    axialRms (fun _ => field a b T α γ) T * T = axialFactor α γ * |logTan b - logTan a| := by
  have hk : 0 ≤ axialFactor α γ := by unfold axialFactor; positivity
  rw [axialRms, pulse, integral_constant ht, mul_div_cancel_left₀ _ ht.ne', sqrt_sq_eq_abs,
    field, abs_mul, abs_neg, abs_of_nonneg hk, slope, abs_div, abs_of_pos ht,
    mul_assoc, div_mul_cancel₀ _ ht.ne']

/-- A finite constant axial pulse reaches both prescribed endpoints and attains
the logarithmic cost. `Strong.log_bound` gives optimality over all pulses
satisfying the same endpoint and zero internal force conditions. -/
theorem attainment (hv : 0 < V μ) (ht : 0 < T) (hal : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) :
    let u := path μ a b T α γ
    let A := fun _ : ℝ => field a b T α γ
    Strong u T α γ s ∧ u.Free T ∧ u.Axial axis A T ∧ u.M axis 0 = cos a ∧
      u.M axis T = cos b ∧ axialRms A T * T = axialFactor α γ * |logTan b - logTan a| := by
  refine ⟨strong hv ht hal hg hs a b, Filter.Eventually.of_forall (fun _ => rfl),
    axial _ _ _ _ _, ?_, ?_, impulse ht hal hg _ _⟩
  · rw [path, Spiral.mean_curve hv, angle, mul_zero, add_zero, polar_inverse ha]
  · rw [path, Spiral.mean_curve hv, angle, slope, div_mul_cancel₀ _ ht.ne',
      add_sub_cancel, polar_inverse hb]

/-- The exact symmetric-endpoint factor in Theorem 1.4(b). -/
lemma symmetric_cost (ha : a ∈ Ioo 0 (π/2)) :
    |logTan (π-a) - logTan a| = 2 * log (cot (a/2)) := by
  have h1 : 0 < a/2 := by linarith [ha.1]
  have h2 : a/2 < π/4 := by linarith [ha.2]
  have hl : logTan a < 0 := by
    unfold logTan
    apply log_neg (tan_pos_of_pos_of_lt_pi_div_two h1 (by linarith [pi_pos]))
    rw [← tan_pi_div_four]
    exact tan_lt_tan_of_nonneg_of_lt_pi_div_two h1.le (by linarith [pi_pos]) h2
  have he : logTan (π-a) = -logTan a := by
    rw [logTan, show (π-a)/2 = π/2-a/2 by ring, tan_pi_div_two_sub, log_inv, logTan]
  have hc : cot (a/2) = (tan (a/2))⁻¹ := by rw [cot_eq_cos_div_sin, tan_eq_sin_div_cos, inv_div]
  rw [he, abs_of_nonneg (by linarith), hc, log_inv, logTan]
  ring

/-- Costs of finite RMS axial pulses between the prescribed endpoint means
in the class with zero internal tangent force. -/
def costs (μ : Measure Vec) [IsFiniteMeasure μ] (T α γ s a b : ℝ) : Set ℝ :=
  {c | ∃ (u : Motion μ) (A : ℝ → ℝ), Strong u T α γ s ∧ u.Free T ∧ u.Axial axis A T ∧
    u.M axis 0 = cos a ∧ u.M axis T = cos b ∧ c = axialRms A T * T}

/-- Exact unweighted minimum in the symmetric case, including attainment. -/
theorem minimum (hv : 0 < V μ) (ht : 0 < T) (hal : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (ha : a ∈ Ioo 0 (π/2)) :
    IsLeast (costs μ T α γ s a (π-a)) (axialFactor α γ * (2 * log (cot (a/2)))) := by
  have h0 : a ∈ Ioo 0 π := ⟨ha.1, by linarith [ha.2, pi_pos]⟩
  have h1 : π - a ∈ Ioo 0 π := ⟨by linarith [h0.2], by linarith [h0.1]⟩
  rw [← symmetric_cost ha]
  constructor
  · obtain ⟨sol, hf, hb, hm, hm', he⟩ := attainment hv ht hal hg hs h0 h1
    exact ⟨_, _, sol, hf, hb, hm, hm', he.symm⟩
  · rintro c ⟨u, A, sol, hf, hb, hm, hm', rfl⟩
    exact sol.log_bound axis_unit hf hb h0 h1 hm hm'

open Filter Topology

theorem divergence (hal : 0 < α) (hg : 0 < γ) :
    Tendsto (fun a : ℝ => axialFactor α γ * (2 * log (cot (a/2)))) (𝓝[>] 0) atTop := by
  have ht : Tendsto (fun a : ℝ => tan (a/2)) (𝓝[>] 0) (𝓝[>] 0) := by
    have hc : ContinuousAt (fun a : ℝ => tan (a/2)) 0 := by
      simp only [tan_eq_sin_div_cos]
      apply ContinuousAt.div <;> first | fun_prop | simp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with a ha
      exact tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2])
  have hk : 0 < axialFactor α γ := by unfold axialFactor; positivity
  have hd := ((tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp ht)).const_mul_atTop
    two_pos).const_mul_atTop hk
  simpa only [Function.comp_def, cot_eq_cos_div_sin, tan_eq_sin_div_cos,
    ← log_inv, inv_div] using hd

end ConstantPulse

end MicromagneticDynamicsLaw.Switching
