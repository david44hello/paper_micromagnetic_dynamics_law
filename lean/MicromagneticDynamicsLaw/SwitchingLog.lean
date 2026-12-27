-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingRotation

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real Filter Topology

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {u : Motion μ} {T α γ s : ℝ} {z : Vec} {A : ℝ → ℝ}

/-- Axial exchange-only dynamics on a uniform state have zero internal tangent force. -/
def Motion.Free (u : Motion μ) (T : ℝ) : Prop := ∀ᵐ t ∂window T, u.h t = 0

def axialFactor (α γ : ℝ) : ℝ := (1 + α ^ 2) / (α * γ)

/-- Regularized hyperbolic arctangent scaled by the axial prefactor. -/
def latitude (k r x : ℝ) := k / 2 * (log (1 + r*x) - log (1 - r*x))

lemma latitude_deriv {x r : ℝ} (h : r*x ∈ Ioo (-1) 1) (k : ℝ) :
    HasDerivAt (latitude k r) (k * r / (1 - (r*x) ^ 2)) x := by
  have hp : 1 + r*x ≠ 0 := by linarith [h.1]
  have hm : 1 - r*x ≠ 0 := by linarith [h.2]
  have hd : HasDerivAt (fun t : ℝ => r*t) r x := by
    simpa using (hasDerivAt_id' x).const_mul r
  have hf := ((((hasDerivAt_const x (1 : ℝ)).add hd).log hp).sub
    (((hasDerivAt_const x (1 : ℝ)).sub hd).log hm)).const_mul (k/2)
  convert hf using 1
  · rfl
  simp only [Pi.add_apply, Pi.sub_apply, zero_add, zero_sub]
  rw [show 1 - (r*x) ^ 2 = (1 + r*x) * (1 - r*x) by ring]
  field_simp
  ring

lemma latitude_smooth {x r : ℝ} (h : r*x ∈ Ioo (-1) 1) (k : ℝ) :
    ContDiffAt ℝ 1 (latitude k r) x := by
  have hd : ContDiffAt ℝ 1 (fun t : ℝ => r*t) x := contDiffAt_const.mul contDiffAt_id
  have hp : 1 + r*x ≠ 0 := by linarith [h.1]
  have hm : 1 - r*x ≠ 0 := by linarith [h.2]
  exact contDiffAt_const.mul (((contDiffAt_const.add hd).log hp).sub
    ((contDiffAt_const.sub hd).log hm))

namespace Strong

variable (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
include sol hz

/-- Zero internal force gives a pointwise bound on the longitudinal rate
with the full squared polar weight on the right. -/
theorem axial_pointwise (hf : u.Free T) (hb : u.Axial z A T) :
    ∀ᵐ t ∂window T,
      (axialFactor α γ * u.D z t) ^ 2 ≤ (A t * (1 - u.M z t ^ 2)) ^ 2 := by
  filter_upwards [sol.equation, hf, hb] with t ht h0 hB
  have hi : SpinSymm hz (u.m t) (u.h t) := by simp [SpinSymm, h0]
  have ha := sol.damping_pos
  have hg := sol.gyro_pos
  have hv := sol.volume_pos
  have hd := ht.axial_rate hz hv ha hi hB
  have hpow := ht.power
  rw [hB, real_inner_smul_left, mean_mul hv, h0, inner_zero_left, sub_zero] at hpow
  have h : axialFactor α γ * (u.D z t ^ 2 / (1 - u.M z t ^ 2)) ≤ A t * u.D z t := by
    apply le_of_mul_le_mul_left _ (mul_pos hg hv)
    rw [axialFactor, ← div_div, Motion.D, Motion.M]
    unfold rate at hd
    rw [← hpow] at hd
    convert hd using 1 <;> field_simp
  by_cases hzero : u.D z t = 0
  · rw [hzero, mul_zero, sq, zero_mul]
    positivity
  have hw : 0 < 1 - u.M z t ^ 2 := lt_of_le_of_ne (weight_nonneg hv ht.unit hz)
    (fun he => hzero (velocity_at_pole hz hv ht.unit ht.tangent he.symm))
  rw [← mul_div_assoc, div_le_iff₀ hw] at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hzero)
  have hk : 0 < axialFactor α γ := by unfold axialFactor; positivity
  linarith only [pow_le_pow_left₀ (mul_nonneg hk.le (sq_nonneg _)) h 2]

theorem latitude_estimate (hf : u.Free T) (hb : u.Axial z A T) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    |latitude (axialFactor α γ) r (u.M z T) - latitude (axialFactor α γ) r (u.M z 0)| ≤
      axialRms A T * T := by
  let k := axialFactor α γ
  have hsm : ∀ x ∈ Icc (-1) 1, ContDiffAt ℝ 1 (latitude k r) x :=
    fun _ hx => latitude_smooth (scaled_interior hr hx) _
  have h : (latitude k r (u.M z T) - latitude k r (u.M z 0)) ^ 2 ≤ T * pulse A T := by
    refine sol.observable hz (g := latitude k r) (fun x hx => (hsm x hx).contDiffWithinAt)
      (sol.axial_memLp hz hb).integrable_sq ?_ (fun x hx => (hsm x hx).differentiableAt one_ne_zero)
    filter_upwards [sol.axial_pointwise hz hf hb, sol.weight_pos_ae hz,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hrate hw ht
    have hi := scaled_interior hr (sol.mean_range hz (Ioc_subset_Icc_self ht))
    have hpos : 0 < 1 - (r * u.M z t) ^ 2 := by nlinarith [hi.1, hi.2]
    have hle : 1 - u.M z t ^ 2 ≤ 1 - (r * u.M z t) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show r ^ 2 ≤ 1 by nlinarith [hr.1, hr.2])
        (sq_nonneg (u.M z t))]
    rw [(latitude_deriv hi k).deriv, div_mul_eq_mul_div, div_pow,
      div_le_iff₀ (sq_pos_of_pos hpos)]
    calc
      _ = r ^ 2 * (k * u.D z t) ^ 2 := by ring
      _ ≤ (k * u.D z t) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hr.1, hr.2])
      _ ≤ (A t * (1 - u.M z t ^ 2)) ^ 2 := hrate
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hle 2) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) sol.time_pos.le)
  have hp : 0 ≤ pulse A T := integral_nonneg (fun _ => sq_nonneg _)
  have ht := sol.time_pos
  rw [sq_abs, mul_pow, sq_sqrt (div_nonneg hp ht.le)]
  refine h.trans_eq ?_
  field_simp

end Strong

lemma latitude_continuous {x : ℝ} (hx : x ∈ Ioo (-1) 1) (k : ℝ) :
    ContinuousAt (fun r => latitude k r x) 1 := by
  have hp : 1 + 1*x ≠ 0 := by linarith [hx.1]
  have hm : 1 - 1*x ≠ 0 := by linarith [hx.2]
  have hd : ContinuousAt (fun r : ℝ => r*x) 1 := continuousAt_id.mul continuousAt_const
  exact continuousAt_const.mul (((continuousAt_const.add hd).log hp).sub
    ((continuousAt_const.sub hd).log hm))

/-- Eliminate the logarithms before passing to a pole. -/
lemma latitude_comparison {x y L k : ℝ} (hk : 0 < k) (hx : x ∈ Icc (-1) 1)
    (hy : y ∈ Icc (-1) 1)
    (h : ∀ r ∈ Ioo 0 1, latitude k r x - latitude k r y ≤ L) :
    (1 + x) * (1 - y) ≤ exp (2*L/k) * ((1 - x) * (1 + y)) := by
  let f (r : ℝ) := (1 + r*x) * (1 - r*y)
  let g (r : ℝ) := exp (2*L/k) * ((1 - r*x) * (1 + r*y))
  have hc : Continuous f := by unfold f; fun_prop
  have hd : Continuous g := by unfold g; fun_prop
  have he : f 1 ≤ g 1 := by
    apply le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Iio 1) (x := 1))
      (hd.continuousWithinAt (s := Iio 1) (x := 1))
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    have h1 := scaled_interior hr hx
    have h2 := scaled_interior hr hy
    have hp : 0 < 1 + r*x := by linarith [h1.1]
    have hm : 0 < 1 - r*x := by linarith [h1.2]
    have hq : 0 < 1 + r*y := by linarith [h2.1]
    have hn : 0 < 1 - r*y := by linarith [h2.2]
    unfold f g
    rw [← div_le_iff₀ (mul_pos hm hq), ← log_le_iff_le_exp (by positivity),
      log_div (by positivity) (by positivity), log_mul hp.ne' hn.ne', log_mul hm.ne' hq.ne',
      le_div_iff₀ hk]
    have hb := h r hr
    unfold latitude at hb
    linarith only [hb]
  simpa [f, g] using he

def logTan (θ : ℝ) := log (tan (θ / 2))

lemma latitude_cos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (k : ℝ) :
    latitude k 1 (cos θ) = -k * logTan θ := by
  have hs : 0 < sin (θ/2) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2, pi_pos])
  have hc : 0 < cos (θ/2) := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
  have hp : 1 + cos θ = 2 * cos (θ/2) ^ 2 := by
    have h := cos_two_mul (θ/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith
  have hm : 1 - cos θ = 2 * sin (θ/2) ^ 2 := by
    have h := cos_two_mul_eq_one_sub (θ/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith
  rw [latitude, one_mul, hp, hm, log_mul two_ne_zero (by positivity),
    log_mul two_ne_zero (by positivity), log_pow, log_pow, logTan, tan_eq_sin_div_cos,
    log_div hs.ne' hc.ne']
  push_cast
  ring

namespace Strong

variable (sol : Strong u T α γ s)
include sol

omit [IsFiniteMeasure μ] in
lemma initial_segment {t : ℝ} (ht : 0 < t) (hle : t ≤ T) : Strong u t α γ s := by
  have h : window t ≤ window T := Measure.restrict_mono (Ioc_subset_Ioc_right hle) le_rfl
  have hc : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.le, uIcc_of_le sol.time_pos.le]
    exact Icc_subset_Icc_right hle
  exact ⟨ht, sol.damping_pos, sol.gyro_pos, sol.spin_pos, sol.volume_pos, sol.path.mono hc,
    ae_mono h sol.velocity, sol.velocity_sq.mono_measure h, sol.field_sq.mono_measure h,
    ae_mono h sol.equation, sol.energy.mono hc, ae_mono h sol.chain⟩

variable (hz : ‖z‖ = 1)
include hz

/-- An initially aligned pole cannot be left by a finite RMS axial pulse in
the absence of internal force. -/
theorem pole_fixed (hf : u.Free T) (hb : u.Axial z A T) (hp : |u.M z 0| = 1) :
    ∀ t ∈ Icc 0 T, u.M z t = u.M z 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with hzero | hpos
  · rw [hzero]
  have hw : window t ≤ window T := Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have he {r : ℝ} (hr : r ∈ Ioo 0 1) := (sol.initial_segment hpos ht.2).latitude_estimate hz
    (ae_mono hw hf) (A := A) (ae_mono hw hb) hr
  have h0 := sol.mean_range hz (left_mem_Icc.mpr sol.time_pos.le)
  have h1 := sol.mean_range hz ht
  have hk : 0 < axialFactor α γ := by
    have hg := sol.gyro_pos
    have ha := sol.damping_pos
    unfold axialFactor
    positivity
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hp with h | h
  · have hle := latitude_comparison (L := axialRms A t * t) hk h0 h1 (fun r hr => by
      rw [← neg_sub]
      exact neg_le_abs _ |>.trans (he hr))
    rw [h] at hle ⊢
    nlinarith [h1.2]
  · have hle := latitude_comparison (L := axialRms A t * t) hk h1 h0
      (fun r hr => (le_abs_self _).trans (he hr))
    rw [h] at hle ⊢
    nlinarith [h1.1]

/-- A sharper unweighted bound for zero internal force and nonpolar endpoints.
No nonpolar assumption on the intermediate times is required. -/
theorem log_bound {a b : ℝ} (hf : u.Free T) (hb : u.Axial z A T)
    (ha : a ∈ Ioo 0 π) (hb' : b ∈ Ioo 0 π) (h0 : u.M z 0 = cos a) (hT : u.M z T = cos b) :
    axialFactor α γ * |logTan b - logTan a| ≤ axialRms A T * T := by
  have hcos : ∀ x ∈ Ioo 0 π, cos x ∈ Ioo (-1) 1 := by
    intro x hx
    have h := sin_pos_of_mem_Ioo hx
    constructor <;> nlinarith [sin_sq_add_cos_sq x]
  let k := axialFactor α γ
  have hle : |latitude k 1 (cos b) - latitude k 1 (cos a)| ≤ axialRms A T * T := by
    have hc := ((latitude_continuous (hcos b hb') k).sub (latitude_continuous (hcos a ha) k)).abs
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio 1))
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    rw [← h0, ← hT]
    exact sol.latitude_estimate hz hf hb hr
  have hk : 0 ≤ k := by
    have hg := sol.gyro_pos
    have hal := sol.damping_pos
    unfold k axialFactor
    positivity
  rw [latitude_cos hb', latitude_cos ha, ← mul_sub, abs_mul, abs_neg, abs_of_nonneg hk] at hle
  exact hle

end Strong

end MicromagneticDynamicsLaw.Switching
