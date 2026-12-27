-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierProfiles
public import MicromagneticDynamicsLaw.FourierField

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

/-- Fourier integral of a real profile, in cycles per unit length. -/
def transform (f : ℝ → ℝ) (ξ : ℝ) : ℂ := 𝓕 (fun x => (f x : ℂ)) ξ

theorem transform_zero (f : ℝ → ℝ) : transform f 0 = ↑(∫ x, f x) := by
  simp [transform, Real.fourier_real_eq_integral_exp_smul, integral_complex_ofReal]

theorem transform_dilate (f : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (ξ : ℝ) :
    transform (fun x => f (x / d)) ξ = d • transform f (d * ξ) := by
  unfold transform
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← abs_of_pos hd, ← Measure.integral_comp_div]
  simp only [abs_of_pos hd]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have he : -2 * π * (x / d) * (d * ξ) = -2 * π * x * ξ := by field_simp
  simp only [he]

theorem transform_normalized_dilate (f : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (ξ : ℝ) :
    transform (fun x => f (x / d) / d) ξ = transform f (d * ξ) := by
  calc
    _ = d⁻¹ • transform (fun x => f (x / d)) ξ := by
      unfold transform
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      simp [Complex.real_smul, div_eq_mul_inv, mul_comm, mul_assoc]
    _ = _ := by rw [transform_dilate f hd, inv_smul_smul₀ hd.ne']

theorem transform_bound (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (ξ : ℝ) :
    ‖transform f ξ‖ ≤ ∫ x, f x := by
  refine (Real.norm_fourier_le_integral_norm (fun x => (f x : ℂ)) ξ).trans_eq ?_
  simp [Real.norm_eq_abs, abs_of_nonneg (hf _)]

def overlap (ξ : ℝ) : ℝ := ⟪transform sech ξ, transform (fun x => sech x ^ 2) ξ⟫

theorem overlap_zero : overlap 0 = 2 * π := by
  rw [overlap, transform_zero, transform_zero, sech_mass, sech_sq_mass]
  simp [mul_comm]

theorem overlap_bound (ξ : ℝ) : ‖overlap ξ‖ ≤ 2 * π := by
  have h := transform_bound sech (fun x => (sech_pos x).le) ξ
  have h' := transform_bound (fun x => sech x ^ 2) (fun x => sq_nonneg _) ξ
  rw [sech_mass] at h
  rw [sech_sq_mass] at h'
  rw [overlap, Real.norm_eq_abs, mul_comm 2]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h h' (norm_nonneg _) pi_pos.le)

theorem overlap_continuous : Continuous overlap := by
  have hi : Integrable sech := by
    simpa [show envelope 1 = sech from funext fun x => by simp [envelope]] using
      envelope_L1 zero_lt_one
  have hj : Integrable (fun x => sech x ^ 2) := by
    simpa [show charge 1 = (fun x => sech x ^ 2) from funext fun x => by simp [charge]] using
      charge_L1 zero_lt_one
  exact (fourier_cont hi.ofReal).inner (𝕜 := ℝ) (fourier_cont hj.ofReal)

/-- Fourier expression at aspect ratio R = h / Δ. In the rescaled integral
u = 2π a ξ, the profile frequencies are Δξ = u / (π R). -/
def scaledRatio (R : ℝ) : ℝ :=
  (∫ u : ℝ, density |u| * overlap (u / (π * R))) / (8 * π)

theorem scaledRatio_limit : Tendsto scaledRatio atTop (𝓝 (log 2)) := by
  let F (R u : ℝ) := density |u| * overlap (u / (π * R))
  have hI : Tendsto (fun R => ∫ u, F R u) atTop
      (𝓝 (∫ u : ℝ, density |u| * (2 * π))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => density |u| * (2 * π))
    · filter_upwards with R
      have hc := overlap_continuous
      unfold F density
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards with R
      filter_upwards with u
      unfold F
      rw [norm_mul, Real.norm_eq_abs (density _), abs_of_nonneg (density_nonneg _)]
      exact mul_le_mul_of_nonneg_left (overlap_bound _) (density_nonneg _)
    · exact density_abs_integrable.mul_const _
    filter_upwards with u
    have hq : Tendsto (fun R => u / (π * R)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop pi_pos)
    rw [← overlap_zero]
    exact ((overlap_continuous.tendsto 0).comp hq).const_mul _
  have ht := hI.div_const (8 * π)
  rw [integral_mul_const, density_abs_value, show 4 * log 2 * (2 * π) / (8 * π) = log 2 by
    have := pi_pos
    field_simp
    norm_num] at ht
  exact ht

theorem weight_dilate {a k : ℝ} (ha : 0 < a) (hk : k ≠ 0) :
    weight a k = a ^ 2 * density |a * k| := by
  rw [weight, ite_eq_right hk, density, sq_abs, abs_mul, abs_of_pos ha, mul_comm a |k|]
  field_simp

/-- Change of variables in the full signed pairing, including the measure
Jacobian and division by the physical mass (2a)(2Δ) per unit lateral length. -/
theorem rescale {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∫ ξ, weight a (2 * π * ξ) * (d * overlap (d * ξ))) / ((2 * a) * (2 * d)) =
      scaledRatio (2 * a / d) := by
  let F (u : ℝ) := density |u| * overlap (u / (π * (2 * a / d)))
  have he : (∫ ξ, weight a (2 * π * ξ) * (d * overlap (d * ξ))) =
      (a ^ 2 * d) * (∫ ξ, F ((2 * π * a) * ξ)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with ξ hξ
    have hk : 2 * π * ξ ≠ 0 := by positivity
    rw [weight_dilate ha hk]
    change _ = (a ^ 2 * d) * (density |2 * π * a * ξ| *
      overlap (2 * π * a * ξ / (π * (2 * a / d))))
    have hπ := pi_pos
    rw [show a * (2 * π * ξ) = 2 * π * a * ξ by ring,
        show 2 * π * a * ξ / (π * (2 * a / d)) = d * ξ by field_simp]
    ring
  rw [he, Measure.integral_comp_mul_left F, abs_of_pos (by positivity), smul_eq_mul]
  change _ = (∫ u, F u) / (8 * π)
  have := pi_pos
  field_simp
  ring

def realLine {f : ℝ → ℝ} (hf : MemLp f 2) : Line := (hf.ofReal (K := ℂ)).toLp _

theorem fourier_realLine {f : ℝ → ℝ} (hf : MemLp f 2) (hi : Integrable f) :
    ⇑(𝓕 (realLine hf) : Line) =ᵐ[volume] transform f :=
  fourier_L2_ae hi.ofReal hf.ofReal

/-- Ratio of the sign-twisted pairing to the transverse mass. The two
negative factors are Jm's x component and the x derivative of m_z. -/
def signRatio (a : ℝ) {d : ℝ} (hd : 0 < d) : ℝ :=
  (2 * ∫ z in (0 : ℝ)..a, ⟪realLine (envelope_L2 hd),
    response a (realLine (charge_L2 hd)) z⟫) / ((2 * a) * (2 * d))

theorem signRatio_eq {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    signRatio a hd = scaledRatio (2 * a / d) := by
  rw [signRatio, signed_pair ha, ← rescale ha hd]
  congr 1
  apply integral_congr_ae
  filter_upwards [fourier_realLine (envelope_L2 hd) (envelope_L1 hd),
    fourier_realLine (charge_L2 hd) (charge_L1 hd)] with ξ he hc
  rw [he, hc]
  change _ * ⟪transform (fun x => sech (x / d)) ξ,
    transform (fun x => sech (x / d) ^ 2 / d) ξ⟫ = _
  rw [transform_dilate sech hd, transform_normalized_dilate (fun x => sech x ^ 2) hd,
    real_inner_smul_left, overlap]

theorem response_neg_input {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    response a (-f) z = -response a f z := by
  suffices h : 𝓕 (response a (-f) z) = 𝓕 (-response a f z) by
    simpa using congrArg (fun g : Line => 𝓕⁻ g) h
  rw [FourierTransform.fourier_neg]
  apply Lp.ext
  filter_upwards [response_fourier (-f) hz, response_fourier f hz,
    Lp.coeFn_neg (𝓕 (response a f z)), Lp.coeFn_neg (𝓕 f)] with ξ hm hp he hn
  rw [he, Pi.neg_apply, hm, hp, spectrum, spectrum, FourierTransform.fourier_neg, hn,
    Pi.neg_apply, smul_neg]

/-- Pairing the complex L² representative with a real envelope picks out
exactly the physical real part. -/
theorem realLine_pair {f : ℝ → ℝ} (hf : MemLp f 2) (v : Line) :
    ⟪realLine hf, v⟫ = ∫ x, f x * (v x).re := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp] with x hx
  rw [realLine, hx]
  change (v x * (starRingEnd ℂ) (f x : ℂ)).re = _
  simp [mul_comm]

theorem continuous_twist (δ : ℝ) : Continuous (fun z => tanh (z / δ)) :=
  (continuous_iff_continuousAt.mpr (fun x => (tanh_deriv x).continuousAt)).comp
    (continuous_id.div_const _)

theorem twist_half {a : ℝ} (ha : 0 < a) (δ : ℝ) (f g : Line) :
    (∫ z in Ioo (-a) a, tanh (z / δ) * ⟪f, response a g z⟫) =
      2 * (∫ z in (0 : ℝ)..a, tanh (z / δ) * ⟪f, response a g z⟫) := by
  let p (z : ℝ) := tanh (z / δ) * ⟪f, response a g z⟫
  have hc : ContinuousOn p (Icc (-a) a) :=
    (continuous_twist δ).continuousOn.mul
      (continuousOn_const.inner (𝕜 := ℝ) (response_lipschitz g).continuousOn)
  have h₁ : IntervalIntegrable p volume (-a) 0 :=
    (hc.mono (Icc_subset_Icc le_rfl ha.le)).intervalIntegrable_of_Icc (by linarith)
  have h₂ : IntervalIntegrable p volume 0 a :=
    (hc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc ha.le
  have hs : (∫ z in -a..0, p z) = ∫ z in (0 : ℝ)..a, p z := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := a) p
    rw [neg_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.le]
    intro z hz
    have hz' : z ∈ Icc (-a) a := ⟨by linarith [hz.1], hz.2⟩
    simp [p, neg_div, tanh_neg, response_neg g hz']
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hs, two_mul]

theorem twist_limit {a : ℝ} (ha : 0 < a) (f g : Line) :
    Tendsto (fun δ => ∫ z in Ioo (-a) a, tanh (z / δ) * ⟪f, response a g z⟫)
      (𝓝[>] 0) (𝓝 (2 * ∫ z in (0 : ℝ)..a, ⟪f, response a g z⟫)) := by
  simp_rw [twist_half ha, intervalIntegral.integral_of_le ha.le]
  apply Tendsto.const_mul
  have hc : ContinuousOn (fun z => ⟪f, response a g z⟫) (Icc (0 : ℝ) a) :=
    (continuousOn_const.inner (𝕜 := ℝ) (response_lipschitz g).continuousOn).mono
      (Icc_subset_Icc (by linarith) le_rfl)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖⟪f, response a g z⟫‖) ?_ ?_ (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm ?_
  · filter_upwards with δ
    exact (((continuous_twist δ).continuousOn.mul hc).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards with δ
    filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs (tanh _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_lt_one _).le
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := a))] with z hz
    have ht : Tendsto (fun δ => z / δ) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hz.1
    simpa using (tanh_top.comp ht).mul_const ⟪f, response a g z⟫

/-- The common positive prefactor C is μ₀ Mₛ² Lᵧ. The transverse gradient
for the y-uniform wall has only the x component in the torque integral. -/
def wallTorque (C a δ : ℝ) {d : ℝ} (hd : 0 < d) : ℝ :=
  C * ∫ z in Ioo (-a) a, ∫ x : ℝ,
    (-(tanh (z / δ) * envelope d x)) * (response a (-realLine (charge_L2 hd)) z x).re

def wallMass (a d : ℝ) : ℝ :=
  ∫ _z in Ioo (-a) a, ∫ x : ℝ, (1 - (-tanh (x / d)) ^ 2)

theorem wallMass_eq {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    wallMass a d = 2 * a * (2 * d) := by
  unfold wallMass
  simp_rw [neg_sq, ← sech_sq]
  rw [show (∫ x, sech (x / d) ^ 2) = 2 * d from envelope_sq_mass hd, setIntegral_const,
    Real.volume_real_Ioo, max_eq_left (by linarith), smul_eq_mul]
  ring

theorem wallTorque_eq (C a δ : ℝ) {d : ℝ} (hd : 0 < d) :
    wallTorque C a δ hd = C * ∫ z in Ioo (-a) a,
      tanh (z / δ) * ⟪realLine (envelope_L2 hd), response a (realLine (charge_L2 hd)) z⟫ := by
  unfold wallTorque
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  dsimp only
  rw [response_neg_input _ (Ioo_subset_Icc_self hz), realLine_pair, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_neg (response a (realLine (charge_L2 hd)) z)] with x hx
  rw [hx, Pi.neg_apply, Complex.neg_re]
  ring

theorem smooth_wall_limit {C a d : ℝ} (hC : 0 < C) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun δ => wallTorque C a δ hd / (C * wallMass a d)) (𝓝[>] 0)
      (𝓝 (signRatio a hd)) := by
  simp_rw [wallTorque_eq, wallMass_eq ha hd, mul_div_mul_left _ _ hC.ne']
  exact (twist_limit ha _ _).div_const _

/-- The iterated limit for the Fourier field. Both thickness and wall width
may vary along any filter for which the aspect ratio tends to infinity. -/
theorem thick_film {ι : Type*} {l : Filter ι} {C a d : ι → ℝ}
    (hC : ∀ i, 0 < C i) (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (hR : Tendsto (fun i => 2 * a i / d i) l atTop) :
    Tendsto (fun i => limUnder (𝓝[>] 0)
      (fun δ => wallTorque (C i) (a i) δ (hd i) / (C i * wallMass (a i) (d i)))) l
      (𝓝 (log 2)) := by
  refine (scaledRatio_limit.comp hR).congr' (Eventually.of_forall fun i => ?_)
  exact (signRatio_eq (ha i) (hd i)).symm.trans
    (smooth_wall_limit (hC i) (ha i) (hd i)).limUnder_eq.symm

end MicromagneticDynamicsLaw.Fourier
