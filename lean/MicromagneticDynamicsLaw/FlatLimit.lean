-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Flatten

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Flat

open Set Real
open scoped ContDiff

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
variable {a : ℝ} (ha : 0 < a)

/-- Signed torque density with the actual field, evaluated at the original
depth z. Only the transverse spin uses the flattened coordinate. -/
def density (d δ : ℝ) (p : Y × ℝ × ℝ) :=
  ⟪Complex.I * twist d δ (flatten ha p.2.1) p.2.2, longitudinal a (deriv (normal d)) p⟫

def weight {a : ℝ} (d : ℝ) (p : Y × ℝ × ℝ) :=
  -envelope d p.2.2 * (longitudinal a (deriv (normal d)) p).re

omit [MeasurableSpace Y] in
theorem density_eq (d δ : ℝ) (p : Y × ℝ × ℝ) :
    density ha d δ p = tanh (flatten ha p.2.1 / δ) * weight (a := a) d p := by
  let v := longitudinal a (deriv (normal d)) p
  change (v * (starRingEnd ℂ) (Complex.I * twist d δ (flatten ha p.2.1) p.2.2)).re =
    _ * (-envelope d p.2.2 * v.re)
  have he : (v.re : ℂ) = v := sheetField_real _ _ _ _
  conv_lhs => rw [← he]
  simp [twist, -Complex.ofReal_tanh]
  ring

theorem weight_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (weight (a := a) d) (slab ν a) := by
  have hi := longitudinal_mem ν a (charge_L1 hd).neg (charge_L2 hd).neg
  unfold weight
  simp_rw [normal_deriv]
  exact (finite_envelope ν a hd).2.neg.integrable_mul hi.re

theorem weighted_integrable {d : ℝ} (hd : 0 < d) {b : Y × ℝ × ℝ → ℝ}
    (hb : Measurable b) :
    Integrable (fun p => tanh (b p) * weight (a := a) d p) (slab ν a) := by
  have hw := weight_integrable (a := a) ν hd
  apply hw.norm.mono' ((tanh_smooth.continuous.measurable.comp hb).aestronglyMeasurable.mul
    hw.aestronglyMeasurable)
  filter_upwards with p
  rw [Pi.mul_apply, Function.comp_apply, norm_mul, Real.norm_eq_abs (tanh _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_lt_one _).le

/-- The change in the actual torque tends to zero. No joint limit in
thickness and twist scale is used. -/
theorem change_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun δ => (∫ p, density ha d δ p ∂slab ν a) -
      (∫ p, torqueDensity a d δ p.2 ∂slab ν a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let f (δ : ℝ) (p : Y × ℝ × ℝ) := tanh (flatten ha p.2.1 / δ) * weight (a := a) d p
  let g (δ : ℝ) (p : Y × ℝ × ℝ) := tanh (p.2.1 / δ) * weight (a := a) d p
  have hi (δ : ℝ) : Integrable (f δ) (slab ν a) :=
    weighted_integrable ν hd (((smooth ha).continuous.measurable.comp measurable_snd.fst).div_const _)
  have hj (δ : ℝ) : Integrable (g δ) (slab ν a) :=
    weighted_integrable ν hd (measurable_snd.fst.div_const _)
  have hlim : Tendsto (fun δ => ∫ p, f δ p - g δ p ∂slab ν a) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : Y × ℝ × ℝ, (0:ℝ) ∂slab ν a)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p => 2 * ‖weight (a := a) d p‖) ?_ ?_ ((weight_integrable ν hd).norm.const_mul 2) ?_
    · exact .of_forall fun δ => ((hi δ).sub (hj δ)).aestronglyMeasurable
    · filter_upwards with δ
      filter_upwards with p
      unfold f g
      rw [← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (add_le_add (abs_tanh_lt_one _).le (abs_tanh_lt_one _).le).trans_eq (by norm_num)
    · filter_upwards with p
      simpa only [f, g, sub_mul, zero_mul] using
        (same_limit ha p.2.1).mul_const (weight (a := a) d p)
  rw [integral_zero] at hlim
  refine hlim.congr' (.of_forall fun δ => ?_)
  rw [integral_sub (hi δ) (hj δ)]
  congr 1
  · exact integral_congr_ae (.of_forall fun p => (density_eq ha d δ p).symm)
  · apply integral_congr_ae
    filter_upwards with p
    rw [show p.2 = (p.2.1, p.2.2) from rfl,torqueDensity_eq]
    unfold g weight longitudinal
    ring

def ratio (C d δ : ℝ) :=
  (C * ∫ p, density ha d δ p ∂slab ν a) / (C * ∫ p, 1 - normal d p.2.2 ^ 2 ∂slab ν a)

theorem limit [NeZero ν] {d C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    Tendsto (ratio ν ha C d) (𝓝[>] (0:ℝ)) (𝓝 (scaledRatio (2 * a / d))) := by
  have he := ratio_twist_limit ν hC (show 0 < 2 * a by positivity) hd
  let N := C * ∫ p, 1 - normal d p.2.2 ^ 2 ∂slab ν a
  have ht := he.add (((change_limit ν ha hd).const_mul C).div_const N)
  rw [mul_zero, zero_div, add_zero] at ht
  refine ht.congr' (.of_forall fun δ => ?_)
  unfold Fourier.ratio torqueII ratio N
  rw [show 2 * a / 2 = a by ring]
  ring

end MicromagneticDynamicsLaw.Fourier.Flat
