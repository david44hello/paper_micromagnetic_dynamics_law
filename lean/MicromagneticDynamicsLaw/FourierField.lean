-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierKernel

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open FourierTransform SchwartzMap
open scoped ContDiff

abbrev Line := Lp (α := ℝ) ℂ 2

theorem fourier_cont {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- Agreement of the unitary Fourier transform and the Fourier integral on L¹ ∩ L².
The identity is first tested against Schwartz functions. -/
theorem fourier_L2_ae {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ⇑(𝓕 (h₂.toLp f) : Line) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (fourier_cont hf).locallyIntegrable
  intro g hgs hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hg₁.toSchwartzMap hg₂
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) G := by
      simp [Lp.toTemperedDistribution_apply, G]
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕 G) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, 𝓕 (G : ℝ → ℂ) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
      rfl
    _ = ∫ x, G x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner G.integrable hf
    _ = _ := by simp [G]

theorem kernel_measurable (a : ℝ) :
    Measurable (fun p : ℝ × ℝ => kernel a (2 * π * p.2) p.1) := by
  unfold kernel
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    measurable_fst (by fun_prop)

theorem kernel_lipschitz {a z w : ℝ} (k : ℝ) (hz : z ∈ Icc (-a) a) (hw : w ∈ Icc (-a) a) :
    |kernel a k z - kernel a k w| ≤ |z - w| := by
  by_cases hk : k = 0
  · simp [hk, kernel]
  let D := fun x : ℝ => exp (-(|k| * a)) * cosh (|k| * x)
  have hd (x : ℝ) : HasDerivAt (kernel a k) (D x) x := by
    unfold kernel D
    simp only [ite_eq_right hk]
    convert ((((hasDerivAt_id' x).const_mul |k|).sinh).const_mul
      (exp (-(|k| * a)))).div_const |k| using 1
    have := abs_ne_zero.mpr hk
    field_simp
  have hb (x : ℝ) (hx : x ∈ Icc (-a) a) : ‖D x‖ ≤ 1 := by
    have hl := mul_le_mul_of_nonneg_left hx.1 (abs_nonneg k)
    have hr := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg k)
    rw [Real.norm_eq_abs]
    unfold D
    rw [abs_of_pos (by positivity), cosh_eq,
      ← mul_div_assoc, mul_add, ← exp_add, ← exp_add]
    have h1 := exp_le_one_iff.mpr (show -(|k| * a) + |k| * x ≤ 0 by linarith)
    have h2 := exp_le_one_iff.mpr (show -(|k| * a) + -(|k| * x) ≤ 0 by linarith)
    linarith
  simpa using (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hb hw hz

def spectrum (a : ℝ) (f : Line) (z ξ : ℝ) : ℂ :=
  kernel a (2 * π * ξ) z • 𝓕 f ξ

theorem spectrum_bound {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) (ξ : ℝ) :
    ‖spectrum a f z ξ‖ ≤ |z| * ‖𝓕 f ξ‖ := by
  rw [spectrum, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_kernel_le (abs_le.mpr hz)) (norm_nonneg _)

theorem spectrum_mem {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    MemLp (spectrum a f z) 2 := by
  refine (Lp.memLp (𝓕 f)).of_le_mul (c := |z|) ?_ (Eventually.of_forall (spectrum_bound f hz))
  exact ((kernel_measurable a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable (𝓕 f))

/-- Interior x-field in the physical variable. Extended by zero outside the slab. -/
def response (a : ℝ) (f : Line) (z : ℝ) : Line :=
  if hz : z ∈ Icc (-a) a then 𝓕⁻ ((spectrum_mem f hz).toLp _) else 0

theorem response_fourier {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    ⇑(𝓕 (response a f z) : Line) =ᵐ[volume] spectrum a f z := by
  rw [response, dite_eq_left hz, fourier_fourierInv_eq]
  exact (spectrum_mem f hz).coeFn_toLp

theorem response_norm {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    ‖response a f z‖ ≤ |z| * ‖f‖ := by
  rw [← Lp.norm_fourier_eq (response a f z), ← Lp.norm_fourier_eq f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [response_fourier f hz] with ξ hξ
  rw [hξ]
  exact spectrum_bound f hz ξ

theorem response_lipschitz {a : ℝ} (f : Line) :
    LipschitzOnWith ‖f‖₊ (response a f) (Icc (-a) a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, coe_nnNorm, mul_comm,
    ← Lp.norm_fourier_eq (response a f z - response a f w), fourier_sub,
    ← Lp.norm_fourier_eq f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [response_fourier f hz, response_fourier f hw,
    Lp.coeFn_sub (𝓕 (response a f z)) (𝓕 (response a f w))] with ξ hξ hη hs
  rw [hs, Pi.sub_apply, hξ, hη, spectrum, spectrum, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (kernel_lipschitz _ hz hw) (norm_nonneg _)

theorem response_neg {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    response a f (-z) = -response a f z := by
  have hz' : -z ∈ Icc (-a) a := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  suffices h : 𝓕 (response a f (-z)) = 𝓕 (-response a f z) by
    simpa using congrArg (fun g : Line => 𝓕⁻ g) h
  rw [FourierTransform.fourier_neg]
  apply Lp.ext
  filter_upwards [response_fourier f hz, response_fourier f hz',
    Lp.coeFn_neg (𝓕 (response a f z))] with ξ hξ hη hs
  rw [hs, Pi.neg_apply, hη, hξ, spectrum, spectrum, kernel_neg, neg_smul]

abbrev film (a : ℝ) : Measure ℝ := volume.restrict (Ioo (-a) a)

theorem response_mem (a : ℝ) (f : Line) : MemLp (response a f) 2 (film a) := by
  apply MemLp.of_bound _ (a * ‖f‖)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := -a) (b := a))] with z hz
    have hz' := Ioo_subset_Icc_self hz
    exact (response_norm f hz').trans
      (mul_le_mul_of_nonneg_right (abs_le.mpr hz') (norm_nonneg _))
  · exact ((response_lipschitz f).continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo

/-- Plancherel estimate on the open film in L²(dz; L²(dx)). -/
theorem film_contraction (a : ℝ) (f : Line) :
    ‖(response_mem a f).toLp _‖ ≤
      a * ‖(memLp_const (μ := film a) (p := 2) f).toLp _‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(response_mem a f).coeFn_toLp,
    (memLp_const (μ := film a) (p := 2) f).coeFn_toLp,
    ae_restrict_mem (measurableSet_Ioo (a := -a) (b := a))] with z hr hc hz
  rw [hr, hc]
  have hz' := Ioo_subset_Icc_self hz
  exact (response_norm f hz').trans
    (mul_le_mul_of_nonneg_right (abs_le.mpr hz') (norm_nonneg _))

theorem real_plancherel (f g : Line) :
    ⟪𝓕 f, 𝓕 g⟫ = ⟪f, g⟫ := by
  have he := norm_add_sq_real (𝓕 f) (𝓕 g)
  rw [← FourierTransform.fourier_add, Lp.norm_fourier_eq, Lp.norm_fourier_eq,
    Lp.norm_fourier_eq, norm_add_sq_real] at he
  linarith

theorem pair_response {a z : ℝ} (f g : Line) (hz : z ∈ Icc (-a) a) :
    ⟪f, response a g z⟫ =
      ∫ ξ, kernel a (2 * π * ξ) z * ⟪𝓕 f ξ, 𝓕 g ξ⟫ := by
  rw [← real_plancherel, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [response_fourier g hz] with ξ hξ
  rw [hξ, spectrum, real_inner_smul_right]

/-- Fubini for the positive half-slab. The L¹ majorant is independent of z. -/
theorem kernel_fubini {a : ℝ} (ha : 0 < a) {p : ℝ → ℝ} (hp : Integrable p) :
    2 * (∫ z in (0 : ℝ)..a, ∫ ξ, kernel a (2 * π * ξ) z * p ξ) =
      ∫ ξ, weight a (2 * π * ξ) * p ξ := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 a)
  have hi : Integrable (Function.uncurry (fun z ξ => kernel a (2 * π * ξ) z * p ξ))
      (μ.prod volume) := by
    refine ((hp.norm.comp_snd μ).const_mul a).mono'
      ((kernel_measurable a).aestronglyMeasurable.mul hp.aestronglyMeasurable.comp_snd) ?_
    have hz : ∀ᵐ q ∂μ.prod (volume : Measure ℝ), q.1 ∈ Ioc 0 a :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hz] with q hq
    have hqa : |q.1| ≤ a := by rw [abs_of_pos hq.1]; exact hq.2
    rw [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_kernel_le hqa).trans hqa) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le ha.le, integral_integral_swap hi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change 2 * (∫ z in Ioc 0 a, kernel a (2 * π * ξ) z * p ξ) = _
  rw [integral_mul_const, ← mul_assoc, ← intervalIntegral.integral_of_le ha.le, kernel_integral]

theorem signed_pair {a : ℝ} (ha : 0 < a) (f g : Line) :
    2 * (∫ z in (0 : ℝ)..a, ⟪f, response a g z⟫) =
      ∫ ξ, weight a (2 * π * ξ) * ⟪𝓕 f ξ, 𝓕 g ξ⟫ := by
  rw [← kernel_fubini ha (L2.integrable_inner (𝕜 := ℝ) (𝓕 f) (𝓕 g))]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha.le]
  intro z hz
  exact pair_response _ _ ⟨by linarith [hz.1], hz.2⟩

end MicromagneticDynamicsLaw.Fourier
