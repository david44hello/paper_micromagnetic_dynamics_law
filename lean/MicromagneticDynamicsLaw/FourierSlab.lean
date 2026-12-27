-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierField
public import MicromagneticDynamicsLaw.FourierGreen

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open FourierTransform SchwartzMap
open scoped ContDiff

/-! A jointly measurable physical representative. A slice of the multiplier
is in L²(dξ), so the inverse transform of the product is an L¹ integral. -/

theorem kernel_frequency_L2 {a z : ℝ} (hz : z ∈ Icc (-a) a) :
    MemLp (fun ξ => kernel a (2 * π * ξ) z) 2 := by
  have hm : Measurable (fun ξ => kernel a (2 * π * ξ) z) :=
    (kernel_measurable a).comp (measurable_const.prodMk measurable_id)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (integrable_inv_one_add_sq.const_mul (a ^ 2 + 1)).mono'
    ((hm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [volume.ae_ne (0 : ℝ)] with ξ hξ
  let k := 2 * π * ξ
  have hk : k ≠ 0 := by unfold k; positivity
  have ha : |z| ≤ a := abs_le.mpr hz
  have hb := (abs_kernel_le (k := k) ha).trans ha
  have hc : |kernel a k z| * (2 * |k|) ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * |k|)).mp (abs_kernel_le_drop hk ha)
    exact hh.trans (sub_le_self _ (exp_pos _).le)
  have hd : |ξ| ≤ 2 * |k| := by
    unfold k
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
  have he := (mul_le_mul_of_nonneg_left hd (abs_nonneg (kernel a k z))).trans hc
  have he' := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, sq_abs, sq_abs, one_pow] at he'
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hb'
  change ‖kernel a k z ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_add, mul_one]
  exact add_le_add hb' he'

theorem spectrum_integrable {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    Integrable (spectrum a f z) :=
  memLp_one_iff_integrable.mp ((kernel_frequency_L2 hz).smul (Lp.memLp (𝓕 f)))

theorem fourierInv_L2_ae {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ⇑(𝓕⁻ (h₂.toLp f) : Line) =ᵐ[volume] 𝓕⁻ f := by
  have hn : Integrable (fun x => f (-x)) := by
    simpa only [neg_one_mul] using hf.comp_mul_left' (show (-1 : ℝ) ≠ 0 by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · rw [Real.fourierInv_eq_fourier_comp_neg]
    exact (fourier_cont hn).locallyIntegrable
  intro g hgs hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hg₁.toSchwartzMap hg₂
  calc
    _ = Lp.toTemperedDistribution (𝓕⁻ (h₂.toLp f)) G := by
      simp [Lp.toTemperedDistribution_apply, G]
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕⁻ G) := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, 𝓕⁻ (G : ℝ → ℂ) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
      rw [SchwartzMap.fourierInv_coe]
    _ = ∫ x, 𝓕 (G : ℝ → ℂ) x • f (-x) := by
      rw [← integral_neg_eq_self]
      simp_rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    _ = ∫ x, G x • 𝓕⁻ f x := by
      rw [Real.fourierInv_eq_fourier_comp_neg]
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner G.integrable hn
    _ = _ := by simp [G]

/-- Coordinates (z,x). -/
def physical (a : ℝ) (f : Line) (p : ℝ × ℝ) : ℂ := 𝓕⁻ (spectrum a f p.1) p.2

theorem physical_slice {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    ⇑(response a f z) =ᵐ[volume] fun x => physical a f (z, x) := by
  rw [response, dite_eq_left hz]
  exact fourierInv_L2_ae (spectrum_integrable f hz) (spectrum_mem f hz)

theorem physical_measurable (a : ℝ) (f : Line) : Measurable (physical a f) := by
  have h : Measurable (fun q : (ℝ × ℝ) × ℝ => spectrum a f q.1.1 q.2) :=
    ((kernel_measurable a).comp ((measurable_fst.fst).prodMk measurable_snd)).smul
      ((Lp.stronglyMeasurable (𝓕 f)).measurable.comp measurable_snd)
  unfold physical
  simp_rw [Real.fourierInv_eq']
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  exact (show Measurable (fun q : (ℝ × ℝ) × ℝ =>
    Complex.exp (↑(2 * π * ⟪q.2, q.1.2⟫) * Complex.I)) by fun_prop).smul h

theorem physical_odd (a : ℝ) (f : Line) (z x : ℝ) :
    physical a f (-z, x) = -physical a f (z, x) := by
  simp [physical, Real.fourierInv_eq, spectrum, kernel_neg, integral_neg]

theorem line_energy (v : Line) : (∫ x, ‖v x‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem slice_energy {a z : ℝ} (f : Line) (hz : z ∈ Icc (-a) a) :
    (∫ x, ‖physical a f (z, x)‖ ^ 2) = ‖response a f z‖ ^ 2 := by
  rw [← line_energy]
  apply integral_congr_ae
  filter_upwards [physical_slice f hz] with x hx
  rw [hx]

/-- The inverse integral is in L² for the product of Lebesgue measures. -/
theorem physical_mem (a : ℝ) (f : Line) :
    MemLp (physical a f) 2 ((film a).prod volume) := by
  have hm := (physical_measurable a f).aestronglyMeasurable (μ := (film a).prod volume)
  rw [memLp_two_iff_integrable_sq_norm hm,
    integrable_prod_iff ((physical_measurable a f).norm.pow_const 2).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := -a) (b := a))] with z hz
    have h := (Lp.memLp _).ae_eq (physical_slice f (Ioo_subset_Icc_self hz))
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  · have h := response_mem a f
    refine ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := -a) (b := a))] with z hz
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact (slice_energy f (Ioo_subset_Icc_self hz)).symm

theorem physical_energy {a : ℝ} (ha : 0 < a) (f : Line) :
    (∫ p, ‖physical a f p‖ ^ 2 ∂(film a).prod volume) ≤ (2 * a) * (a * ‖f‖) ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (physical_mem a f).aestronglyMeasurable).mp (physical_mem a f)
  rw [integral_prod _ hi]
  have hc : (∫ _z, (a * ‖f‖) ^ 2 ∂film a) = 2 * a * (a * ‖f‖) ^ 2 := by
    rw [film, setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith), smul_eq_mul]
    ring
  rw [← hc]
  apply integral_mono_ae hi.integral_prod_left (integrable_const _)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := -a) (b := a))] with z hz
  have hz' := Ioo_subset_Icc_self hz
  rw [slice_energy f hz']
  exact pow_le_pow_left₀ (norm_nonneg _) ((response_norm f hz').trans
    (mul_le_mul_of_nonneg_right (abs_le.mpr hz') (norm_nonneg _))) 2

/-- The lateral factor can be any finite measure, in particular length
measure on the periodic y circle. Coordinates are ordered (y,z,x). -/
def slab {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (a : ℝ) :=
  ν.prod ((film a).prod (volume : Measure ℝ))

/-- The complex number encodes the ordered planar pair (x,y). The
y-uniform reference field has zero y component. -/
def reference {Y : Type*} (a : ℝ) (f : Line) (q : Y × ℝ × ℝ) : ℂ :=
  ((physical a f q.2).re : ℂ)

theorem reference_mem {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (a : ℝ) (f : Line) : MemLp (reference a f) 2 (slab ν a) := by
  have h : MemLp (fun q : Y × ℝ × ℝ => physical a f q.2) 2 (slab ν a) := by
    have hm := (physical_mem a f).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hm.comp_snd).mpr
      (((memLp_two_iff_integrable_sq_norm hm).mp (physical_mem a f)).comp_snd ν)
  exact h.re.ofReal

/-- Reference plus the interior restriction of an L² exterior perturbation. -/
theorem interior_mem {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    (a : ℝ) (f : Line) {e : Y × ℝ × ℝ → ℂ}
    (he : MemLp e 2 (ν.prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))) :
    MemLp (fun q => reference a f q + e q) 2 (slab ν a) :=
  (reference_mem ν a f).add (he.mono_measure
    (Measure.prod_mono le_rfl (Measure.prod_mono Measure.restrict_le_self le_rfl)))

theorem field_energy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℂ} (hv : MemLp v 2 μ) :
    (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖hv.toLp v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (hv.toLp v), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

theorem field_pair {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m v : X → ℂ} (hm : MemLp m 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪m x, v x⟫) μ ∧
    (∫ x, ⟪m x, v x⟫ ∂μ) = ⟪hm.toLp m, hv.toLp v⟫ := by
  have h : (fun x => ⟪hm.toLp m x, hv.toLp v x⟫) =ᵐ[μ] (fun x => ⟪m x, v x⟫) := by
    filter_upwards [hm.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr h, (integral_congr_ae h).symm⟩

/-- Cauchy–Schwarz with the actual transverse mass. Multiplication by i
is the planar quarter-turn. The L² hypothesis on m follows from the
unit-vector identity and integrability of the transverse mass. -/
theorem torque_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {C : ℝ}
    (hC : 0 ≤ C) {m v : X → ℂ} {mz : X → ℝ}
    (hm : AEStronglyMeasurable m μ) (hu : ∀ᵐ x ∂μ, ‖m x‖ ^ 2 = 1 - mz x ^ 2)
    (hw : Integrable (fun x => 1 - mz x ^ 2) μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪Complex.I * m x, v x⟫) μ ∧
    |C * (∫ x, ⟪Complex.I * m x, v x⟫ ∂μ)| ≤
      C * √(∫ x, (1 - mz x ^ 2) ∂μ) * √(∫ x, ‖v x‖ ^ 2 ∂μ) := by
  have hm₂ := (memLp_two_iff_integrable_sq_norm hm).mpr (hw.congr (hu.mono fun _ hx => hx.symm))
  have hJ := hm₂.const_mul Complex.I
  obtain ⟨hi, he⟩ := field_pair hJ hv
  have hW : (∫ x, 1 - mz x ^ 2 ∂μ) = ‖hJ.toLp _‖ ^ 2 := by
    rw [← field_energy hJ]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    simp [hx]
  refine ⟨hi, ?_⟩
  rw [he, abs_mul, abs_of_nonneg hC, hW, field_energy hv,
    sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hC

theorem reference_odd {Y : Type*} (a : ℝ) (f : Line) (y : Y) (z x : ℝ) :
    reference a f (y, -z, x) = -reference a f (y, z, x) := by
  simp [reference, physical_odd]

theorem odd_integral {a : ℝ} (ha : 0 ≤ a) (p : ℝ → ℝ)
    (hp : ∀ z ∈ Icc (-a) a, p (-z) = -p z) :
    (∫ z in Ioo (-a) a, p z) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show -a ≤ a by linarith)]
  have h : (∫ z in -a..a, p (-z)) = ∫ z in -a..a, -p z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : -a ≤ a)]
    exact hp
  rw [intervalIntegral.integral_comp_neg, neg_neg, intervalIntegral.integral_neg] at h
  linarith

/-- Cancellation against any even transverse magnetization, allowing
an additional odd field. Integrability is explicit to justify Fubini. -/
theorem parity_cancellation {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {a : ℝ} (ha : 0 ≤ a) (f : Line) {m e : Y × ℝ × ℝ → ℂ}
    (hm : ∀ y z x, m (y, -z, x) = m (y, z, x))
    (he : ∀ y z x, e (y, -z, x) = -e (y, z, x))
    (hi : Integrable (fun q => ⟪Complex.I * m q, reference a f q + e q⟫) (slab ν a)) :
    (∫ q, ⟪Complex.I * m q, reference a f q + e q⟫ ∂slab ν a) = 0 := by
  rw [slab, integral_prod _ hi]
  have hzero : (∫ _y, (0 : ℝ) ∂ν) = 0 := by simp
  refine Eq.trans ?_ hzero
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with y hy
  rw [integral_prod _ hy]
  apply odd_integral ha
  intro z _
  simp only [hm, he, reference_odd, ← neg_add, inner_neg_right, integral_neg]

end MicromagneticDynamicsLaw.Fourier
