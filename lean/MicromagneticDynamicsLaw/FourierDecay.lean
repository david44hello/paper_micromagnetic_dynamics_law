-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierPoisson

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-- One-dimensional normal excess. These are conditions on the profile,
with no assumption on the field produced by it. -/
structure Contrast (q : ℝ → ℝ) : Prop where
  reg : ContDiff ℝ 1 q
  l1 : Integrable q
  l2 : MemLp q 2
  d1 : Integrable (deriv q)
  d2 : MemLp (deriv q) 2

theorem Contrast.transform_eq {q : ℝ → ℝ} (hq : Contrast q) (ξ : ℝ) :
    ‖transform (deriv q) ξ‖ = |2 * π * ξ| * ‖transform q ξ‖ := by
  have hd : deriv (fun x => (q x : ℂ)) = fun x => (↑(deriv q x) : ℂ) :=
    funext fun x => ((hq.reg.differentiable one_ne_zero x).hasDerivAt.ofReal_comp).deriv
  have hi : Integrable (deriv (fun x => (q x : ℂ))) := by rw [hd]; exact hq.d1.ofReal
  have hf := hq.reg
  unfold transform
  rw [← hd, Real.fourier_deriv hq.l1.ofReal (by fun_prop) hi]
  simp [abs_mul, Real.norm_eq_abs]

theorem surface_bound {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 < kernel a k a ∧ kernel a k a ≤ a ∧ k * kernel a k a ≤ 1 := by
  have ha' := (abs_of_pos ha).le
  have hp : 0 < kernel a k a := by
    rw [kernel, ite_eq_right hk.ne', abs_of_pos hk]
    exact div_pos (mul_pos (exp_pos _) (sinh_pos_iff.mpr (mul_pos hk ha))) hk
  have h := abs_kernel_le_drop hk.ne' ha'
  rw [abs_of_pos hp, abs_of_pos hk, le_div_iff₀ (by positivity)] at h
  exact ⟨hp, (le_abs_self _).trans ((abs_kernel_le ha').trans ha'),
    by linarith [exp_pos (-(2 * k * |a|)), mul_pos hk hp]⟩

/-- Cancellation of the exterior singularity for a derivative.
The integral includes both half-spaces and the entire interior. -/
theorem mode_energy_bound {a : ℝ} (ha : 0 < a)
    {k : ℝ} (hk : k ≠ 0) (A B : ℂ) (he : ‖A‖ = |k| * ‖B‖) :
    let E (z : ℝ) := ‖sheets a k z • A‖ ^ 2
    Integrable E ∧ (∫ z, E z) ≤ 2 * a ^ 3 * ‖A‖ ^ 2 + a * ‖B‖ ^ 2 := by
  intro E
  have hp := abs_pos.mpr hk
  obtain ⟨hK, hKa, hKk⟩ := surface_bound ha hp
  have hs : (∫ z in Ioi a, E z) = kernel a |k| a ^ 2 * ‖A‖ ^ 2 / (2 * |k|) := by
    simpa only [E, exteriorEnergy, sheets, abs_abs] using
      exteriorEnergy_eq ha.le hp (fun _ => A)
  by_cases hn : A = 0
  · simp [E, hn, mul_nonneg ha.le (sq_nonneg ‖B‖)]
  have hpos : 0 < ∫ z in Ioi a, E z := by rw [hs]; positivity
  have ht : IntegrableOn E (Ioi a) := by
    by_contra h
    exact hpos.ne (integral_undef h).symm
  have hm : Continuous E := by
    unfold E sheets green
    simp only [ite_eq_right (abs_ne_zero.mpr hk)]
    fun_prop
  have hi : IntegrableOn E (Ioc 0 a) := hm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ : (∫ z in Ioc 0 a, E z) ≤ a ^ 3 * ‖A‖ ^ 2 := by
    calc
      _ ≤ ∫ _z in Ioc (0 : ℝ) a, (a * ‖A‖) ^ 2 := by
        apply integral_mono_ae hi (integrable_const _)
        filter_upwards with z
        change ‖sheets a k z • A‖ ^ 2 ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact sheets_bound ha.le _ _
      _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le ha.le, smul_eq_mul]; ring
  have h₂ : (∫ z in Ioi a, E z) ≤ a * ‖B‖ ^ 2 / 2 := by
    rw [hs, he]
    have hb : kernel a |k| a ^ 2 * |k| ≤ a := by
      rw [sq, mul_assoc, mul_comm (kernel _ _ _) |k|]
      exact (mul_le_of_le_one_right hK.le hKk).trans hKa
    calc
      _ = (kernel a |k| a ^ 2 * |k|) * ‖B‖ ^ 2 / 2 := by field_simp
      _ ≤ _ := by gcongr
  have h₃ : 0 ≤ ∫ z in Ioc 0 a, E z := integral_nonneg (fun _ => sq_nonneg _)
  have hv : ∀ z, E (-z) = E z := by simp [E, sheets_odd]
  have heq := integral_of_even E hv
  rw [← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi hi ht] at heq
  constructor
  · by_contra h
    rw [integral_undef h] at heq
    linarith
  · linarith

theorem spectral_L2 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (hq : Contrast q) :
    MemLp (Function.uncurry (sheetSpectrum a (deriv q))) 2 volume := by
  have hm := sheetSpectrum_measurable a hq.d1
  change Measurable (Function.uncurry (sheetSpectrum a (deriv q))) at hm
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, Measure.volume_eq_prod,
    integrable_prod_iff' (hm.norm.pow_const 2).aestronglyMeasurable]
  have hf := (transform_mem hq.d1 hq.d2).norm.integrable_sq
  have hg := (transform_mem hq.l1 hq.l2).norm.integrable_sq
  constructor
  · filter_upwards [volume.ae_ne (0 : ℝ)] with ξ hξ
    exact (mode_energy_bound ha (by positivity : 2 * π * ξ ≠ 0) _ _ (hq.transform_eq ξ)).1
  · refine ((hf.const_mul (2 * a ^ 3)).add (hg.const_mul a)).mono' ?_ ?_
    · exact (hm.norm.pow_const 2).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [volume.ae_ne (0 : ℝ)] with ξ hξ
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact (mode_energy_bound ha (by positivity : 2 * π * ξ ≠ 0) _ _ (hq.transform_eq ξ)).2

theorem sheet_meas {f : ℝ → ℝ} (hi : Integrable f) (a : ℝ) :
    Measurable (Function.uncurry (sheetField a f)) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => sheetSpectrum a f q.1.1 q.2) :=
    (sheetSpectrum_measurable a hi).comp (measurable_fst.fst.prodMk measurable_snd)
  unfold Function.uncurry sheetField
  simp_rw [Real.fourierInv_eq']
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((show Measurable (fun q : (ℝ × ℝ) × ℝ =>
    Complex.exp (↑(2 * π * ⟪q.2, q.1.2⟫) * Complex.I)) by fun_prop).smul hm).stronglyMeasurable

theorem field_L2 {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (hq : Contrast q) :
    MemLp (Function.uncurry (sheetField a (deriv q))) 2 volume := by
  have hm := sheet_meas hq.d1 a
  have hs := (spectral_L2 ha hq).norm.integrable_sq
  rw [Measure.volume_eq_prod] at hs
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, Measure.volume_eq_prod,
    integrable_prod_iff (hm.norm.pow_const 2).aestronglyMeasurable]
  constructor
  · exact Eventually.of_forall (fun z => (sheetField_mem ha z hq.d1 hq.d2).norm.integrable_sq)
  · apply hs.integral_prod_left.congr
    filter_upwards with z
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    obtain ⟨hi, h₂⟩ := sheetSpectrum_mem ha z hq.d1 hq.d2
    let v := h₂.toLp _
    calc
      _ = ‖v‖ ^ 2 := field_energy h₂
      _ = ∫ x, ‖(𝓕⁻ v : Line) x‖ ^ 2 := by
        rw [line_energy, ← Lp.norm_fourier_eq (𝓕⁻ v), FourierTransform.fourier_fourierInv_eq]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [fourierInv_L2_ae hi h₂] with x hx
        exact congrArg (fun y : ℂ => ‖y‖ ^ 2) hx

end Periodic

end MicromagneticDynamicsLaw.Fourier
