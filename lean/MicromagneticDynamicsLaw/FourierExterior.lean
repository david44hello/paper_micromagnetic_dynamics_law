-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierLimit
public import MicromagneticDynamicsLaw.FourierSlab

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open FourierTransform
open scoped ComplexConjugate

/-! A single physical representative for the two-sheet field at all heights.
The input is the longitudinal derivative, with its sign. -/

def sheetSpectrum (a : ℝ) (f : ℝ → ℝ) (z ξ : ℝ) :=
  sheets a (2 * π * ξ) z • transform f ξ

def sheetField (a : ℝ) (f : ℝ → ℝ) (z x : ℝ) : ℂ :=
  𝓕⁻ (sheetSpectrum a f z) x

theorem transform_cont {f : ℝ → ℝ} (hi : Integrable f) : Continuous (transform f) :=
  fourier_cont hi.ofReal

theorem transform_neg (f : ℝ → ℝ) (ξ : ℝ) :
    transform f (-ξ) = conj (transform f ξ) := by
  simp only [transform, Real.fourier_real_eq_integral_exp_smul, ← integral_conj,
    smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul, map_neg, neg_neg]

theorem sheetField_real (a : ℝ) (f : ℝ → ℝ) (z x : ℝ) :
    ((sheetField a f z x).re : ℂ) = sheetField a f z x := by
  have hs (ξ : ℝ) : sheetSpectrum a f z (-ξ) = conj (sheetSpectrum a f z ξ) := by
    simp [sheetSpectrum, sheets, mul_neg, transform_neg, Complex.real_smul]
  have he : conj (sheetField a f z x) = sheetField a f z x := by
    unfold sheetField
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
      ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [hs, smul_eq_mul, map_mul, ← Complex.exp_conj,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg, Complex.ofReal_neg]
  apply Complex.ext
  · simp
  have hh := congrArg Complex.im he
  simp only [Complex.conj_im] at hh
  simp only [Complex.ofReal_im]
  linarith

theorem sheetField_odd (a : ℝ) (f : ℝ → ℝ) (z x : ℝ) :
    sheetField a f (-z) x = -sheetField a f z x := by
  simp [sheetField, Real.fourierInv_eq, sheetSpectrum, sheets_odd, integral_neg]

theorem sheetField_interior {a z : ℝ} {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (hz : z ∈ Icc (-a) a) (x : ℝ) :
    sheetField a f z x = physical a (realLine hf) (z, x) := by
  apply Real.fourierInv_congr_ae
  filter_upwards [fourier_realLine hf hi] with ξ hξ
  rw [sheetSpectrum, spectrum, hξ, sheets_interior _ hz]

theorem sheetSpectrum_measurable (a : ℝ) {f : ℝ → ℝ} (hi : Integrable f) :
    Measurable (fun q : ℝ × ℝ => sheetSpectrum a f q.1 q.2) := by
  have hg (c : ℝ) : Measurable (fun q : ℝ × ℝ => green |2 * π * q.2| c q.1) := by
    unfold green
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      (by fun_prop) (by fun_prop)
  exact ((hg (-a)).sub (hg a)).smul ((transform_cont hi).measurable.comp measurable_snd)

theorem sheetSpectrum_exterior {a z : ℝ} (ha : 0 < a) (hz : a ≤ z)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    Integrable (sheetSpectrum a f z) ∧ MemLp (sheetSpectrum a f z) 2 := by
  have haa : a ∈ Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hm : Measurable (sheetSpectrum a f z) :=
    (sheetSpectrum_measurable a hi).comp (measurable_const.prodMk measurable_id)
  have hle : ∀ᵐ ξ ∂volume, ‖sheetSpectrum a f z ξ‖ ≤ ‖spectrum a (realLine hf) a ξ‖ := by
    filter_upwards [fourier_realLine hf hi] with ξ hξ
    rw [sheetSpectrum, sheets_exterior _ ha.le hz, spectrum, hξ,
      mul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (sub_nonneg.mpr hz)))
  exact ⟨(spectrum_integrable _ haa).mono hm.aestronglyMeasurable hle,
    (spectrum_mem _ haa).of_le hm.aestronglyMeasurable hle⟩

theorem sheetField_energy {a z : ℝ} (ha : 0 < a) (hz : a ≤ z)
    {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    (∫ x, ‖sheetField a f z x‖ ^ 2) = ∫ ξ, ‖sheetSpectrum a f z ξ‖ ^ 2 := by
  obtain ⟨hi', h₂⟩ := sheetSpectrum_exterior ha hz hi hf
  let v := h₂.toLp (sheetSpectrum a f z)
  calc
    _ = ∫ x, ‖(𝓕⁻ v : Line) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [fourierInv_L2_ae hi' h₂] with x hx
      exact congrArg (fun y : ℂ => ‖y‖ ^ 2) hx.symm
    _ = ‖v‖ ^ 2 := by
      rw [line_energy, ← Lp.norm_fourier_eq (𝓕⁻ v), fourier_fourierInv_eq]
    _ = _ := (field_energy h₂).symm

/-- Angular-frequency amplitude. -/
def angular (f : ℝ → ℝ) (k : ℝ) : ℂ := transform f (k / (2 * π))

theorem angular_cont {f : ℝ → ℝ} (hi : Integrable f) : Continuous (angular f) :=
  (transform_cont hi).comp (continuous_id.div_const _)

theorem angular_zero (f : ℝ → ℝ) : angular f 0 = ↑(∫ x, f x) := by
  rw [angular, zero_div, transform_zero]

/-- Nonintegrability of the physical upper exterior, per unit lateral length.
It suffices that the longitudinal derivative has nonzero integral. -/
theorem sheetField_exterior_not_L2 {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hi : Integrable f) (hf : MemLp f 2) (h₀ : (∫ x, f x) ≠ 0) :
    ¬ MemLp (Function.uncurry (sheetField a f)) 2 ((volume.restrict (Ioi a)).prod volume) := by
  intro h
  have hI := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hs : Integrable (fun q : ℝ × ℝ => ‖sheetSpectrum a f q.1 q.2‖ ^ 2)
      ((volume.restrict (Ioi a)).prod volume) := by
    apply (integrable_prod_iff ((sheetSpectrum_measurable a hi).norm.pow_const
      2).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := a))] with z hz
      have hm := (sheetSpectrum_exterior ha (mem_Ioi.mp hz).le hi hf).2
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    · apply hI.integral_prod_left.congr
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := a))] with z hz
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
      exact sheetField_energy ha (mem_Ioi.mp hz).le hi hf
  apply exterior_not_integrable ha (angular_cont hi).continuousAt
    (by rw [angular_zero]; exact_mod_cast h₀)
  have hπ : 0 < 2 * π := by positivity
  have he := integrableOn_Ioi_comp_mul_left_iff (exteriorEnergy a (angular f)) 0 hπ
  rw [mul_zero] at he
  apply he.mp
  have hq (ξ : ℝ) : (2 * π * ξ) / (2 * π) = ξ := by field_simp
  simp only [exteriorEnergy, angular, hq]
  exact hs.integral_prod_right.integrableOn

/-- For a wall going from +1 to -1 the exterior asymptotic coefficient
above one face is 2a², in angular frequency. -/
theorem wall_exterior {a : ℝ} (ha : 0 < a) {m f : ℝ → ℝ} (hd : ∀ x, HasDerivAt m (f x) x)
    (hi : Integrable f) (hf : MemLp f 2) (hl : Tendsto m atBot (𝓝 1))
    (hr : Tendsto m atTop (𝓝 (-1))) :
    Tendsto (fun k => k * exteriorEnergy a (angular f) k) (𝓝[>] 0) (𝓝 (2 * a ^ 2)) ∧
    ¬ MemLp (Function.uncurry (sheetField a f)) 2 ((volume.restrict (Ioi a)).prod volume) := by
  have hj : (∫ x, f x) = -2 := by rw [integral_of_hasDerivAt_of_tendsto hd hi hl hr]; norm_num
  refine ⟨?_, sheetField_exterior_not_L2 ha hi hf (by rw [hj]; norm_num)⟩
  have ht := exteriorEnergy_asymptotic ha.le (angular_cont hi).continuousAt
  rw [angular_zero, hj, Complex.norm_real, Real.norm_eq_abs,
    show a ^ 2 * |(-2 : ℝ)| ^ 2 / 2 = 2 * a ^ 2 by rw [sq_abs]; ring] at ht
  exact ht

end MicromagneticDynamicsLaw.Fourier
