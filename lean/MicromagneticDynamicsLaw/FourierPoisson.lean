-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierExterior

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open FourierTransform

/-! The physical weak equation for the longitudinal component. -/

theorem sheets_bound {a : ℝ} (ha : 0 ≤ a) (k z : ℝ) : |sheets a k z| ≤ a := by
  have h (w : ℝ) (hw : a ≤ w) : |sheets a k w| ≤ a := by
    rw [sheets_exterior k ha hw, abs_mul, abs_of_pos (exp_pos _)]
    have he := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg k)) (sub_nonneg.mpr hw))
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans
      ((abs_kernel_le (abs_le.mpr ⟨by linarith, le_rfl⟩)).trans (abs_of_nonneg ha).le)
  by_cases hz : |z| ≤ a
  · rw [sheets_interior k (abs_le.mp hz)]
    exact (abs_kernel_le hz).trans hz
  rcases le_total 0 z with hp | hn
  · rw [abs_of_nonneg hp] at hz
    exact h z (le_of_not_ge hz)
  rw [abs_of_nonpos hn] at hz
  simpa only [sheets_odd, abs_neg] using h (-z) (le_of_not_ge hz)

theorem transform_mem {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    MemLp (transform f) 2 :=
  (Lp.memLp _).ae_eq (fourier_realLine hf hi)

theorem sheetSpectrum_mem {a : ℝ} (ha : 0 < a) (z : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f) (hf : MemLp f 2) :
    Integrable (sheetSpectrum a f z) ∧ MemLp (sheetSpectrum a f z) 2 := by
  by_cases hz : z ∈ Icc (-a) a
  · have he : spectrum a (realLine hf) z =ᵐ[volume] sheetSpectrum a f z := by
      filter_upwards [fourier_realLine hf hi] with ξ hξ
      rw [sheetSpectrum, spectrum, hξ, sheets_interior _ hz]
    exact ⟨(spectrum_integrable _ hz).congr he, (spectrum_mem _ hz).ae_eq he⟩
  rcases lt_or_ge z a with h | h
  · have h' : a ≤ -z := by
      have hh : ¬ -a ≤ z := fun hl => hz ⟨hl, h.le⟩
      linarith
    obtain ⟨h₁, h₂⟩ := sheetSpectrum_exterior ha h' hi hf
    have he : sheetSpectrum a f (-z) = -sheetSpectrum a f z := by
      ext ξ
      simp [sheetSpectrum, sheets_odd]
    rw [he] at h₁ h₂
    exact ⟨by simpa using h₁.neg, by simpa using h₂.neg⟩
  exact sheetSpectrum_exterior ha h hi hf

theorem sheetField_mem {a : ℝ} (ha : 0 < a) (z : ℝ) {f : ℝ → ℝ}
    (hi : Integrable f) (hf : MemLp f 2) : MemLp (sheetField a f z) 2 := by
  obtain ⟨h₁, h₂⟩ := sheetSpectrum_mem ha z hi hf
  exact (Lp.memLp _).ae_eq (fourierInv_L2_ae h₁ h₂)

def pairing (g f : ℝ → ℝ) (ξ : ℝ) := ⟪transform g ξ, transform f ξ⟫

theorem pairing_integrable {g f : ℝ → ℝ} (ig : Integrable g) (hg : MemLp g 2)
    (hi : Integrable f) (hf : MemLp f 2) : Integrable (pairing g f) :=
  (field_pair (transform_mem ig hg) (transform_mem hi hf)).1

theorem pairing_mass {g f : ℝ → ℝ} (ig : Integrable g) (hg : MemLp g 2)
    (hi : Integrable f) (hf : MemLp f 2) :
    (∫ ξ, pairing g f ξ) = ∫ x, g x * f x := by
  calc
    _ = ⟪𝓕 (realLine hg), 𝓕 (realLine hf)⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourier_realLine hg ig, fourier_realLine hf hi] with ξ hg' hf'
      rw [hg', hf', pairing]
    _ = _ := by
      rw [real_plancherel, realLine_pair]
      apply integral_congr_ae
      filter_upwards [(hf.ofReal (K := ℂ)).coeFn_toLp] with x hx
      rw [realLine, hx]
      rfl

theorem field_test {a : ℝ} (ha : 0 < a) (z : ℝ) {g f : ℝ → ℝ}
    (ig : Integrable g) (hg : MemLp g 2) (hi : Integrable f) (hf : MemLp f 2) :
    (∫ x, g x * (sheetField a f z x).re) =
      ∫ ξ, sheets a (2 * π * ξ) z * pairing g f ξ := by
  obtain ⟨h₁, h₂⟩ := sheetSpectrum_mem ha z hi hf
  let v : Line := 𝓕⁻ (h₂.toLp _)
  calc
    _ = ⟪realLine hg, v⟫ := by
      rw [realLine_pair]
      apply integral_congr_ae
      filter_upwards [fourierInv_L2_ae h₁ h₂] with x hx
      exact congrArg (fun u : ℂ => g x * u.re) hx.symm
    _ = _ := by
      rw [← real_plancherel, show 𝓕 v = h₂.toLp _ from fourier_fourierInv_eq _, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fourier_realLine hg ig, h₂.coeFn_toLp] with ξ hg' hf'
      rw [hg', hf', sheetSpectrum, real_inner_smul_right, pairing]

theorem transform_derivative {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (ξ : ℝ) : transform (deriv g) ξ = (2 * π * Complex.I * ξ) * transform g ξ := by
  have hd : deriv (fun x => (g x : ℂ)) = fun x => (↑(deriv g x) : ℂ) :=
    funext fun x => ((hg.differentiable one_ne_zero x).hasDerivAt.ofReal_comp).deriv
  have hi : Integrable (deriv (fun x => (g x : ℂ))) := by
    rw [hd]
    exact ((hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).ofReal
  unfold transform
  rw [← hd, Real.fourier_deriv (hg.continuous.integrable_of_hasCompactSupport hc).ofReal
    (by fun_prop) hi]
  rfl

theorem pairing_deriv_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (f : ℝ → ℝ) (ξ : ℝ) :
    pairing (deriv (deriv g)) f ξ = -(2 * π * ξ) ^ 2 * pairing g f ξ := by
  have h : transform (deriv (deriv g)) ξ = (-(2 * π * ξ) ^ 2) • transform g ξ := by
    rw [transform_derivative hg.deriv' hc.deriv, transform_derivative (hg.of_le (by norm_num)) hc,
      ← mul_assoc, ← sq, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow, mul_pow, Complex.I_sq]
    ring
  rw [pairing, h, real_inner_smul_left, pairing]

private theorem weighted_integrable {a : ℝ} (ha : 0 < a) {ψ p : ℝ → ℝ}
    (hψ : Integrable ψ) (hp : Integrable p) :
    Integrable (fun q : ℝ × ℝ => ψ q.1 * (sheets a (2 * π * q.2) q.1 * p q.2))
      (volume.prod volume) := by
  have hg (c : ℝ) : Measurable (fun q : ℝ × ℝ => green |2 * π * q.2| c q.1) := by
    unfold green
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      (by fun_prop) (by fun_prop)
  have hm := ((hg (-a)).sub (hg a)).aestronglyMeasurable (μ := volume.prod volume)
  refine ((hψ.mul_prod hp).const_mul a).mono
    (hψ.aestronglyMeasurable.comp_fst.mul (hm.mul hp.aestronglyMeasurable.comp_snd)) ?_
  filter_upwards with q
  simp only [norm_mul, Real.norm_eq_abs, abs_of_pos ha]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (sheets_bound ha.le _ _) (by positivity)

/-- The Fourier-side z equation integrated against a longitudinal test.
The derivative term remains integrable by placing both x derivatives
on the test function before applying Fubini. -/
private theorem test_swap {a : ℝ} (ha : 0 < a) {ψ p r : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hp : Integrable p) (hr : Integrable r)
    (he : ∀ ξ, r ξ = -(2 * π * ξ) ^ 2 * p ξ) :
    (∫ z, deriv (deriv ψ) z * (∫ ξ, sheets a (2 * π * ξ) z * p ξ) +
      ψ z * (∫ ξ, sheets a (2 * π * ξ) z * r ξ)) =
        (ψ (-a) - ψ a) * ∫ ξ, p ξ := by
  have hψ₂ : ContDiff ℝ 1 (deriv ψ) := hψ.deriv'
  have hi := weighted_integrable ha ((hψ₂.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    hc.deriv.deriv) hp
  have hj := weighted_integrable ha (hψ.continuous.integrable_of_hasCompactSupport hc) hr
  have h := integral_integral_swap (f := fun z ξ => deriv (deriv ψ) z *
      (sheets a (2 * π * ξ) z * p ξ) + ψ z * (sheets a (2 * π * ξ) z * r ξ)) (hi.add hj)
  calc
    _ = ∫ z, ∫ ξ, deriv (deriv ψ) z * (sheets a (2 * π * ξ) z * p ξ) +
          ψ z * (sheets a (2 * π * ξ) z * r ξ) := by
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae, hj.prod_right_ae] with z hz hz'
      rw [integral_add hz hz', integral_const_mul, integral_const_mul]
    _ = _ := by
      rw [h, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [← sheets_weak a (2 * π * ξ) hψ hc, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      rw [he, helmholtz]
      ring

/-- After x Fourier inversion the two-sheet field solves
Δv = f(x) (δ_{-a} - δ_a) on tensor products of C² compactly supported tests.
Here v is the x component, f = ∂ₓm_z and v = ∂ₓu_z in the film model. -/
theorem sheetField_weak {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hi : Integrable f) (hf : MemLp f 2)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ 2 ψ) (hd : HasCompactSupport ψ) :
    (∫ z, ∫ x, (φ x * deriv (deriv ψ) z + deriv (deriv φ) x * ψ z) *
      (sheetField a f z x).re) = (ψ (-a) - ψ a) * ∫ x, φ x * f x := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hφ₂ := hφ₁.continuous_deriv le_rfl
  have i₀ := hφ.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have i₂ := hφ₂.integrable_of_hasCompactSupport hc.deriv.deriv (μ := volume)
  have l₀ : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hc
  have l₂ : MemLp (deriv (deriv φ)) 2 := hφ₂.memLp_of_hasCompactSupport hc.deriv.deriv
  rw [← pairing_mass i₀ l₀ hi hf, ← test_swap ha hψ hd
    (pairing_integrable i₀ l₀ hi hf) (pairing_integrable i₂ l₂ hi hf) (pairing_deriv_two hφ hc f)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← field_test ha z i₀ l₀ hi hf, ← field_test ha z i₂ l₂ hi hf]
  have hv : MemLp (fun x => (sheetField a f z x).re) 2 := (sheetField_mem ha z hi hf).re
  have u : Integrable (fun x => φ x * (sheetField a f z x).re) := l₀.integrable_mul hv
  have w : Integrable (fun x => deriv (deriv φ) x * (sheetField a f z x).re) := l₂.integrable_mul hv
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (u.const_mul _) (w.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  ring

end MicromagneticDynamicsLaw.Fourier
