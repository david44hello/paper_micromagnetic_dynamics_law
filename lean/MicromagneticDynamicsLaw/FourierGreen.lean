-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FourierKernel

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

/-! The distributional equation in the transverse variable after taking the
x Fourier transform. Each k, including k = 0, is tested against compactly
supported C² functions of z. -/

def green (b c z : ℝ) : ℝ :=
  if b = 0 then |z - c| / 2 else -exp (-b * |z - c|) / (2 * b)

def sheets (a k z : ℝ) : ℝ := green |k| (-a) z - green |k| a z

def helmholtz (b : ℝ) (φ : ℝ → ℝ) (z : ℝ) := deriv (deriv φ) z - b ^ 2 * φ z

private def branch (b c s z : ℝ) : ℝ :=
  if b = 0 then s * (z - c) / 2 else -exp (-b * (s * (z - c))) / (2 * b)

private def slopeB (b c s z : ℝ) := s * exp (-b * (s * (z - c))) / 2

private theorem branch_deriv (b c s z : ℝ) :
    HasDerivAt (branch b c s) (slopeB b c s z) z := by
  by_cases hb : b = 0
  · subst b
    unfold branch slopeB
    simp only [ite_true, neg_zero, zero_mul, exp_zero, mul_one]
    simpa using ((((hasDerivAt_id' z).sub_const c).const_mul s).div_const 2)
  unfold branch slopeB
  simp only [ite_eq_right hb]
  convert (((((hasDerivAt_id' z).sub_const c).const_mul s).const_mul (-b)).exp.neg.div_const
    (2 * b)) using 1
  field_simp

private theorem slopeB_deriv (b c s z : ℝ) (hs : s ^ 2 = 1) :
    HasDerivAt (slopeB b c s) (b ^ 2 * branch b c s z) z := by
  unfold slopeB
  convert (((((hasDerivAt_id' z).sub_const c).const_mul s).const_mul (-b)).exp.const_mul
    s).div_const 2 using 1
  by_cases hb : b = 0
  · simp [hb]
  rw [branch, ite_eq_right hb]
  field_simp
  ring_nf
  rw [hs]

private def flux (b c s : ℝ) (φ : ℝ → ℝ) (z : ℝ) :=
  branch b c s z * deriv φ z - slopeB b c s z * φ z

private theorem flux_deriv (b c s z : ℝ) (hs : s ^ 2 = 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    deriv (flux b c s φ) z = branch b c s z * helmholtz b φ z := by
  have h₁ := (hφ.differentiable (by norm_num) z).hasDerivAt
  have h₂ := ((hφ.deriv' (n := 1)).differentiable one_ne_zero z).hasDerivAt
  have h := ((branch_deriv b c s z).mul h₂).sub ((slopeB_deriv b c s z hs).mul h₁)
  unfold flux helmholtz
  exact h.deriv.trans (by ring)

private theorem flux_regular (b c s : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ 1 (flux b c s φ) ∧ HasCompactSupport (flux b c s φ) := by
  constructor
  · have hd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
    have hf : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    unfold flux slopeB branch
    by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte] <;> fun_prop
  · exact (HasCompactSupport.mul_left (f := branch b c s) hc.deriv).sub
      (HasCompactSupport.mul_left (f := slopeB b c s) hc)

theorem green_integrable (b c : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => green b c z * helmholtz b φ z) := by
  have hd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hf := hφ.continuous
  have he := hd.continuous_deriv le_rfl
  have hg : Continuous (green b c) := by
    unfold green
    split <;> fun_prop
  exact (hg.mul (he.sub (continuous_const.mul hf))).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (hc.deriv.deriv.sub (HasCompactSupport.mul_left
      (f := fun _ => b ^ 2) hc)))

theorem green_weak (b c : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ z, green b c z * helmholtz b φ z) = φ c := by
  have hi := green_integrable b c hφ hc
  have hl := flux_regular b c (-1) hφ hc
  have hr := flux_regular b c 1 hφ hc
  have hL : (∫ z in Iic c, green b c z * helmholtz b φ z) = flux b c (-1) φ c := by
    rw [← hl.2.integral_Iic_deriv_eq hl.1]
    apply setIntegral_congr_fun measurableSet_Iic
    intro z hz
    simp only [flux_deriv b c (-1) z (by norm_num) hφ, green, branch, neg_one_mul,
      abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hz))]
  have hR : (∫ z in Ioi c, green b c z * helmholtz b φ z) = -flux b c 1 φ c := by
    rw [← hr.2.integral_Ioi_deriv_eq hr.1]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    simp only [flux_deriv b c 1 z (by norm_num) hφ, green, branch, one_mul,
      abs_of_pos (sub_pos.mpr (mem_Ioi.mp hz))]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hi.integrableOn hi.integrableOn, hL, hR]
  simp [flux, branch, slopeB]
  ring

/-- Unit-amplitude surface-source equation, with the signs of the two faces. -/
theorem sheets_weak (a k : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ z, sheets a k z * helmholtz k φ z) = φ (-a) - φ a := by
  have he : helmholtz k φ = helmholtz |k| φ := by ext; simp [helmholtz]
  simp only [sheets, sub_mul, he]
  rw [integral_sub (green_integrable _ _ hφ hc) (green_integrable _ _ hφ hc),
    green_weak _ _ hφ hc, green_weak _ _ hφ hc]

theorem sheets_interior {a z : ℝ} (k : ℝ) (hz : z ∈ Icc (-a) a) :
    sheets a k z = kernel a k z := by
  unfold sheets green kernel
  rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonpos (sub_nonpos.mpr hz.2)]
  by_cases hk : k = 0
  · simp [hk]
    ring
  rw [ite_eq_right (abs_ne_zero.mpr hk), ite_eq_right (abs_ne_zero.mpr hk), ite_eq_right hk,
    sinh_eq, show -|k| * (z - -a) = -(|k| * a) + -(|k| * z) by ring,
    show -|k| * -(z - a) = -(|k| * a) + |k| * z by ring, exp_add, exp_add]
  ring

theorem sheets_odd (a k z : ℝ) : sheets a k (-z) = -sheets a k z := by
  unfold sheets green
  rw [show -z - -a = -(z - a) by ring, show -z - a = -(z - -a) by ring,
    abs_neg, abs_neg, neg_sub]

theorem sheets_exterior {a z : ℝ} (k : ℝ) (ha : 0 ≤ a) (hz : a ≤ z) :
    sheets a k z = exp (-|k| * (z - a)) * kernel a k a := by
  rw [← sheets_interior k ⟨by linarith, le_rfl⟩]
  unfold sheets green
  rw [abs_of_nonneg (show 0 ≤ z - -a by linarith), abs_of_nonneg (sub_nonneg.mpr hz),
    abs_of_nonneg (show 0 ≤ a - -a by linarith), sub_self, abs_zero, mul_zero, exp_zero]
  by_cases hk : k = 0
  · simp [hk]; ring
  simp only [ite_eq_right (abs_ne_zero.mpr hk)]
  rw [show -|k| * (z - -a) = -|k| * (z - a) + -|k| * (a - -a) by ring, exp_add]
  ring

/-- Fourier-mode equation with arbitrary complex amplitude A. -/
theorem mode_weak (a k : ℝ) (A : ℂ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    (∫ z, helmholtz k φ z • (sheets a k z • A)) = (φ (-a) - φ a) • A := by
  simp_rw [smul_smul, mul_comm (helmholtz k φ _)]
  rw [integral_smul_const, sheets_weak a k hφ hc]

/-- Continuity of each interior mode at vanishing angular frequency from above. -/
theorem kernel_small (a z : ℝ) : Tendsto (fun k => kernel a k z) (𝓝[>] 0) (𝓝 z) := by
  have hd : HasDerivAt (fun k => sinh (k * z)) z 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const z).sinh)
  have hl := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have ht : Tendsto (fun k => exp (-(k * a))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((show Continuous (fun k => exp (-(k * a))) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := ht.mul hl
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  change 0 < k at hk
  simp [kernel, hk.ne', abs_of_pos hk, div_eq_mul_inv]
  ring

/-- Exact squared z-norm on the upper exterior half-space at frequency k. -/
def exteriorEnergy (a : ℝ) (A : ℝ → ℂ) (k : ℝ) : ℝ :=
  ∫ z in Ioi a, ‖sheets a k z • A k‖ ^ 2

theorem exteriorEnergy_eq {a k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (A : ℝ → ℂ) :
    exteriorEnergy a A k = (kernel a k a ^ 2 * ‖A k‖ ^ 2) / (2 * k) := by
  have h : (-2 : ℝ) * k < 0 := by linarith
  have he : exteriorEnergy a A k =
      (exp (2 * k * a) * (kernel a k a ^ 2 * ‖A k‖ ^ 2)) *
      ∫ z in Ioi a, exp (-2 * k * z) := by
    rw [exteriorEnergy, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    dsimp only
    rw [sheets_exterior _ ha (mem_Ioi.mp hz).le, abs_of_pos hk, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, sq (exp _), ← exp_add,
      show -k * (z - a) + -k * (z - a) = 2 * k * a + -2 * k * z by ring,
      exp_add]
    ring
  rw [he, integral_exp_mul_Ioi h, show -2 * k * a = -(2 * k * a) by ring, exp_neg]
  have := exp_pos (2 * k * a)
  field_simp

theorem exteriorEnergy_asymptotic {a : ℝ} (ha : 0 ≤ a) {A : ℝ → ℂ} (hA : ContinuousAt A 0) :
    Tendsto (fun k => k * exteriorEnergy a A k) (𝓝[>] 0) (𝓝 (a ^ 2 * ‖A 0‖ ^ 2 / 2)) := by
  have ht := (((kernel_small a a).pow 2).mul
    ((hA.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).pow 2)).div_const 2
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  change 0 < k at hk
  rw [exteriorEnergy_eq ha hk]
  field_simp

theorem exterior_lower {a : ℝ} (ha : 0 < a) {A : ℝ → ℂ}
    (hA : ContinuousAt A 0) (h₀ : A 0 ≠ 0) :
    ∃ b > 0, ∀ k ∈ Ioc (0 : ℝ) b, (a ^ 2 * ‖A 0‖ ^ 2 / 4) * k⁻¹ ≤ exteriorEnergy a A k := by
  have hpos : 0 < a ^ 2 * ‖A 0‖ ^ 2 := by positivity
  have ht := (exteriorEnergy_asymptotic ha.le hA).eventually
    (lt_mem_nhds (show a ^ 2 * ‖A 0‖ ^ 2 / 4 < a ^ 2 * ‖A 0‖ ^ 2 / 2 by linarith))
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ht
  refine ⟨b, hb, fun k hk => ?_⟩
  rw [← div_eq_mul_inv, div_le_iff₀ hk.1, mul_comm _ k]
  exact (show a ^ 2 * ‖A 0‖ ^ 2 / 4 < k * exteriorEnergy a A k from h hk).le

theorem exterior_continuous {a : ℝ} (ha : 0 ≤ a) {A : ℝ → ℂ} (hA : Continuous A) :
    ContinuousOn (exteriorEnergy a A) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun k : ℝ => ((exp (-(k * a)) * sinh (k * a) / k) ^ 2 *
      ‖A k‖ ^ 2) / (2 * k)) ?_ ?_
  · apply ContinuousOn.div
    · apply ContinuousOn.mul
      · apply ContinuousOn.pow
        exact ContinuousOn.div (by fun_prop) continuousOn_id (fun k hk => (mem_Ioi.mp hk).ne')
      · fun_prop
    · fun_prop
    · intro k hk
      exact (mul_pos two_pos (mem_Ioi.mp hk)).ne'
  intro k hk
  have h := mem_Ioi.mp hk
  rw [exteriorEnergy_eq ha h, kernel, ite_eq_right h.ne', abs_of_pos h]

/-- The exterior integral above the film grows at least logarithmically
as the infrared cutoff ε tends to zero. -/
theorem exterior_log {a : ℝ} (ha : 0 < a) {A : ℝ → ℂ}
    (hA : Continuous A) (h₀ : A 0 ≠ 0) :
    ∃ b > 0, (∀ ε ∈ Ioc (0 : ℝ) b,
      a ^ 2 * ‖A 0‖ ^ 2 / 4 * log (b / ε) ≤ ∫ k in ε..b, exteriorEnergy a A k) ∧
      Tendsto (fun ε => ∫ k in ε..b, exteriorEnergy a A k) (𝓝[>] 0) atTop := by
  obtain ⟨b, hb, h⟩ := exterior_lower ha hA.continuousAt h₀
  let C := a ^ 2 * ‖A 0‖ ^ 2 / 4
  have hl (ε : ℝ) (he : ε ∈ Ioc 0 b) :
      C * log (b / ε) ≤ ∫ k in ε..b, exteriorEnergy a A k := by
    rw [← integral_inv_of_pos he.1 hb, ← intervalIntegral.integral_const_mul]
    have hh : Icc ε b ⊆ Ioi (0 : ℝ) := fun _ hk => he.1.trans_le hk.1
    refine intervalIntegral.integral_mono_on he.2
      (ContinuousOn.intervalIntegrable_of_Icc he.2 ?_)
      (((exterior_continuous ha.le hA).mono hh).intervalIntegrable_of_Icc he.2)
      (fun k hk => h k ⟨hh hk, hk.2⟩)
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun k hk => (mem_Ioi.mp (hh hk)).ne')
  refine ⟨b, hb, hl, tendsto_atTop_mono' (f₁ := fun ε => C * log (b / ε)) _ ?_ ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hb] with ε he using hl ε he
  · have hc : 0 < C := by unfold C; positivity
    have ht : Tendsto (fun ε : ℝ => b / ε) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hb
    exact (tendsto_log_atTop.comp ht).const_mul_atTop hc

theorem exterior_not_integrable {a : ℝ} (ha : 0 < a) {A : ℝ → ℂ}
    (hA : ContinuousAt A 0) (h₀ : A 0 ≠ 0) :
    ¬ IntegrableOn (exteriorEnergy a A) (Ioi 0) := by
  intro hint
  obtain ⟨b, hb, hl⟩ := exterior_lower ha hA h₀
  let C := a ^ 2 * ‖A 0‖ ^ 2 / 4
  have hc : 0 < C := by unfold C; positivity
  have hi : IntegrableOn (fun k : ℝ => k ^ (-1 : ℝ)) (Ioo 0 b) := by
    refine ((hint.mono_set Ioo_subset_Ioi_self).const_mul C⁻¹).mono' ?_ ?_
    · simp only [Real.rpow_neg_one]
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk.1),
      le_inv_mul_iff₀ hc]
    exact hl k (Ioo_subset_Ioc_self hk)
  exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).mp hi)

/-- Even restricting to positive frequencies and the upper half-space
leaves an infinite squared norm. -/
theorem exterior_not_L2 {a : ℝ} (ha : 0 < a) {A : ℝ → ℂ}
    (hA : ContinuousAt A 0) (h₀ : A 0 ≠ 0) :
    ¬ MemLp (fun q : ℝ × ℝ => sheets a q.1 q.2 • A q.1) 2
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi a))) := by
  intro h
  have hint : IntegrableOn (exteriorEnergy a A) (Ioi 0) :=
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).integral_prod_left
  exact exterior_not_integrable ha hA h₀ hint

end MicromagneticDynamicsLaw.Fourier
