-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierScreened
public import MicromagneticDynamicsLaw.FourierMaxwell

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

open scoped ContDiff
open TestFamily (axis cover partialD)
open Smooth

/-- Real components of the circular Fourier characters. -/
def mode (n : ℤ) (c : ℂ) (y : AddCircle L) : ℝ :=
  (c * AddCircle.fourier n y).re

def frequency (L : ℝ) (n : ℤ) := 2 * π * n / L

omit [Fact (0 < L)] in
theorem mode_cont (n : ℤ) (c : ℂ) : Continuous (mode (L := L) n c) :=
  (continuous_const.mul (AddCircle.fourier n).continuous).re

omit [Fact (0 < L)] in
theorem mode_smooth (n : ℤ) (c : ℂ) :
    ContDiff ℝ ∞ (fun t : ℝ => mode n c (t : AddCircle L)) := by
  simp only [mode, AddCircle.fourier_coe_apply]
  have hi : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  fun_prop

def slopeMode (L : ℝ) (n : ℤ) (c : ℂ) := c * ↑(frequency L n) * Complex.I

omit [Fact (0 < L)] in
theorem mode_deriv (n : ℤ) (c : ℂ) (y : AddCircle L) :
    HasDerivAt (fun s : ℝ => mode n c (y + (s : AddCircle L))) (mode n (slopeMode L n c) y) 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
  have hd := (AddCircle.hasDerivAt_fourier L n (x + 0)).scomp (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).const_add x)
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hd.const_mul c)
  refine he.congr_deriv ?_
  unfold mode slopeMode frequency
  simp only [Complex.reCLM_apply, add_zero, one_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  congr 1
  ring

omit [Fact (0 < L)] in
theorem mode_second (n : ℤ) (c : ℂ) (y : AddCircle L) :
    mode n (slopeMode L n (slopeMode L n c)) y = -(frequency L n ^ 2) * mode n c y := by
  have hs : slopeMode L n (slopeMode L n c) = (↑(-(frequency L n ^ 2)) : ℂ) * c := by
    unfold slopeMode
    rw [Complex.ofReal_neg, Complex.ofReal_pow]
    linear_combination c * (↑(frequency L n) : ℂ) ^ 2 * Complex.I_sq
  rw [mode, mode, hs, mul_assoc, Complex.re_ofReal_mul]

def wave (u v : AxisTest) (n : ℤ) (c : ℂ) : Test L where
  val p := u.val p.1 * v.val p.2.2 * mode n c p.2.1
  smooth := by
    have hu := u.reg
    have hv := v.reg
    have hb := mode_smooth (L := L) n c
    exact ((hu.comp contDiff_fst).mul (hv.comp (contDiff_snd.comp contDiff_snd))).mul
      (hb.comp (contDiff_fst.comp contDiff_snd))
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (u.supp.isCompact.prod ((isCompact_univ (X := AddCircle L)).prod v.supp.isCompact))
    intro p hp
    have h := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (Function.mem_support.mp hp)).1
    exact ⟨subset_tsupport _ h.1,trivial,subset_tsupport _ h.2⟩
  inside _ _ := trivial

theorem wave_x (u v : AxisTest) (n : ℤ) (c : ℂ) :
    ((wave u v n c : Test L).diff 0).val = (wave (Probe.first u) v n c).val := by
  ext p
  change partialD _ _ p = _
  simp only [partialD, TestFamily.chart_x, wave, shift_apply]
  have h := (u.reg.differentiable (by simp) (p.1+0)).hasDerivAt
  simpa only [Function.comp_def, add_zero, mul_one, Probe.first] using!
    (((h.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add p.1)).mul_const
      (v.val p.2.2)).mul_const (mode n c p.2.1)).deriv

theorem wave_z (u v : AxisTest) (n : ℤ) (c : ℂ) :
    ((wave u v n c : Test L).diff 2).val = (wave u (Probe.first v) n c).val := by
  ext p
  have he (t : ℝ) : p + cover L (t • axis 2) = (p.1,p.2.1,p.2.2+t) := by
    ext <;> simp [axis, cover]
  change partialD _ _ p = _
  simp only [partialD, he, wave]
  have h := (v.reg.differentiable (by simp) (p.2.2+0)).hasDerivAt
  simpa only [Function.comp_def, add_zero, mul_one, Probe.first] using!
    (((h.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add p.2.2)).const_mul
      (u.val p.1)).mul_const (mode n c p.2.1)).deriv

theorem wave_y (u v : AxisTest) (n : ℤ) (c : ℂ) :
    ((wave u v n c : Test L).diff 1).val = (wave u v n (slopeMode L n c)).val := by
  ext p
  change partialD _ _ p = _
  simp only [partialD, TestFamily.chart_y, wave]
  exact ((mode_deriv n c p.2.1).const_mul (u.val p.1 * v.val p.2.2)).deriv

theorem wave_laplace (u v : AxisTest) (n : ℤ) (c : ℂ) (p : Point L) :
    let g : Test L := wave u v n c
    (∑ i, ((g.diff i).diff i).val p) =
      (deriv (deriv u.val) p.1 * v.val p.2.2 + u.val p.1 * deriv (deriv v.val) p.2.2 -
        frequency L n ^ 2 * (u.val p.1 * v.val p.2.2)) * mode n c p.2.1 := by
  intro g
  have second (i : Fin 3) (w : Test L) (h : (g.diff i).val = w.val) :
      ((g.diff i).diff i).val = (w.diff i).val := congrArg (partialD (axis i)) h
  rw [Fin.sum_univ_three, second 0 _ (wave_x u v n c), second 1 _ (wave_y u v n c),
    second 2 _ (wave_z u v n c), wave_x, wave_y, wave_z]
  simp only [wave, mode_second, Probe.first]
  ring

def coefficient (f : Point L → ℝ) (n : ℤ) (c : ℂ) (p : Plane) :=
  ∫ y : AddCircle L, f (p.1,y,p.2) * mode n c y

theorem coefficient_meas {f : Point L → ℝ} (hf : Measurable f) (n : ℤ) (c : ℂ) :
    Measurable (coefficient f n c) := by
  unfold coefficient
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  exact (hf.comp (show Measurable (fun q : Plane × AddCircle L =>
    (q.1.1, q.2, q.1.2)) by fun_prop)).mul ((mode_cont n c).measurable.comp measurable_snd)

theorem coefficient_bound {f : Point L → ℝ} {B : ℝ} (hb : ∀ p, |f p| ≤ B)
    (n : ℤ) (c : ℂ) (p : Plane) :
    |coefficient f n c p| ≤ ∫ y : AddCircle L, B * |mode n c y| := by
  rw [← Real.norm_eq_abs]
  have hi := (mode_cont (L := L) n c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) (μ := volume)
  apply norm_integral_le_of_norm_le (hi.abs.const_mul B)
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

theorem coefficient_local {f : Point L → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ p, |f p| ≤ B)
    (n : ℤ) (c : ℂ) : LocallyIntegrable (coefficient f n c) := by
  refine (continuous_const (y := ∫ y : AddCircle L, B * |mode n c y|)).locallyIntegrable.mono
    (coefficient_meas hf n c).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (coefficient_bound hb n c p).trans (le_abs_self _)

def HarmonicTest (f : Point L → ℝ) :=
  ∀ g : Test L, ∑ i : Fin 3, (∫ p, f p * ((g.diff i).diff i).val p ∂μ L) = 0

theorem wave_integral {f : Point L → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ p, |f p| ≤ B)
    (hh : HarmonicTest f) (g : Test L) :
    Integrable (fun p => f p * ∑ i, ((g.diff i).diff i).val p) (μ L) ∧
    (∫ p, f p * ∑ i, ((g.diff i).diff i).val p ∂μ L) = 0 := by
  have hi (i : Fin 3) : Integrable (fun p => f p * ((g.diff i).diff i).val p) (μ L) :=
    (((g.diff i).diff i).smooth.continuous.integrable_of_hasCompactSupport
      ((g.diff i).diff i).compact).bdd_mul (c := B) hf.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p)
  simp only [Finset.mul_sum]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i),
    (integral_finsetSum _ (fun i _ => hi i)).trans (hh g)⟩

/-- Separation of the weak periodic Laplace equation into its real
Fourier coefficients, on the nonperiodic plane. -/
theorem coefficient_equation {f : Point L → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ p, |f p| ≤ B) (hh : HarmonicTest f)
    (n : ℤ) (c : ℂ) :
    Screened (frequency L n ^ 2) (coefficient f n c) := by
  intro u v
  let k := frequency L n ^ 2
  let F := coefficient f n c
  let R (p : Plane) := deriv (deriv u.val) p.1 * v.val p.2 +
      u.val p.1 * deriv (deriv v.val) p.2
  let S (p : Plane) := u.val p.1 * v.val p.2
  let T (p : AddCircle L × Plane) :=
    (R p.2 - k * S p.2) * (f (p.2.1,p.1,p.2.2) * mode n c p.1)
  let g : Test L := wave u v n c
  have he : T ∘ reorder L = (fun p => f p * ∑ i, ((g.diff i).diff i).val p) := by
    funext p
    change (R (p.1,p.2.2) - k * S (p.1,p.2.2)) * (f p * mode n c p.2.1) = _
    rw [wave_laplace u v n c p]
    unfold R k S
    ring
  obtain ⟨hi,h₀⟩ := wave_integral hf hb hh g
  rw [← he] at hi h₀
  have hT := ((reorder_mp L).integrable_comp_emb (reorder L).measurableEmbedding).mp hi
  have ht : (∫ p, T p ∂volume.prod volume) = 0 :=
    ((reorder_mp L).integral_comp' T).symm.trans h₀
  rw [integral_prod_symm _ hT] at ht
  simp only [T, integral_const_mul] at ht
  have hF := coefficient_local hf hb n c
  have hP (a b : AxisTest) : Integrable (fun p : Plane => a.val p.1 * b.val p.2 * F p) := by
    let a' : Smooth := ⟨a.val,a.reg,a.supp⟩
    let b' : Smooth := ⟨b.val,b.reg,b.supp⟩
    simpa only [kern, Complex.zero_re, Complex.zero_im, add_zero] using int hF a' b' 0
  have hR : Integrable (fun p => R p * F p) := by
    simp only [R, add_mul]
    exact (hP (Probe.first u.first) v).add (hP u (Probe.first v.first))
  have hS := hP u v
  change (∫ p, R p * F p) = k * ∫ p, S p * F p
  change (∫ p, (R p - k * S p) * F p) = 0 at ht
  simp only [sub_mul, mul_assoc k] at ht
  rw [← sub_eq_zero, ← integral_const_mul]
  exact (integral_sub hR (hS.const_mul k)).symm.trans ht

/-- Vanishing of the nonconstant modes, by the maximum principle. -/
theorem coefficient_zero {f : Point L → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ B) (hh : HarmonicTest f) {n : ℤ} (hn : n ≠ 0) (c : ℂ) :
    ∀ᵐ p ∂volume, coefficient f n c p = 0 := by
  have hL : 0 < L := Fact.out
  have hp : frequency L n ≠ 0 := by unfold frequency; positivity
  exact screened_zero (sq_pos_of_ne_zero hp) (coefficient_local hf hb n c)
    (Eventually.of_forall (coefficient_bound hb n c)) (coefficient_equation hf hb hh n c)

theorem coefficient_constant {f : Point L → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ B) (hh : HarmonicTest f) :
    ∃ c : ℝ, ∀ᵐ p ∂(volume : Measure Plane), (∫ y : AddCircle L, f (p.1,y,p.2)) = c := by
  have he : WeakLaplace (coefficient f 0 1) := by
    intro u v
    simpa only [frequency, Int.cast_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul] using coefficient_equation hf hb hh 0 1 u v
  obtain ⟨c,hc⟩ := plane_constant (coefficient_local hf hb 0 1) he
    (g := 0) MemLp.zero (C := ∫ y : AddCircle L, B * |mode 0 1 y|) (by
      simpa using (Eventually.of_forall (coefficient_bound hb 0 1) :
        ∀ᵐ p ∂volume, |coefficient f 0 1 p| ≤ _))
  exact ⟨c, by simpa [coefficient, mode] using hc⟩

private theorem only_zero {q : AddCircle L → ℝ} (hq : MemLp q 2)
    (h : ∀ n : ℤ, n ≠ 0 →
      (∫ y, q y * mode n 1 y) = 0 ∧ (∫ y, q y * mode n (-Complex.I) y) = 0) :
    ∀ᵐ y ∂volume, q y = L⁻¹ * ∫ t, q t := by
  let Q (y : AddCircle L) : ℂ := ↑(q y)
  have hv : MemLp Q 2 := hq.ofReal
  have hQ := hv.haarAddCircle
  let v := hQ.toLp Q
  have hall (n : ℤ) (hn : n ≠ 0) : AddCircle.fourierCoeff v n = 0 := by
    have he := AddCircle.fourierCoeff_congr_ae hQ.coeFn_toLp
    change AddCircle.fourierCoeff v = _ at he
    rw [he, AddCircle.fourierCoeff, AddCircle.integral_haarAddCircle]
    let a (y : AddCircle L) := AddCircle.fourier (-n) y * Q y
    have hi : Integrable a :=
      ((AddCircle.fourier (-n)).continuous.memLp_of_hasCompactSupport
        (p := 2) (HasCompactSupport.of_compactSpace _)).integrable_mul hv
    have hz : (∫ y, a y) = 0 := by
      obtain ⟨h₁,h₂⟩ := h (-n) (neg_ne_zero.mpr hn)
      apply Complex.ext
      · change Complex.reCLM _ = (0 : ℂ).re
        rw [← Complex.reCLM.integral_comp_comm hi]
        simpa [mode,a,Q,mul_comm] using h₁
      · change Complex.imCLM _ = (0 : ℂ).im
        rw [← Complex.imCLM.integral_comp_comm hi]
        simpa [mode,a,Q,mul_comm] using h₂
    change L⁻¹ • (∫ y, a y) = 0
    rw [hz,smul_zero]
  let b (i : ℤ) := AddCircle.fourierCoeff v i • AddCircle.fourierLp (T := L) 2 i
  have he : v = b 0 := (AddCircle.hasSum_fourier_series_L2 v).unique
    (hasSum_single 0 fun n hn => by simp only [hall n hn, zero_smul])
  have h₀ : AddCircle.fourierCoeff v 0 = (↑(L⁻¹ * ∫ t, q t) : ℂ) := by
    have he' := AddCircle.fourierCoeff_congr_ae hQ.coeFn_toLp
    change AddCircle.fourierCoeff v = _ at he'
    rw [he', AddCircle.fourierCoeff, AddCircle.integral_haarAddCircle]
    simp [Q, Complex.real_smul, integral_complex_ofReal]
  have hx := hQ.coeFn_toLp
  change ⇑v =ᵐ[AddCircle.haarAddCircle] Q at hx
  rw [he] at hx
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  apply Measure.ae_smul_measure
  unfold b at hx
  rw [h₀] at hx
  filter_upwards [hx, Lp.coeFn_smul (↑(L⁻¹ * ∫ t, q t) : ℂ)
    (AddCircle.fourierLp (T := L) 2 0), AddCircle.coeFn_fourierLp (T := L) 2 0] with y hy h₁ h₂
  rw [h₁, Pi.smul_apply, h₂] at hy
  rw [← AddCircle.volume_eq_smul_haarAddCircle]
  simpa [Q] using (congrArg Complex.re hy.symm)

theorem bounded_periodic_constant {f : Point L → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ p, |f p| ≤ B) (hh : HarmonicTest f) :
    ∃ c : ℝ, ∀ᵐ p ∂μ L, f p = c := by
  obtain ⟨c,hc⟩ := coefficient_constant hf hb hh
  have h (n : ℤ) : ∀ᵐ p ∂volume, n ≠ 0 →
      coefficient f n 1 p = 0 ∧ coefficient f n (-Complex.I) p = 0 := by
    by_cases hn : n = 0
    · simp [hn]
    exact ((coefficient_zero hf hb hh hn 1).and
      (coefficient_zero hf hb hh hn (-Complex.I))).mono fun _ hx _ => hx
  have hu : ∀ᵐ p ∂(volume : Measure Plane), ∀ᵐ y : AddCircle L, f (p.1,y,p.2) = L⁻¹ * c := by
    filter_upwards [ae_all_iff.mpr h, hc] with p hp he
    have hm : MemLp (fun y => f (p.1,y,p.2)) 2 volume :=
      MemLp.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable B
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _)
    rw [← he]
    exact only_zero hm hp
  let Q (p : AddCircle L × Plane) := f (p.2.1,p.1,p.2.2) = L⁻¹ * c
  have hs : MeasurableSet {p | Q p} :=
    measurableSet_eq_fun (hf.comp (by fun_prop)) measurable_const
  have he : ∀ᵐ p ∂volume.prod volume, Q p :=
    (Measure.ae_prod_iff_ae_ae hs).mpr ((Measure.ae_ae_comm
      (p := fun y (p : Plane) => f (p.1,y,p.2) = L⁻¹ * c) hs).mpr hu)
  exact ⟨L⁻¹ * c, (reorder_mp L).quasiMeasurePreserving.ae he⟩

/-- Bounded distributional Liouville on the entire periodic cylinder.
No uniqueness or smoothness of the weak solution is assumed. -/
theorem cylinder_liouville (L : ℝ) [Fact (0 < L)] : CylinderLiouville L := by
  rintro f hf ⟨C,hb⟩ hh
  let F := fun p => max (-|C|) (min |C| (hf.mk f p))
  have hm : Measurable F := measurable_const.max
    (measurable_const.min hf.stronglyMeasurable_mk.measurable)
  have hB (p) : |F p| ≤ |C| :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
  have he : f =ᵐ[μ L] F := by
    filter_upwards [hb, hf.ae_eq_mk] with p hp he
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hp.trans (le_abs_self _))
    unfold F
    rw [← he, min_eq_right h₂, max_eq_right h₁]
  have hH : HarmonicTest F := by
    intro g
    refine Eq.trans ?_ (hh g)
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [he] with p hp
    rw [hp]
  obtain ⟨c,hc⟩ := bounded_periodic_constant hm hB hH
  exact ⟨c, he.trans (show F =ᵐ[μ L] fun _ => c from hc)⟩

end Periodic

end MicromagneticDynamicsLaw.Fourier
