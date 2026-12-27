-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierTests

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

open scoped ContDiff
open Metric InnerProductSpace

/-- Product tests mollify a weak solution of the planar Laplace equation. -/
abbrev Plane := ℝ × ℝ

structure Smooth where
  val : ℝ → ℝ
  reg : ContDiff ℝ ∞ val
  supp : HasCompactSupport val

namespace Smooth

def d (u : Smooth) : Smooth :=
  ⟨deriv u.val, (contDiff_infty_iff_deriv.mp u.reg).2, u.supp.deriv⟩

def moved (u : Smooth) (s : ℝ) : Probe where
  val x := u.val (x+s)
  reg := u.reg.comp (contDiff_id.add contDiff_const)
  supp := u.supp.comp_homeomorph (Homeomorph.addRight s)

theorem second (u : Smooth) (s x : ℝ) :
    deriv (deriv (u.moved s).val) x = u.d.d.val (x+s) := by
  have h (v : Smooth) (t : ℝ) : deriv (v.moved s).val t = v.d.val (t+s) :=
    (show AxisTest from ⟨v.val, v.reg, v.supp⟩).deriv_move t s
  rw [show deriv (u.moved s).val = (u.d.moved s).val from funext (h u), h]

theorem bd (u : Smooth) : ∃ R : ℝ, 0 < R ∧ ∀ x, R < |x| → u.val x = 0 := by
  obtain ⟨R,hR,h⟩ := u.supp.isCompact.isBounded.subset_closedBall_lt 0 0
  refine ⟨R,hR,fun x hx => image_eq_zero_of_notMem_tsupport ?_⟩
  exact fun he => (not_le.mpr hx) (by simpa [mem_closedBall] using h he)

def kern (u v : Smooth) (w : ℂ) (p : Plane) :=
  u.val (p.1 + w.re) * v.val (p.2 + w.im)

def diff (u v : Smooth) (w : ℂ) (p : Plane) : ℂ →L[ℝ] ℝ :=
  kern u.d v w p • Complex.reCLM + kern u v.d w p • Complex.imCLM

theorem kern_cont (u v : Smooth) : Continuous (Function.uncurry (kern u v)) := by
  have hu := u.reg.continuous
  have hv := v.reg.continuous
  unfold Function.uncurry kern
  fun_prop

theorem diff_cont (u v : Smooth) : Continuous (Function.uncurry (diff u v)) :=
  ((u.d.kern_cont v).smul continuous_const).add ((u.kern_cont v.d).smul continuous_const)

theorem kern_deriv (u v : Smooth) (w : ℂ) (p : Plane) :
    HasFDerivAt (fun z => kern u v z p) (diff u v w p) w := by
  have hx := (u.reg.differentiable (by simp) (p.1 + w.re)).hasDerivAt.comp_hasFDerivAt w
    ((Complex.reCLM.hasFDerivAt (x := w)).const_add p.1)
  have hy := (v.reg.differentiable (by simp) (p.2 + w.im)).hasDerivAt.comp_hasFDerivAt w
    ((Complex.imCLM.hasFDerivAt (x := w)).const_add p.2)
  refine (hx.mul hy).congr_fderiv ?_
  ext t
  simp [diff, kern, d]
  ring

/-- A common compact support in the integration variable, for the translated
kernel as the parameter ranges over a fixed neighborhood. -/
theorem uniform_support (u v : Smooth) (w : ℂ) :
    ∃ K : Set Plane, IsCompact K ∧
      ∀ z ∈ closedBall w 1, ∀ p ∉ K, kern u v z p = 0 := by
  obtain ⟨R,hR,hr⟩ := u.bd
  obtain ⟨S,hS,hs⟩ := v.bd
  let B := R + S + ‖w‖ + 1
  refine ⟨Icc (-B) B ×ˢ Icc (-B) B, isCompact_Icc.prod isCompact_Icc, ?_⟩
  intro z hz p hp
  have hn : ‖z‖ ≤ ‖w‖ + 1 := by
    have ht := norm_sub_norm_le z w
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith
  by_cases h : R < |p.1 + z.re|
  · rw [kern, hr _ h, zero_mul]
  have h' : S < |p.2 + z.im| := by
    by_contra! he
    apply hp
    have hx := abs_le.mp ((Complex.abs_re_le_norm z).trans hn)
    have hy := abs_le.mp ((Complex.abs_im_le_norm z).trans hn)
    have hh := abs_le.mp (le_of_not_gt h)
    have hk := abs_le.mp he
    unfold B
    exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  rw [kern, hs _ h', mul_zero]

theorem kern_supp (u v : Smooth) (w : ℂ) : HasCompactSupport (kern u v w) := by
  obtain ⟨K,hK,h⟩ := u.uniform_support v w
  exact HasCompactSupport.of_support_subset_isCompact hK
    fun p hp => by_contra fun he => hp (h w (mem_closedBall_self zero_le_one) p he)

theorem kern_cont' (u v : Smooth) (w : ℂ) : Continuous (kern u v w) :=
  (u.kern_cont v).comp (continuous_const.prodMk continuous_id)

def smooth (f : Plane → ℝ) (u v : Smooth) (w : ℂ) := ∫ p, kern u v w p * f p

theorem int {f : Plane → ℝ} (hf : LocallyIntegrable f) (u v : Smooth) (w : ℂ) :
    Integrable (fun p => kern u v w p * f p) :=
  hf.integrable_smul_left_of_hasCompactSupport (u.kern_cont' v w) (u.kern_supp v w)

theorem deriv_smooth {f : Plane → ℝ} (hf : LocallyIntegrable f) (u v : Smooth) (w : ℂ) :
    HasFDerivAt (smooth f u v)
      (smooth f u.d v w • Complex.reCLM + smooth f u v.d w • Complex.imCLM) w := by
  obtain ⟨K,hK,hk⟩ := u.d.uniform_support v w
  obtain ⟨J,hJ,hj⟩ := u.uniform_support v.d w
  have hU := hK.union hJ
  obtain ⟨C,hC⟩ := ((isCompact_closedBall w 1).prod hU).exists_bound_of_continuousOn
    (u.diff_cont v).continuousOn
  let F (z : ℂ) (p : Plane) := kern u v z p * f p
  let D (z : ℂ) (p : Plane) := f p • diff u v z p
  let B := (K ∪ J).indicator (fun p => ‖f p‖ * C)
  have hB : Integrable B :=
    (integrable_indicator_iff hU.measurableSet).mpr ((hf.integrableOn_isCompact hU).norm.mul_const C)
  have hD : Continuous (diff u v w) :=
    (u.diff_cont v).comp (continuous_const.prodMk continuous_id)
  have h : HasFDerivAt (smooth f u v) (∫ p, D w p) w := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := D)
      (closedBall_mem_nhds w zero_lt_one) (Eventually.of_forall fun z =>
      (int hf u v z).aestronglyMeasurable) (int hf u v w)
      (hf.aestronglyMeasurable.smul hD.aestronglyMeasurable) ?_ hB ?_
    · filter_upwards with p
      intro z hz
      by_cases hp : p ∈ K ∪ J
      · rw [show D z p = f p • diff u v z p from rfl, norm_smul,
          show B p = _ from indicator_of_mem hp _]
        exact mul_le_mul_of_nonneg_left (hC (z,p) ⟨hz,hp⟩) (norm_nonneg _)
      have he : diff u v z p = 0 := by
        simp [diff, hk z hz p (fun h => hp (.inl h)), hj z hz p (fun h => hp (.inr h))]
      simp [D, he, B, hp]
    · filter_upwards with p
      intro z _
      exact (kern_deriv u v z p).mul_const _
  refine h.congr_fderiv ?_
  have he : D w = fun p => (kern u.d v w p * f p) • Complex.reCLM +
      (kern u v.d w p * f p) • Complex.imCLM := by
    ext1 p
    simp only [D, diff, smul_add, smul_smul, mul_comm (f p)]
  rw [he, integral_add ((int hf u.d v w).smul_const _) ((int hf u v.d w).smul_const _),
    integral_smul_const, integral_smul_const]
  rfl

theorem smooth_contDiff {f : Plane → ℝ} (hf : LocallyIntegrable f) (u v : Smooth) :
    ContDiff ℝ 2 (smooth f u v) := by
  have hd (s t : Smooth) : Differentiable ℝ (smooth f s t) :=
    fun w => (deriv_smooth hf s t w).differentiableAt
  have he (s t : Smooth) : fderiv ℝ (smooth f s t) = fun w =>
      smooth f s.d t w • Complex.reCLM + smooth f s t.d w • Complex.imCLM :=
    funext fun w => (deriv_smooth hf s t w).fderiv
  have h₁ (s t : Smooth) : ContDiff ℝ 1 (smooth f s t) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨hd _ _, ?_⟩
    rw [he]
    exact ((hd _ _).continuous.smul continuous_const).add ((hd _ _).continuous.smul continuous_const)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_fderiv]
  refine ⟨hd _ _, by simp, ?_⟩
  rw [he]
  exact ((h₁ _ _).smul contDiff_const).add ((h₁ _ _).smul contDiff_const)

def WeakLaplace (f : Plane → ℝ) : Prop :=
  ∀ φ ψ : Probe, (∫ p : Plane,
    (deriv (deriv φ.val) p.1 * ψ.val p.2 + φ.val p.1 * deriv (deriv ψ.val) p.2) * f p) = 0

theorem smooth_harmonic {f : Plane → ℝ} (hf : LocallyIntegrable f) (hh : WeakLaplace f)
    (u v : Smooth) : HarmonicOnNhd (smooth f u v) univ := by
  intro z _
  refine ⟨(smooth_contDiff hf u v).contDiffAt, ?_⟩
  filter_upwards with w
  have he : fderiv ℝ (smooth f u v) = fun t =>
      smooth f u.d v t • Complex.reCLM + smooth f u v.d t • Complex.imCLM :=
    funext fun t => (deriv_smooth hf u v t).fderiv
  have h₂ := ((deriv_smooth hf u.d v w).smul_const Complex.reCLM).add
    ((deriv_smooth hf u v.d w).smul_const Complex.imCLM)
  have h₃ : smooth f u.d.d v w + smooth f u v.d.d w = 0 := by
    unfold smooth
    rw [← integral_add (int hf u.d.d v w) (int hf u v.d.d w)]
    have ht := hh (u.moved w.re) (v.moved w.im)
    simp only [second] at ht
    simp only [← add_mul]
    exact ht
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, he]
  have hder := h₂.fderiv
  simp only [Pi.add_def] at hder
  rw [hder]
  simpa using h₃

theorem smooth_bounded {f g : Plane → ℝ} {C : ℝ}
    (hg : MemLp g 2) (hb : ∀ᵐ p, |f p| ≤ C + |g p|) (u v : Smooth) :
    Bornology.IsBounded (range (smooth f u v)) := by
  let K (p : Plane) := u.val p.1 * v.val p.2
  let b (p : Plane) := C * |K p| + (K p) ^ 2
  have hk : Continuous K :=
    (u.reg.continuous.comp continuous_fst).mul (v.reg.continuous.comp continuous_snd)
  have hs : HasCompactSupport K := by
    simpa [show kern u v 0 = K by ext; simp [K,kern]] using u.kern_supp v 0
  have hi := hk.integrable_of_hasCompactSupport hs (μ := volume)
  have h₂ : MemLp K 2 := hk.memLp_of_hasCompactSupport hs
  have hB : Integrable b := (hi.abs.const_mul C).add h₂.integrable_sq
  refine isBounded_iff_forall_norm_le.mpr ⟨(∫ p, b p) + ∫ p, g p ^ 2, ?_⟩
  rintro _ ⟨w,rfl⟩
  let t : Plane := (w.re,w.im)
  have hm : Integrable (fun p => b (p + t)) :=
    ((measurePreserving_add_right volume t).integrable_comp hB.aestronglyMeasurable).mpr hB
  rw [← integral_add_right_eq_self b t, ← integral_add hm hg.integrable_sq]
  apply norm_integral_le_of_norm_le (hm.add hg.integrable_sq)
  filter_upwards [hb] with p hp
  change ‖K (p + t) * f p‖ ≤ C * |K (p + t)| + K (p + t) ^ 2 + g p ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  have he := mul_le_mul_of_nonneg_left hp (abs_nonneg (K (p+t)))
  nlinarith [sq_abs (K (p+t)), sq_abs (g p), sq_nonneg (|K (p+t)| - |g p|),
    sq_nonneg (K (p+t)), sq_nonneg (g p)]

theorem smooth_constant {f g : Plane → ℝ} {C : ℝ}
    (hf : LocallyIntegrable f) (hh : WeakLaplace f)
    (hg : MemLp g 2) (hb : ∀ᵐ p, |f p| ≤ C + |g p|) (u v : Smooth) :
    ∀ z w : ℂ, smooth f u v z = smooth f u v w :=
  bounded_harmonic_on_complex_plane_is_constant _ (smooth_harmonic hf hh u v)
    (smooth_bounded hg hb u v)

end Smooth

end Periodic

end MicromagneticDynamicsLaw.Fourier
