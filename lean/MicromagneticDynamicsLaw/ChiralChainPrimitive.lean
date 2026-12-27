-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ChiralChainWeak

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ChiralChain

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace ContDiff

/-- A single whole-space distributional partial. -/
def WeakPartial (i : Fin 3) (F D : Vec → ℝ) : Prop :=
  ∀ ψ : Vec → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, ψ x * D x) = -(∫ x, testPartial ψ i x * F x)

variable {i : Fin 3} {F D ψ : Vec → ℝ}

theorem testPartial_continuous (hd : ContDiff ℝ 1 ψ) (i : Fin 3) :
    Continuous (testPartial ψ i) :=
  (hd.continuous_fderiv (by simp)).clm_apply continuous_const

theorem testPartial_compact (hc : HasCompactSupport ψ) (i : Fin 3) :
    HasCompactSupport (testPartial ψ i) :=
  hc.mono' ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ _))

theorem translate_pair (ψ D : Vec → ℝ) (i : Fin 3) (t : ℝ) :
    (∫ x, ψ x * D (line i x t)) = ∫ x, ψ (line i x (-t)) * D x := by
  rw [← integral_add_right_eq_self (fun x => ψ (line i x (-t)) * D x)
    (t • EuclideanSpace.single i 1)]
  simp only [line, neg_smul, add_neg_cancel_right]

theorem WeakPartial.translate (hw : WeakPartial i F D) (hd : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (t : ℝ) :
    (∫ x, ψ x * D (line i x t)) = -(∫ x, testPartial ψ i (line i x (-t)) * F x) := by
  rw [translate_pair]
  have hd' : ContDiff ℝ ∞ (fun x => ψ (line i x (-t))) :=
    hd.comp (contDiff_id.add contDiff_const)
  have hc' : HasCompactSupport (fun x => ψ (line i x (-t))) :=
    hc.comp_homeomorph (Homeomorph.addRight _)
  rw [hw _ hd' hc']
  simp only [testPartial, line, fderiv_comp_add_right]

theorem test_neg_line (hd : ContDiff ℝ 1 ψ) (i : Fin 3) (x : Vec) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Ioc 0 r, testPartial ψ i (line i x (-t))) = ψ x - ψ (line i x (-r)) := by
  let f (t : ℝ) := ψ (line i x (-t))
  have hf (t : ℝ) : HasDerivAt f (-testPartial ψ i (line i x (-t))) t := by
    have h := ((hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (-t)
      (deriv_line i x (-t))).comp t (hasDerivAt_id' t).neg
    rw [mul_neg_one] at h
    exact h
  have hcd : ContDiff ℝ 1 f := by
    apply hd.comp
    unfold line
    fun_prop
  have h := (hcd.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := r)).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hr] at h
  simp_rw [fun t => (hf t).deriv, integral_neg] at h
  have h0 : f 0 = ψ x := by simp [f, line]
  rw [h0] at h
  change _ = ψ x - f r
  linarith

/-- Testing the line integral of D against ψ and shifting ψ through the
distributional identity identifies it with the translated increment of F. -/
theorem WeakPartial.test_increment (hw : WeakPartial i F D) (hF : Integrable F)
    (hD : Integrable D) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, ψ x * ∫ t in Ioc 0 r, D (line i x t)) =
      ∫ x, ψ x * (F (line i x r) - F x) := by
  have hd₁ : ContDiff ℝ 1 ψ := hd.of_le (by simp)
  let ν := volume.restrict (Ioc 0 r)
  have hψ := hd.continuous.memLp_of_hasCompactSupport (μ := volume) (p := ⊤) hc
  have h1 : Integrable (Function.uncurry (fun x t => ψ x * D (line i x t)))
      (volume.prod ν) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hd.continuous
    refine (integrable_line hD i ν).mul_of_top_right
      (memLp_top_of_bound (f := fun p : Vec × ℝ => ψ p.1)
        (hd.continuous.comp continuous_fst).aestronglyMeasurable C ?_)
    exact Eventually.of_forall fun p => hC p.1
  have h2 : Integrable (Function.uncurry
      (fun x t => testPartial ψ i (line i x (-t)) * F x)) (volume.prod ν) := by
    have hp := testPartial_continuous hd₁ i
    obtain ⟨C, hC⟩ := (testPartial_compact hc i).exists_bound_of_continuous hp
    have he : Continuous (fun p : Vec × ℝ => testPartial ψ i (line i p.1 (-p.2))) :=
      hp.comp (by unfold line; fun_prop)
    exact (hF.comp_fst ν).mul_of_top_right (memLp_top_of_bound he.aestronglyMeasurable C
      (Eventually.of_forall fun p => hC _))
  have h3 : Integrable (fun x => ψ x * F (line i x r)) :=
    ((measurePreserving_add_right volume
      (r • EuclideanSpace.single i (1 : ℝ))).integrable_comp_of_integrable hF).mul_of_top_right hψ
  have h4 : Integrable (fun x => ψ x * F x) := hF.mul_of_top_right hψ
  have hs : Integrable (fun x => ψ (line i x (-r)) * F x) :=
    hF.mul_of_top_right (hψ.comp_measurePreserving (measurePreserving_add_right volume
      ((-r) • EuclideanSpace.single i (1 : ℝ))))
  simp_rw [← integral_const_mul, mul_sub]
  rw [integral_integral_swap h1, integral_sub h3 h4, translate_pair ψ F]
  simp_rw [hw.translate hd hc, integral_neg, ← integral_integral_swap h2,
    integral_mul_const]
  unfold ν
  simp_rw [fun x => test_neg_line hd₁ i x hr, sub_mul]
  rw [integral_sub h4 hs, neg_sub]

theorem WeakPartial.increment (hw : WeakPartial i F D) (hF : Integrable F)
    (hD : Integrable D) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ x ∂volume, (∫ t in Ioc 0 r, D (line i x t)) = F (line i x r) - F x := by
  have hi : Integrable (fun x => ∫ t in Ioc 0 r, D (line i x t)) :=
    (integrable_line hD i (volume.restrict (Ioc 0 r))).integral_prod_left
  have hj : Integrable (fun x => F (line i x r) - F x) :=
    ((measurePreserving_add_right volume
      (r • EuclideanSpace.single i (1 : ℝ))).integrable_comp_of_integrable hF).sub hF
  exact ae_eq_of_integral_contDiff_smul_eq hi.locallyIntegrable hj.locallyIntegrable
    (fun _ hd hc => hw.test_increment hF hD hd hc hr)

theorem measurable_line_integral (i : Fin 3) (hm : Measurable D) :
    Measurable (fun p : Vec × ℝ => ∫ t in Ioc 0 p.2, D (line i p.1 t)) := by
  let f (p : Vec × ℝ) (t : ℝ) := (Ioc 0 p.2).indicator (fun s => D (line i p.1 s)) t
  have ha : Measurable (Function.uncurry f) := by
    let S := {z : (Vec × ℝ) × ℝ | 0 < z.2 ∧ z.2 ≤ z.1.2}
    have hs : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    exact (hm.comp (show Measurable (fun z : (Vec × ℝ) × ℝ => line i z.1.1 z.2) by
      unfold line; fun_prop)).indicator hs
  have hb : Measurable (fun p => ∫ t, f p t) :=
    ha.stronglyMeasurable.integral_prod_right.measurable
  simpa only [f, integral_indicator measurableSet_Ioc] using hb

/-- An actual absolutely continuous representative of F on almost every
unit coordinate segment, agreeing at the endpoints and almost everywhere. -/
theorem WeakPartial.segment (hw : WeakPartial i F D) (hF : Integrable F)
    (hD : Integrable D) (hm : Measurable F) (hn : Measurable D) :
    ∀ᵐ x ∂volume, ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 ∧
      f 0 = F x ∧ f 1 = F (line i x 1) ∧
      f =ᵐ[volume.restrict (Ioc 0 1)] (F ∘ line i x) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 1), HasDerivAt f (D (line i x t)) t := by
  have he : ∀ᵐ x ∂volume, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),
      (∫ s in Ioc 0 t, D (line i x s)) = F (line i x t) - F x := by
    refine (Measure.ae_ae_comm ?_).mpr ?_
    · exact measurableSet_eq_fun (measurable_line_integral i hn)
        ((hm.comp (show Measurable (fun p : Vec × ℝ => line i p.1 p.2) by
          unfold line; fun_prop)).sub (hm.comp measurable_fst))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hw.increment hF hD ht.1.le
  filter_upwards [he, hw.increment hF hD zero_le_one,
    (integrable_line hD i (volume.restrict (Ioc 0 1))).prod_right_ae] with x hx hy hi
  have hI : IntervalIntegrable (fun t => D (line i x t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  refine ⟨fun t => F x + ∫ s in (0:ℝ)..t, D (line i x s), ?_, ?_, ?_, ?_, ?_⟩
  · have hc : AbsolutelyContinuousOnInterval (fun _ => F x) 0 1 :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    exact hc.add (hI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  · simp
  · dsimp only
    rw [intervalIntegral.integral_of_le zero_le_one, hy, add_sub_cancel]
  · filter_upwards [hx, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    rw [intervalIntegral.integral_of_le hmem.1.le, ht, add_sub_cancel, Function.comp_apply]
  · filter_upwards [ae_restrict_of_ae hI.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    exact (ht (Icc_subset_uIcc (Ioc_subset_Icc_self hmem)) _ left_mem_uIcc).const_add _

/-- Apply the one-dimensional chain and product rules on the reconstructed
segments. Only agreement near the test support is needed for localization. -/
theorem WeakPartial.chain_increment (hw : WeakPartial i F D) (hF : Integrable F)
    (hD : Integrable D) (hm : Measurable F) (hn : Measurable D) (hd : ContDiff ℝ 1 ψ)
    {u : Vec → ℝ} {G : Vec → Vec}
    (hmatch : ∀ x ∈ tsupport ψ, F x = u x ∧ D x = G x i) :
    ∀ᵐ x ∂volume,
      (∫ t in Ioc 0 1, productPartial ψ (Chiral.transform ∘ u) (transformedGrad u G) i
        (line i x t)) =
      (ψ * (Chiral.transform ∘ u)) (line i x 1) - (ψ * (Chiral.transform ∘ u)) x := by
  have hval (y : Vec) : ψ y * Chiral.transform (F y) = ψ y * Chiral.transform (u y) := by
    by_cases h : y ∈ tsupport ψ
    · rw [(hmatch y h).1]
    simp [image_eq_zero_of_notMem_tsupport h]
  filter_upwards [hw.segment hF hD hm hn] with x hx
  obtain ⟨f, hac, h0, h1, heq, hder⟩ := hx
  have hline : ContDiff ℝ 1 (line i x) := by unfold line; fun_prop
  have hc : AbsolutelyContinuousOnInterval (ψ ∘ line i x) 0 1 :=
    (hd.comp hline).contDiffOn.absolutelyContinuousOnInterval
  have hf := transform_lipschitz.comp_absolutelyContinuousOnInterval hac
  have he : (fun t => productPartial ψ (Chiral.transform ∘ u) (transformedGrad u G) i
      (line i x t)) =ᵐ[volume.restrict (Ioc 0 1)]
      deriv ((ψ ∘ line i x) * (Chiral.transform ∘ f)) := by
    filter_upwards [heq, hder] with t ht ht'
    have hp := ((hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (deriv_line i x t))
    rw [(hp.mul ((Chiral.transform_derivative _).comp t ht')).deriv]
    by_cases hs : line i x t ∈ tsupport ψ
    · obtain ⟨h₁, h₂⟩ := hmatch _ hs
      simp only [productPartial, testPartial, transformedGrad, Function.comp_apply, ht, h₁, h₂,
        PiLp.smul_apply, smul_eq_mul]
    simp [productPartial_zero hs, image_eq_zero_of_notMem_tsupport hs,
      fderiv_of_notMem_tsupport ℝ hs]
  rw [integral_congr_ae he, ← intervalIntegral.integral_of_le zero_le_one,
    (hc.mul hf).integral_deriv_eq_sub]
  have hz : line i x 0 = x := by simp [line]
  simp only [Pi.mul_apply, Function.comp_apply, h0, h1, hz, hval]

end MicromagneticDynamicsLaw.ChiralChain
