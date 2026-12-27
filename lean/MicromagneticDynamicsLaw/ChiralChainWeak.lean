-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ChiralChainCore

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ChiralChain

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace ContDiff

/-- A translation depending on the other variable still pulls Lebesgue
null sets back to product-null sets. -/
theorem line_quasiMeasurePreserving (i : Fin 3) (ν : Measure ℝ) [SFinite ν] :
    QuasiMeasurePreserving (Function.uncurry (line i)) (volume.prod ν) volume := by
  have hm : Measurable (Function.uncurry (line i)) := by
    unfold Function.uncurry line
    fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk (fun s hs hs0 => ?_)⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  have hz (t : ℝ) : volume ((fun x => (x, t)) ⁻¹' (Function.uncurry (line i) ⁻¹' s)) = 0 := by
    exact ((measurePreserving_add_right volume (t • EuclideanSpace.single i (1 : ℝ))).measure_preimage
      hs.nullMeasurableSet).trans hs0
  simp_rw [hz, lintegral_zero]

theorem integrable_line {D : Vec → ℝ} (hD : Integrable D) (i : Fin 3)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry fun x t => D (line i x t)) (volume.prod ν) := by
  have hm := hD.aestronglyMeasurable.comp_quasiMeasurePreserving
    (line_quasiMeasurePreserving i ν)
  refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall (fun t => ?_), ?_⟩
  · exact (measurePreserving_add_right volume
      (t • EuclideanSpace.single i (1 : ℝ))).integrable_comp_of_integrable hD
  · change Integrable (fun t : ℝ => ∫ x : Vec, ‖D (x + t • EuclideanSpace.single i 1)‖) ν
    simp_rw [integral_add_right_eq_self (fun x => ‖D x‖)]
    exact integrable_const _

/-- Integrate the fundamental theorem on translated segments. Translation
invariance cancels the two endpoint terms, leaving the integral of D. -/
theorem integral_zero_of_increment (i : Fin 3) {F D : Vec → ℝ}
    (hF : Integrable F) (hD : Integrable D) {r : ℝ} (hr : 0 < r)
    (h : ∀ᵐ x ∂volume, (∫ t in Ioc 0 r, D (line i x t)) = F (line i x r) - F x) :
    (∫ x, D x) = 0 := by
  have he : (∫ x, ∫ t in Ioc 0 r, D (line i x t)) = 0 := by
    have hi : Integrable (fun x => F (line i x r)) :=
      (measurePreserving_add_right volume
        (r • EuclideanSpace.single i (1 : ℝ))).integrable_comp_of_integrable hF
    rw [integral_congr_ae h, integral_sub hi hF]
    simp only [line, integral_add_right_eq_self, sub_self]
  rw [integral_integral_swap (integrable_line hD i (volume.restrict (Ioc 0 r)))] at he
  simp only [line, integral_add_right_eq_self, setIntegral_const, Real.volume_real_Ioc_of_le hr.le,
    sub_zero, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hr.ne'

variable {Ω : Set Vec} {u : Vec → ℝ} {G : Vec → Vec}

def testPartial (ψ : Vec → ℝ) (i : Fin 3) (x : Vec) : ℝ :=
  fderiv ℝ ψ x (EuclideanSpace.single i 1)

theorem deriv_line (i : Fin 3) (x : Vec) (t : ℝ) :
    HasDerivAt (line i x) (EuclideanSpace.single i 1) t := by
  have h := ((hasDerivAt_id' t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  rw [one_smul] at h
  exact h

theorem line_dist_le (i : Fin 3) (x : Vec) {r s t : ℝ}
    (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 r) :
    dist (line i x s) (line i x t) ≤ r := by
  rw [line, line, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp
  rw [he, mul_one, abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- The formal partial of the product of a test function with u. -/
def productPartial (ψ u : Vec → ℝ) (G : Vec → Vec) (i : Fin 3) (x : Vec) : ℝ :=
  testPartial ψ i x * u x + ψ x * G x i

theorem productPartial_zero {ψ : Vec → ℝ} {x : Vec} (hx : x ∉ tsupport ψ) (i : Fin 3) :
    productPartial ψ u G i x = 0 := by
  simp [productPartial, testPartial, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]

/-- Every sufficiently short segment either lies inside the open set or
misses the support of the test. Thus even near the boundary the product
increment is exactly the line integral of its partial. -/
theorem ACL.product_increment (h : ACL Ω u G) (i : Fin 3) {ψ : Vec → ℝ}
    (hd : ContDiff ℝ 1 ψ) {r : ℝ} (hr : 0 < r)
    (hs : Metric.cthickening r (tsupport ψ) ⊆ Ω) :
    ∀ᵐ x ∂volume, (∫ t in Ioc 0 r, productPartial ψ u G i (line i x t)) =
      (ψ * u) (line i x r) - (ψ * u) x := by
  filter_upwards [h i] with x hx
  have h0 : line i x 0 = x := by simp [line]
  by_cases hit : ∃ t ∈ Icc 0 r, line i x t ∈ tsupport ψ
  · obtain ⟨s, hsr, hψ⟩ := hit
    have hsub : MapsTo (line i x) (Icc 0 r) Ω := fun t ht =>
      hs (Metric.mem_cthickening_of_dist_le _ _ _ _ hψ (line_dist_le i x ht hsr))
    obtain ⟨ha, hb⟩ := hx 0 r hr.le hsub
    have hline : ContDiff ℝ 1 (line i x) := by unfold line; fun_prop
    have hc : AbsolutelyContinuousOnInterval (ψ ∘ line i x) 0 r :=
      (hd.comp hline).contDiffOn.absolutelyContinuousOnInterval
    have he : (fun t => productPartial ψ u G i (line i x t)) =ᵐ[volume.restrict (Ioc 0 r)]
        deriv ((ψ ∘ line i x) * (u ∘ line i x)) := by
      filter_upwards [hb] with t ht
      have hp := ((hd.differentiable one_ne_zero (line i x t)).hasFDerivAt.comp_hasDerivAt t
        (deriv_line i x t))
      exact (hp.mul ht).deriv.symm
    rw [integral_congr_ae he, ← intervalIntegral.integral_of_le hr.le,
      (hc.mul ha).integral_deriv_eq_sub]
    simp only [Pi.mul_apply, Function.comp_apply, h0]
  · push Not at hit
    have he : (∫ t in Ioc 0 r, productPartial ψ u G i (line i x t)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        productPartial_zero (hit t (Ioc_subset_Icc_self ht)) i
    have hx0 := hit 0 (left_mem_Icc.mpr hr.le)
    rw [h0] at hx0
    simp [he, image_eq_zero_of_notMem_tsupport hx0,
      image_eq_zero_of_notMem_tsupport (hit r (right_mem_Icc.mpr hr.le))]

/-- Square integrability on every compact subset of the domain. -/
def LocalL2 {E : Type*} [NormedAddCommGroup E] (Ω : Set Vec) (f : Vec → E) : Prop :=
  ∀ K : Set Vec, K ⊆ Ω → IsCompact K → MemLp f 2 (volume.restrict K)

/-- Distributional gradient, evaluated on compactly supported smooth tests. -/
def WeakGradient (Ω : Set Vec) (u : Vec → ℝ) (G : Vec → Vec) : Prop :=
  ∀ (i : Fin 3) (ψ : Vec → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    (∫ x in Ω, ψ x * G x i) = -(∫ x in Ω, testPartial ψ i x * u x)

structure H1Loc (Ω : Set Vec) (u : Vec → ℝ) (G : Vec → Vec) : Prop where
  value : LocalL2 Ω u
  grad : LocalL2 Ω G
  weak : WeakGradient Ω u G

theorem LocalL2.integrable_mul_test (hu : LocalL2 Ω u) {ψ : Vec → ℝ}
    (hd : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    Integrable (ψ * u) := by
  have hsub : Function.support (ψ * u) ⊆ tsupport ψ := by
    intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  exact (hd.memLp_of_hasCompactSupport (p := 2) hc).integrable_mul (hu _ hs hc)

/-- ACL and square-integrable partials imply the distributional formulation,
without an additional integration-by-parts or chain-rule hypothesis. -/
theorem ACL.h1Loc (h : ACL Ω u G) (ho : IsOpen Ω) (hu : LocalL2 Ω u) (hG : LocalL2 Ω G) :
    H1Loc Ω u G := by
  refine ⟨hu, hG, ?_⟩
  intro i ψ hd' hc hs
  have hd : ContDiff ℝ 1 ψ := hd'.of_le (by simp)
  have hg : LocalL2 Ω (fun x => G x i) := fun K hK hk =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hG K hK hk)
  have hsub : tsupport (testPartial ψ i) ⊆ tsupport ψ :=
    tsupport_fderiv_apply_subset ℝ _
  have hcc : Continuous (testPartial ψ i) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (testPartial ψ i) :=
    hc.mono' ((subset_tsupport _).trans hsub)
  have h1 := hu.integrable_mul_test hcc hcs (hsub.trans hs)
  have h2 := hg.integrable_mul_test hd.continuous hc hs
  have h3 : Integrable (productPartial ψ u G i) := h1.add h2
  obtain ⟨r, hr, hr'⟩ := (show IsCompact (tsupport ψ) from hc).exists_cthickening_subset_open ho hs
  have hz := integral_zero_of_increment i (hu.integrable_mul_test hd.continuous hc hs) h3 hr
    (h.product_increment i hd hr hr')
  have hz' : (∫ x in Ω, testPartial ψ i x * u x + ψ x * G x i) = 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hz
    exact fun x hx => productPartial_zero (fun hψ => hx (hs hψ)) i
  change Integrable (fun x => testPartial ψ i x * u x) at h1
  change Integrable (fun x => ψ x * G x i) at h2
  rw [integral_add h1.integrableOn h2.integrableOn] at hz'
  exact eq_neg_of_add_eq_zero_right hz'

theorem localL2_of_bounded {E : Type*} [NormedAddCommGroup E] {f : Vec → E}
    (h : MemLp f ⊤ (volume.restrict Ω)) : LocalL2 Ω f := by
  intro K hK hcompact
  have : IsFiniteMeasure ((volume : Measure Vec).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  exact (h.mono_measure (Measure.restrict_mono hK le_rfl)).mono_exponent le_top

theorem localL2_of_memLp {E : Type*} [NormedAddCommGroup E] {f : Vec → E}
    (h : MemLp f 2 (volume.restrict Ω)) : LocalL2 Ω f :=
  fun _ hK _ => h.mono_measure (Measure.restrict_mono hK le_rfl)

theorem ACL.transform_h1Loc (h : ACL Ω u G) (ho : IsOpen Ω)
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) :
    H1Loc Ω (Chiral.transform ∘ u) (transformedGrad u G) :=
  h.transform.h1Loc ho (localL2_of_bounded (transform_bounded hu))
    (localL2_of_memLp (transformedGrad_memLp hu hG))

/-- The ACL representative and the representative used for level sets
need only coincide almost everywhere for volume. -/
theorem H1Loc.congr {v : Vec → ℝ} {H : Vec → Vec} (h : H1Loc Ω u G)
    (hu : u =ᵐ[volume.restrict Ω] v) (hG : G =ᵐ[volume.restrict Ω] H) :
    H1Loc Ω v H := by
  refine ⟨fun K hs hc => (h.value K hs hc).ae_eq
      (hu.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))),
    fun K hs hc => (h.grad K hs hc).ae_eq
      (hG.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))), ?_⟩
  intro i ψ hd hc hs
  have he₁ : (fun x => ψ x * G x i) =ᵐ[volume.restrict Ω] fun x => ψ x * H x i := by
    filter_upwards [hG] with x hx
    rw [hx]
  have he₂ : (fun x => testPartial ψ i x * u x) =ᵐ[volume.restrict Ω]
      fun x => testPartial ψ i x * v x := by
    filter_upwards [hu] with x hx
    rw [hx]
  rw [← integral_congr_ae he₁, ← integral_congr_ae he₂, h.weak i ψ hd hc hs]

/-- The ACL description of the original, untransformed derivative.
The functions v and H used on lines may differ from u and G on null sets. -/
def HasACL (Ω : Set Vec) (u : Vec → ℝ) (G : Vec → Vec) : Prop :=
  ∃ v H, v =ᵐ[volume.restrict Ω] u ∧ H =ᵐ[volume.restrict Ω] G ∧ ACL Ω v H

theorem HasACL.transform_h1Loc (h : HasACL Ω u G) (ho : IsOpen Ω)
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) :
    H1Loc Ω (Chiral.transform ∘ u) (transformedGrad u G) := by
  obtain ⟨v, H, hv, hH, ha⟩ := h
  apply (ha.transform_h1Loc ho (hu.congr hv.symm) (hG.ae_eq hH.symm)).congr
    (hv.fun_comp Chiral.transform)
  filter_upwards [hv, hH] with x hx hx'
  simp only [transformedGrad, hx, hx']

/-- An ACL witness for the untransformed gradient also supplies the
ordinary weak-gradient premise. -/
theorem HasACL.weak (h : HasACL Ω u G) (ho : IsOpen Ω)
    (hu : MemLp u ⊤ (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω)) :
    WeakGradient Ω u G := by
  obtain ⟨v, H, hv, hH, ha⟩ := h
  have hi := ha.h1Loc ho (localL2_of_bounded (hu.ae_eq hv.symm))
    (localL2_of_memLp (hG.ae_eq hH.symm))
  exact (hi.congr hv hH).weak

end MicromagneticDynamicsLaw.ChiralChain
