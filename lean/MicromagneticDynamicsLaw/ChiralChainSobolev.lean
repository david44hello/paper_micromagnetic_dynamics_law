-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ChiralChainPrimitive

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ChiralChain

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace ContDiff

variable {Ω : Set Vec} {u ψ χ : Vec → ℝ} {G : Vec → Vec}

/-- A smooth cutoff supported in the open set and constant on a neighborhood
of every point of the specified compact subset. -/
theorem cutoff (ho : IsOpen Ω) {K : Set Vec} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ χ : Vec → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_cthickening_subset_open ho hs
  obtain ⟨χ, hχ, _, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (E := K) (δ := δ)) Metric.isClosed_cthickening
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have ht : tsupport χ ⊆ Metric.cthickening δ K := by
    rw [tsupport, hχs]
    exact Metric.closure_thickening_subset_cthickening _ _
  refine ⟨χ, hχ, hk.cthickening.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hsub, ?_⟩
  intro x hx
  filter_upwards [Metric.isOpen_thickening.mem_nhds
    (Metric.self_subset_thickening (half_pos hδ) K hx)] with y hy
  exact (hχ1 y).mp (Metric.thickening_subset_cthickening _ _ hy)

/-- Both terms in the distributional test are globally integrable after
multiplication by the compactly supported test or its derivative. -/
theorem test_integrable (hu : LocalL2 Ω u) (hg : LocalL2 Ω G) (i : Fin 3)
    (hd : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    Integrable (fun x => testPartial ψ i x * u x) ∧ Integrable (fun x => ψ x * G x i) := by
  have hgi : LocalL2 Ω (fun x => G x i) := fun K hK hk =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hg K hK hk)
  exact ⟨hu.integrable_mul_test (testPartial_continuous hd i) (testPartial_compact hc i)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs), hgi.integrable_mul_test hd.continuous hc hs⟩

theorem test_iff (hu : LocalL2 Ω u) (hg : LocalL2 Ω G) (i : Fin 3)
    (hd : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, ψ x * G x i) = -(∫ x in Ω, testPartial ψ i x * u x) ↔
      (∫ x, productPartial ψ u G i x) = 0 := by
  obtain ⟨h₁, h₂⟩ := test_integrable hu hg i hd hc hs
  have hsupport : (∫ x in Ω, productPartial ψ u G i x) =
      ∫ x, productPartial ψ u G i x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      productPartial_zero (fun h => hx (hs h)) i
  rw [← hsupport]
  unfold productPartial
  rw [integral_add h₁.integrableOn h₂.integrableOn]
  exact ⟨fun he => by rw [he, add_neg_cancel], eq_neg_of_add_eq_zero_right⟩

/-- Distributional product rule for cutting off the original scalar function.
No boundary values or zero-extension assumptions are needed. -/
theorem H1Loc.localize (h : H1Loc Ω u G) (i : Fin 3)
    (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    WeakPartial i (χ * u) (productPartial χ u G i) := by
  intro φ hφ hcφ
  have hsub : tsupport (χ * φ) ⊆ Ω := tsupport_mul_subset_left.trans hs
  have hcomp : HasCompactSupport (χ * φ) :=
    hc.mono' ((subset_tsupport _).trans tsupport_mul_subset_left)
  have he := (test_iff h.value h.grad i ((hd.mul hφ).of_le (by simp)) hcomp hsub).mp
    (h.weak i _ (hd.mul hφ) hcomp hsub)
  obtain ⟨h₁, h₂⟩ := test_integrable h.value h.grad i (hd.of_le (by simp)) hc hs
  have hi : Integrable (productPartial χ u G i) := h₁.add h₂
  have h3 : Integrable (fun x => φ x * productPartial χ u G i x) :=
    hi.mul_of_top_right (hφ.continuous.memLp_of_hasCompactSupport hcφ)
  have h4 : Integrable (fun x => testPartial φ i x * (χ * u) x) :=
    (h.value.integrable_mul_test hd.continuous hc hs).mul_of_top_right
      ((testPartial_continuous (hφ.of_le (by simp)) i).memLp_of_hasCompactSupport (testPartial_compact hcφ i))
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add h3 h4]
  refine (integral_congr_ae (Eventually.of_forall (fun x => ?_))).trans he
  simp [productPartial, testPartial,
    fderiv_fun_mul (hd.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
  ring

/-- The scalar Sobolev chain rule for Borel representatives. -/
theorem H1Loc.transform_measurable (h : H1Loc Ω u G) (ho : IsOpen Ω)
    (hm : Measurable u) (hn : Measurable G) :
    H1Loc Ω (Chiral.transform ∘ u) (transformedGrad u G) := by
  have ht := localL2_of_bounded (Ω := Ω) (transform_bounded hm.aestronglyMeasurable)
  have htg : LocalL2 Ω (transformedGrad u G) := fun K hs hc =>
    transformedGrad_memLp hm.aestronglyMeasurable (h.grad K hs hc)
  refine ⟨ht, htg, ?_⟩
  intro i ψ hd' hc hs
  have hd : ContDiff ℝ 1 ψ := hd'.of_le (by simp)
  apply (test_iff ht htg i hd hc hs).mpr
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := cutoff ho hc hs
  have hw := h.localize i hχ hχc hχs
  have hF := h.value.integrable_mul_test hχ.continuous hχc hχs
  obtain ⟨h₁, h₂⟩ := test_integrable h.value h.grad i (hχ.of_le (by simp)) hχc hχs
  have hD : Integrable (productPartial χ u G i) := h₁.add h₂
  have hDm : Measurable (productPartial χ u G i) :=
    ((testPartial_continuous (hχ.of_le (by simp)) i).measurable.mul hm).add (hχ.continuous.measurable.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hn))
  obtain ⟨h₃, h₄⟩ := test_integrable ht htg i hd hc hs
  have hi : Integrable (productPartial ψ (Chiral.transform ∘ u) (transformedGrad u G) i) :=
    h₃.add h₄
  refine integral_zero_of_increment i (ht.integrable_mul_test hd.continuous hc hs) hi
    zero_lt_one (hw.chain_increment hF hD (hχ.continuous.measurable.mul hm) hDm hd ?_)
  intro x hx
  have hv : χ x = 1 := (hχ1 x hx).eq_of_nhds
  have hdχ : fderiv ℝ χ x = 0 := by
    rw [(hχ1 x hx).fderiv_eq, fderiv_const_apply]
  simp [productPartial, testPartial, hv, hdχ]

theorem LocalL2.locallyIntegrableOn {E : Type*} [NormedAddCommGroup E] {f : Vec → E}
    (h : LocalL2 Ω f) (ho : IsOpen Ω) : LocallyIntegrableOn f Ω := by
  apply (locallyIntegrableOn_iff ho.isLocallyClosed).mpr
  intro K hs hc
  have : IsFiniteMeasure ((volume : Measure Vec).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  exact (h K hs hc).integrable (by norm_num)

/-- Local Sobolev chain rule on an arbitrary open subset of physical space.
The original gradient is required only in the sense of distributions, and
both local L² assertions are proved for the composition. -/
theorem H1Loc.transform (h : H1Loc Ω u G) (ho : IsOpen Ω) :
    H1Loc Ω (Chiral.transform ∘ u) (transformedGrad u G) := by
  have hu := (h.value.locallyIntegrableOn ho).aestronglyMeasurable
  have hg := (h.grad.locallyIntegrableOn ho).aestronglyMeasurable
  have hw := (h.congr hu.ae_eq_mk hg.ae_eq_mk).transform_measurable ho
    hu.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable
  apply hw.congr (hu.ae_eq_mk.symm.fun_comp Chiral.transform)
  filter_upwards [hu.ae_eq_mk, hg.ae_eq_mk] with x hx hx'
  simp only [transformedGrad, hx, hx']

end MicromagneticDynamicsLaw.ChiralChain
