-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.TestFamilySmooth

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether.TestFamily

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set
open scoped ContDiff

/-! Separation by smooth tests. Compactly supported smooth functions
in an open period descend to smooth periodic tests. Separation on the
open period uses the fundamental lemma of the calculus of variations. -/

variable {L : ℝ} [Fact (0 < L)] {Z : Set ℝ}

/-- The period with the seam deleted. -/
def strip (L : ℝ) (Z : Set ℝ) : Set Chart :=
  {x | x.2.1 ∈ Ioo (0 : ℝ) (0+L) ∧ x.2.2 ∈ Z}

omit [Fact (0 < L)] in
theorem strip_open (hZ : IsOpen Z) : IsOpen (strip L Z) :=
  (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
    (hZ.preimage (continuous_snd.comp continuous_snd))

def sectionPoint (p : Point L) : Chart :=
  (p.1, (AddCircle.equivIoc L 0 p.2.1).val, p.2.2)

theorem section_cover (p : Point L) : cover L (sectionPoint p) = p := by
  simp only [sectionPoint, cover, AddCircle.coe_equivIoc, Prod.mk.eta]

def wrap (g : Chart → ℝ) (p : Point L) : ℝ := g (sectionPoint p)

theorem wrap_cover (g : Chart → ℝ) {x : Chart} (hx : x.2.1 ∈ Ioc 0 (0+L)) :
    wrap g (cover L x) = g x := by
  simp only [wrap, sectionPoint, cover, AddCircle.equivIoc_coe_eq hx, Prod.mk.eta]

theorem support_wrap {g : Chart → ℝ} (hg : HasCompactSupport g) :
    tsupport (wrap g : Point L → ℝ) ⊆ cover L '' tsupport g := by
  apply closure_minimal _ (IsCompact.image hg (cover_cont L)).isClosed
  intro p hp
  exact ⟨sectionPoint p, subset_closure hp, section_cover p⟩

theorem smooth_wrap {g : Chart → ℝ} (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (hs : tsupport g ⊆ strip L Z) :
    Smooth (wrap g : Point L → ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : cover L x ∈ tsupport (wrap g : Point L → ℝ)
  · obtain ⟨y, hy, he⟩ := support_wrap hk h
    let d := y - x
    have hx : x + d = y := add_sub_cancel _ _
    have hd : cover L d = 0 := by
      apply add_left_cancel (a := cover L x)
      rw [← cover_add, hx, he, add_zero]
    have ho : ∀ᶠ w in 𝓝 x, (w + d).2.1 ∈ Ioo 0 (0+L) := by
      have h₀ : Continuous (fun w : Chart => (w + d).2.1) := by fun_prop
      apply (h₀.tendsto x).eventually
      apply isOpen_Ioo.mem_nhds
      rw [hx]
      exact (hs hy).1
    have h₁ : ContDiff ℝ ∞ (fun w : Chart => g (w + d)) :=
      hg.comp (contDiff_id.add contDiff_const)
    apply h₁.contDiffAt.congr_of_eventuallyEq
    filter_upwards [ho] with w hw
    have e := wrap_cover g (L := L) (x := w + d) (Ioo_subset_Ioc_self hw)
    rw [cover_add, hd, add_zero] at e
    exact e
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact ((cover_cont L).tendsto x).eventually (notMem_tsupport_iff_eventuallyEq.mp h)

def descended (g : Chart → ℝ) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (hs : tsupport g ⊆ strip L Z) : Test L Z where
  val := wrap g
  smooth := smooth_wrap hg hk hs
  compact := IsCompact.of_isClosed_subset (IsCompact.image hk (cover_cont L))
    (isClosed_tsupport _) (support_wrap hk)
  inside p hp := by
    obtain ⟨x,hx,rfl⟩ := support_wrap hk hp
    exact (hs hx).2

/-- The covering map preserves the measure from one fundamental period. -/
abbrev liftVolume (L : ℝ) (Z : Set ℝ) : Measure Chart :=
  volume.prod ((volume.restrict (Ioc (0 : ℝ) (0+L))).prod (volume.restrict Z))

abbrev cross (L : ℝ) [Fact (0 < L)] (Z : Set ℝ) : Measure (AddCircle L × ℝ) :=
  volume.prod (volume.restrict Z)

theorem cover_mp : MeasurePreserving (cover L) (liftVolume L Z) (cyl (cross L Z)) :=
  (MeasurePreserving.id volume).prod
    ((AddCircle.measurePreserving_mk L 0).prod (MeasurePreserving.id _))


omit [Fact (0 < L)] in
theorem strip_ae (hZ : IsOpen Z) : ∀ᵐ x ∂liftVolume L Z, x ∈ strip L Z := by
  apply (Measure.ae_prod_iff_ae_ae (strip_open hZ).measurableSet).mpr
  filter_upwards with x
  apply (Measure.ae_prod_iff_ae_ae
    ((strip_open hZ).measurableSet.preimage (show Measurable (fun p : ℝ × ℝ => (x, p)) from measurable_const.prodMk measurable_id))).mpr
  have hn : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0+L := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with y hy h
  filter_upwards [ae_restrict_mem hZ.measurableSet] with z hz
  exact ⟨⟨hy.1, lt_of_le_of_ne hy.2 h⟩, hz⟩

variable {ν : Measure (AddCircle L × ℝ)} [IsFiniteMeasureOnCompacts (cyl ν)]

omit [Fact (0 < L)] [IsFiniteMeasureOnCompacts (cyl ν)] in
theorem cover_integral (hm : MeasurePreserving (cover L) (liftVolume L Z) (cyl ν))
    (f : Point L → ℝ) (hf : Integrable f (cyl ν)) :
    (∫ p, f p ∂cyl ν) = ∫ x, f (cover L x) ∂liftVolume L Z := by
  rw [← hm.map_eq]
  exact integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)

/-- No density assumption is needed. Orthogonality implies zero by
pullback to a full-measure open period and smooth test separation there. -/
theorem eq_zero_of_test (hZ : IsOpen Z) (hν : ν = cross L Z) (u : Scalar ν)
    (h : ∀ g : Test L Z, ⟪u, g.elem ν⟫ = 0) : u = 0 := by
  have hm : MeasurePreserving (cover L) (liftVolume L Z) (cyl ν) := by
    rw [hν]
    exact cover_mp
  have hi := ((Lp.memLp u).comp_measurePreserving hm).locallyIntegrable (by norm_num)
  have he : ∀ᵐ x ∂liftVolume L Z, x ∈ strip L Z → u (cover L x) = 0 := by
    apply (strip_open hZ).ae_eq_zero_of_integral_contDiff_smul_eq_zero (hi.locallyIntegrableOn _)
    intro g hg hk hs
    let t := descended g hg hk hs
    have ht := h t
    rw [L2.inner_def, cover_integral hm _ (L2.integrable_inner _ _)] at ht
    refine (integral_congr_ae ?_).trans ht
    filter_upwards [strip_ae (L := L) hZ, hm.quasiMeasurePreserving.ae (t.elem_ae ν)]
      with x hx hx'
    change g x • u (cover L x) = ⟪u (cover L x), t.elem ν (cover L x)⟫
    have hw : t.val (cover L x) = g x := wrap_cover g (Ioo_subset_Ioc_self hx.1)
    rw [hx', hw, Real.inner_apply, smul_eq_mul, mul_comm]
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [L2.inner_def, cover_integral hm _ (L2.integrable_inner _ _)]
  apply integral_eq_zero_of_ae
  filter_upwards [he, strip_ae (L := L) hZ] with x hx hxs
  rw [hx hxs, inner_zero_left]
  rfl

theorem separate (hZ : IsOpen Z) (hν : ν = cross L Z) (u v : Scalar ν)
    (h : ∀ φ ∈ Set.range (fun g : Test L Z => g.jet ν), ⟪u, φ.1⟫ = ⟪v, φ.1⟫) : u = v := by
  apply sub_eq_zero.mp
  apply eq_zero_of_test hZ hν
  intro g
  rw [inner_sub_left, sub_eq_zero]
  exact h _ ⟨g, rfl⟩

end MicromagneticDynamicsLaw.Noether.TestFamily
