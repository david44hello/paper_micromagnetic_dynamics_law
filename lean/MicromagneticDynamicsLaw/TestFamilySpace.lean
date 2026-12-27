-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.TestFamilyAction

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether.TestFamily

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set
open scoped ContDiff

/-! The interior and exterior scalar test families and their jets. -/

open Cylinder

variable {L : ℝ} [Fact (0 < L)] {Z : Set ℝ}

/-- The L² values and weak derivatives of all smooth periodic functions
compactly supported in the cylinder over the open set Z. -/
def space (ν : Measure (AddCircle L × ℝ)) [SigmaFinite ν]
    [IsLocallyFiniteMeasure (cyl ν)] [(cyl ν).InnerRegularCompactLTTop]
    (hZ : IsOpen Z) (hν : ν = cross L Z) : TestSpace ν where
  jets := Set.range (fun g : Test L Z => g.jet ν)
  separate := separate hZ hν
  stable := by
    rintro _ ⟨g, rfl⟩ a
    exact ⟨g.xmove a, g.xmove_jet ν a⟩
  smooth := by
    rintro _ ⟨g, rfl⟩
    have h := g.x_derivative ν 0
    rw [neg_zero, translate_zero] at h
    exact h
  cutoff := by
    rintro _ ⟨g, rfl⟩
    exact g.x_cutoff ν
  mixed := by
    rintro _ ⟨g, rfl⟩ i
    refine ⟨(g.diff 0).jet ν, ⟨_, rfl⟩, (g.diff i).jet ν, ⟨_, rfl⟩, rfl, rfl, ?_⟩
    change ((g.diff 0).diff i).elem ν = ((g.diff i).diff 0).elem ν
    apply Lp.ext
    exact (((g.diff 0).diff i).elem_ae ν).trans
      ((EventuallyEq.of_eq (g.mixed 0 i)).trans (((g.diff i).diff 0).elem_ae ν).symm)

abbrev depth (h : ℝ) := Ioo (-h/2) (h/2)

/-- Smooth periodic tests supported away from the upper and lower faces. -/
def interior (L : ℝ) [Fact (0 < L)] (h : ℝ) : TestSpace (sectionMeasure L h) :=
  space (sectionMeasure L h) (Z := depth h) isOpen_Ioo (inside_eq L h)

/-- Smooth periodic tests with compact support in x and z. -/
def exterior (L : ℝ) [Fact (0 < L)] : TestSpace (transverse L) :=
  space (transverse L) (Z := univ) isOpen_univ (by simp [cross, transverse])

theorem mem_interior {h : ℝ} {φ} : φ ∈ (interior L h).jets ↔
    ∃ g : Test L (depth h), g.jet (sectionMeasure L h) = φ := Iff.rfl

theorem mem_exterior {φ} : φ ∈ (exterior L).jets ↔
    ∃ g : Test L univ, g.jet (transverse L) = φ := Iff.rfl

/-- All circle translates of a test and its y derivative are supported
in the same finite-measure set. The derivative is a strong L² derivative. -/
theorem periodic (L : ℝ) [Fact (0 < L)] (h : ℝ) : PeriodicTests (interior L h) := by
  intro φ hφ
  obtain ⟨g, rfl⟩ := mem_interior.mp hφ
  have hk := g.saturation_compact
  refine ⟨g.saturation, hk.measurableSet, hk.measure_lt_top.ne, ?_, ?_⟩
  · intro a
    filter_upwards [g.y_ae h (-a)] with p hp
    intro hn
    exact hp.trans (image_eq_zero_of_notMem_tsupport (g.outside hn _))
  · intro a
    refine ⟨(g.ymove (-a)).jet _, mem_interior.mpr ⟨_, rfl⟩, ?_, ?_, ?_⟩
    · exact congrArg Prod.fst (g.ymove_jet h (-a))
    · rw [g.ymove_jet h (-a)]
      exact g.y_derivative h a
    · rw [g.ymove_jet h (-a)]
      filter_upwards [(g.diff 1).y_ae h (-a)] with p hp
      intro hn
      exact hp.trans (image_eq_zero_of_notMem_tsupport
        (fun hmem => g.outside hn _ (support_partial _ _ hmem)))


/-- A concrete cylinder equality, including the restriction to the
open depth range. -/
theorem restricted_volume :
    cyl (cross L Z) =
      (cyl (transverse L)).restrict {p : Point L | p.2.2 ∈ Z} := by
  have he : {p : Point L | p.2.2 ∈ Z} =
      (univ : Set ℝ) ×ˢ ((univ : Set (AddCircle L)) ×ˢ Z) := by
    ext p
    simp
  rw [he, ← Measure.prod_restrict, ← Measure.prod_restrict]
  simp [cross, cyl]

/-- Continuous compactly supported test representatives are determined
everywhere by their L² values, including on the seam. -/
theorem elem_ext {ν : Measure (AddCircle L × ℝ)} [IsFiniteMeasureOnCompacts (cyl ν)]
    (hZ : IsOpen Z) (hν : ν = cross L Z) {f g : Test L Z} (he : f.elem ν = g.elem ν) :
    f.val = g.val := by
  have h : f.val =ᵐ[cyl ν] g.val :=
    (f.elem_ae ν).symm.trans ((EventuallyEq.of_eq (congrArg (fun w : Scalar ν => ⇑w) he)).trans
      (g.elem_ae ν))
  rw [hν, restricted_volume] at h
  have ho : IsOpen {p : Point L | p.2.2 ∈ Z} :=
    hZ.preimage (continuous_snd.comp continuous_snd)
  have heq := Measure.eqOn_open_of_ae_eq h ho f.smooth.continuous.continuousOn
    g.smooth.continuous.continuousOn
  funext p
  by_cases hp : p.2.2 ∈ Z
  · exact heq hp
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hp (f.inside p h)),
      image_eq_zero_of_notMem_tsupport (fun h => hp (g.inside p h))]

theorem elem_zero {ν : Measure (AddCircle L × ℝ)} [IsFiniteMeasureOnCompacts (cyl ν)]
    (hZ : IsOpen Z) (hν : ν = cross L Z) {f : Test L Z} (he : f.elem ν = 0) :
    f.val = 0 := by
  have h : f.val =ᵐ[cyl ν] (0 : Point L → ℝ) :=
    (f.elem_ae ν).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp he)
  rw [hν, restricted_volume] at h
  have ho : IsOpen {p : Point L | p.2.2 ∈ Z} :=
    hZ.preimage (continuous_snd.comp continuous_snd)
  have heq := Measure.eqOn_open_of_ae_eq h ho f.smooth.continuous.continuousOn
    continuousOn_const
  funext p
  by_cases hp : p.2.2 ∈ Z
  · exact heq hp
  · exact image_eq_zero_of_notMem_tsupport (fun h => hp (f.inside p h))

end MicromagneticDynamicsLaw.Noether.TestFamily
