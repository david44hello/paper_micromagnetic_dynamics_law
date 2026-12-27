-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.Noether
public import MicromagneticDynamicsLaw.TestFamilyWitness
public import MicromagneticDynamicsLaw.TestFamilyWeak

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether.TestFamily

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set
open scoped ContDiff

/-! Smooth scalar test families for the periodic wall film and its
exterior. The input data are the period L and the slab thickness h.
Theorems interior_nonzero and exterior_nonzero give witnesses with
all three derivatives nonzero. The operations interior, exterior, and
periodic supply the test arguments of the translation and time laws.

The two applications below express the spatial graph equations by
ordinary integrals. Neither uses a density or mollification hypothesis.
The reference, material, boundary, and time hypotheses of the laws
remain explicit. -/

open Cylinder

variable {L : ℝ} [Fact (0 < L)] {h : ℝ}

theorem interior_weak (m : Point L → Spin) (G : Gradient (sectionMeasure L h)) :
    (interior L h).WeakGradient m G ↔ distributional (depth h) m G :=
  weak_iff (J := interior L h) (Z := depth h) rfl m G

theorem interior_h1 (v : Field (sectionMeasure L h)) (k : Gradient (sectionMeasure L h)) :
    H1 (interior L h).jets v k ↔ distributional (depth h) v k :=
  h1_iff (J := interior L h) (Z := depth h) rfl v k

theorem exterior_gradients (L : ℝ) [Fact (0 < L)] :
    (exterior L).gradients = Set.range (fun g : Test L univ => g.gradient (transverse L)) :=
  gradients_eq (J := exterior L) (Z := univ) rfl

/-- The weak boundary equation on all tangent distributional H¹ tests.
The scalar test functions themselves have support away from the faces.
There is no trace restriction on the vector test v. -/
def Robin (F : Film (sectionMeasure L h) (Field (transverse L)))
    (u : Field (sectionMeasure L h)) (G : Gradient (sectionMeasure L h))
    (force : Point L → Spin) : Prop :=
  ∀ (v : Field (sectionMeasure L h)) (k : Gradient (sectionMeasure L h)),
    distributional (depth h) v k → Tangent F.R u v →
    Integrable (fun p => ⟪force p, v p⟫) (cyl (sectionMeasure L h)) ∧
    F.variation u G v k = ∫ p, ⟪force p, v p⟫ ∂cyl (sectionMeasure L h)

theorem robin_iff (F : Film (sectionMeasure L h) (Field (transverse L)))
    (u : Field (sectionMeasure L h)) (G : Gradient (sectionMeasure L h))
    (force : Point L → Spin) :
    F.WeakRobin (interior L h).jets u G force ↔ Robin F u G force := by
  unfold Film.WeakRobin Robin
  simp only [interior_h1]

/-- Concrete substitution in Lemma 2.3. The cylindrical test families
and periodic test property are all constructed here. -/
theorem wall_noether
    (P : Profile (sectionMeasure L h))
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
    (Di Db M μ₀ : ℝ)
    (H : Point L → Spin)
    (hH : ∀ᵐ p ∂cyl (sectionMeasure L h), H p = P.H p)
    (hgrad : ∀ a, ∃ d ∈ (exterior L).gradientSpace,
      ∀ᵐ p ∂cyl (transverse L), H (shift a p) - H p = d p)
    (hdiv : (exterior L).Solenoidal ((slab L h).induction P.reference.r H M))
    {u : Field (sectionMeasure L h)} {G k : Gradient (sectionMeasure L h)}
    {force : Point L → Spin}
    (hu : Integrable u (cyl (sectionMeasure L h))) (hs : OnSphere P.reference u)
    (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
    (hw : distributional (depth h) (P.reference.wall u) G)
    (hk : distributional (depth h) (G 0) k)
    (hr : Robin (film L h P (exterior L) A Φ Di Db M μ₀) u G force) :
    let F := film L h P (exterior L) A Φ Di Db M μ₀
    let μ := cyl (sectionMeasure L h)
    Integrable (F.density u G) μ ∧ F.internal u G = F.energy u G ∧
    (∀ a, let w := F.R.move a u
          let g := moveGrad a G
          OnSphere F.R w ∧ Integrable w μ ∧ (∀ i, Integrable (g i) μ) ∧
          distributional (depth h) (F.R.wall w) g ∧ Integrable (F.density w g) μ ∧
          (∫ p, F.density w g p ∂μ) = (∫ p, F.density u G p ∂μ) ∧
          F.D.stray F.R M μ₀ w = F.D.stray F.R M μ₀ u ∧
          F.internal w g = F.internal u G) ∧
    F.variation u G (G 0) k = 0 ∧ Integrable (fun p => ⟪force p, G 0 p⟫) μ ∧
    (∫ p, ⟪force p, G 0 p⟫ ∂μ) = 0 := by
  obtain ⟨hi, he, ha, ht⟩ := Cylinder.periodic_noether P (exterior L) (interior L h)
    A Φ Di Db M μ₀ H hH hgrad hdiv hu hs hg (periodic L h)
    ((interior_weak _ _).mpr hw) ((interior_h1 _ _).mpr hk) ((robin_iff _ _ _ _).mpr hr)
  refine ⟨hi, he, fun a => ?_, ht⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ha a
  exact ⟨h₁, h₂, h₃, (interior_weak _ _).mp h₄, h₅⟩

/-- The time argument with the same test families, using the continuous
representative of the energy at the two endpoints. -/
theorem wall_time {a b : ℝ} (hab : a < b) (P : Profile (sectionMeasure L h))
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
    (Di Db M μ₀ : ℝ)
    {u : ℝ → Field (sectionMeasure L h)} {g : ℝ → Gradient (sectionMeasure L h)}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b)
    (hs : ∀ᵐ t, t ∈ Icc a b → OnSphere P.reference (u t) ∧
      Integrable (u t) (cyl (sectionMeasure L h)) ∧
      (∀ i, Integrable (g t i) (cyl (sectionMeasure L h))) ∧
      distributional (depth h) (P.reference.wall (u t)) (g t))
    (v : ℝ → Field (sectionMeasure L h)) (k : ℝ → Gradient (sectionMeasure L h))
    (force : ℝ → Point L → Spin)
    (hd : ∀ᵐ t, t ∈ Ioo a b → StrongDerivative u g (v t) (k t) t ∧
      distributional (depth h) (v t) (k t) ∧
      Robin (film L h P (exterior L) A Φ Di Db M μ₀) (u t) (g t) (force t)) :
    let F := film L h P (exterior L) A Φ Di Db M μ₀
    let E := fun t => F.energy (u t) (g t)
    let W := fun t => ∫ p, ⟪force t p, v t p⟫ ∂cyl (sectionMeasure L h)
    AbsolutelyContinuousOnInterval E a b ∧
    (∀ᵐ t, t ∈ Icc a b → F.internal (u t) (g t) = E t) ∧
    (∀ᵐ t, t ∈ Ioo a b → HasDerivAt E (W t) t) ∧
    (∫ t in a..b, W t) = E b - E a := by
  apply Cylinder.periodic_time hab P (exterior L) (interior L h) (periodic L h)
    A Φ Di Db M μ₀ hu hg _ v k force
  · simpa only [interior_h1, robin_iff] using hd
  · simpa only [interior_weak] using hs

end MicromagneticDynamicsLaw.Noether.TestFamily
