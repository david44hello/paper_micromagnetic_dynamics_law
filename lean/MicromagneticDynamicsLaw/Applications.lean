-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Fourier
public import MicromagneticDynamicsLaw.Pinned
public import MicromagneticDynamicsLaw.FerriBridgePeriodic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Applications

open Noether Noether.Cylinder Noether.TestFamily
open Fourier.Periodic

variable {L h M : ℝ} [Fact (0 < L)] {r : Magnet}
  {U : Fourier.Periodic.Point L → ℝ} {H : Fourier.Periodic.Point L → Vec}

/-- Lemma 2.3 on the physical slab. Start with the weak scalar potential,
its normalized bounded field, the Sobolev gradients and the weak Robin law.
No symmetry or square integrability of the reference field is an input. -/
theorem translation (D : NormalizedPoisson r h M U H) (hh : 0 < h)
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
    (Di Db μ₀ : ℝ) {u : Noether.Field (sectionMeasure L h)}
    {G k : Gradient (sectionMeasure L h)}
    {force : Fourier.Periodic.Point L → Vec}
    (hu : Integrable u (cyl (sectionMeasure L h))) (hs : OnSphere (D.profile hh).reference u)
    (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
    (hw : distributional (depth h) ((D.profile hh).reference.wall u) G)
    (hk : distributional (depth h) (G 0) k)
    (hr : Robin (film L h (D.profile hh) (exterior L) A Φ Di Db M μ₀) u G force) :
    let F := film L h (D.profile hh) (exterior L) A Φ Di Db M μ₀
    let μ := cyl (sectionMeasure L h)
    Integrable (F.density u G) μ ∧ F.internal u G = F.energy u G ∧
    (∀ t, F.internal (F.R.move t u) (moveGrad t G) = F.internal u G) ∧
    F.variation u G (G 0) k = 0 ∧ Integrable (fun p => ⟪force p,G 0 p⟫) μ ∧
    (∫ p, ⟪force p,G 0 p⟫ ∂μ) = 0 := by
  obtain ⟨hi,he,ha,ht⟩ := wall_noether (D.profile hh) A Φ Di Db M μ₀ H
    (Eventually.of_forall fun _ => rfl) (D.gradient_membership hh) D.maxwell.sol
    hu hs hg hw hk hr
  exact ⟨hi,he,fun t => (ha t).2.2.2.2.2.2.2,ht⟩

/-- Physical slab of Theorem 1.1(a) with the test spaces and reference
field built from the scalar potential problem. -/
def driven (D : NormalizedPoisson r h M U H) (hh : 0 < h) (hM : 0 < M)
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
    (Di Db μ₀ : ℝ) (d : Pinned.Drive (sectionMeasure L h))
    (hscale : d.s * d.γ = μ₀ * M) (hs : 0 < d.s) (hα : 0 < d.α) :
    Pinned.Periodic.Slab L h where
  thickness := hh
  ref := fromPoisson D hh hM
  A := A
  Φ := Φ
  Di := Di
  Db := Db
  μ₀ := μ₀
  drive := d
  scale := hscale
  spin := hs
  damping := hα

/-- Instantiate the two-layer model with the same test family. The
reference field is for unit source, so the affine term uses the signed
magnetization difference, including when that difference is zero. -/
def coupled (D : NormalizedPoisson r h 1 U H) (hh : 0 < h)
    (first second : Noether.Material (sectionMeasure L h))
    (mixed : Exchange (sectionMeasure L h)) (A B : Ferri.Material) (Jaf μ₀ Hz : ℝ) :
    Ferri.Bridge.Periodic.Film L h where
  profile := D.profile hh
  exterior := exterior L
  interior := interior L h
  periodic := periodic L h
  first := first
  second := second
  mixed := mixed
  Jaf := Jaf
  A := A
  B := B
  μ₀ := μ₀
  H := Hz
  thickness := hh
  exteriorField := H
  field_eq := Eventually.of_forall fun _ => rfl
  gradient := D.gradient_membership hh
  divergence := D.maxwell.sol

end MicromagneticDynamicsLaw.Applications
