-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherSlab

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Derive the translated weak Poisson equation from one global
reference-field equation. The reference field itself need not lie in
exterior L². Only the differences are required to be finite-energy
gradients. -/

open Set

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]

namespace Slab

variable (B : Slab ν)

/-- The induction divided by vacuum permeability, with the wall
magnetization set to zero in the exterior vacuum. -/
def induction (r H : ℝ × S → Spin) (M : ℝ) (p : ℝ × S) : Spin :=
  H p + M • B.film.indicator r p

theorem extend_step (R : Reference B.inside) (a : ℝ) :
    ∀ᵐ p ∂cyl ν, B.Z (R.step a) p =
      B.film.indicator R.r (shift a p) - B.film.indicator R.r p := by
  filter_upwards [B.extend_ae (R.step a), B.on_film (R.step_eq a)] with p hp hq
  change B.extend (R.step a) p = _
  rw [hp]
  by_cases h : p ∈ B.film
  · rw [indicator_of_mem h, hq h, indicator_of_mem (show shift a p ∈ B.film from h),
      indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem (show shift a p ∉ B.film from h),
      indicator_of_notMem h, sub_self]

end Slab

namespace TestSpace

variable (X : TestSpace ν)

/-- Weak reference-field equation tested against gradients of smooth
scalar tests. This is the divergence equation for the full induction. -/
def Solenoidal (F : ℝ × S → Spin) : Prop :=
  ∀ w ∈ X.gradients, Integrable (fun p => ⟪F p, w p⟫) (cyl ν) ∧
    (∫ p, ⟪F p, w p⟫ ∂cyl ν) = 0

theorem solenoidal_shift {F : ℝ × S → Spin} (hs : X.Solenoidal F) (a : ℝ) :
    X.Solenoidal (F ∘ shift a) := by
  intro w hw
  obtain ⟨hi, he⟩ := hs _ (X.gradient_shift (-a) w hw)
  have eq : (fun p => ⟪F (shift a p), w p⟫) =ᵐ[cyl ν]
      (fun p => ⟪F (shift a p), translate ν (-a) w (shift a p)⟫) := by
    filter_upwards [(shift_mp ν a).quasiMeasurePreserving.ae (translate_ae (-a) w)]
      with p hp
    rw [hp, show shift (-a) (shift a p) = p by simp]
  refine ⟨(((shift_mp ν a).integrable_comp hi.aestronglyMeasurable).mpr hi).congr eq.symm,
    (integral_congr_ae eq).trans ?_⟩
  exact (integral_shift ν a (fun p => ⟪F p, translate ν (-a) w p⟫)).trans he

theorem solenoidal_difference {F : ℝ × S → Spin} (hs : X.Solenoidal F)
    {a : ℝ} {f : Field ν} (he : ∀ᵐ p ∂cyl ν, f p = F (shift a p) - F p)
    (w : Field ν) (hw : w ∈ X.gradients) : ⟪f, w⟫ = 0 := by
  obtain ⟨hi, h₁⟩ := X.solenoidal_shift hs a w hw
  obtain ⟨hj, h₂⟩ := hs w hw
  have e : (fun p => ⟪f p, w p⟫) =ᵐ[cyl ν]
      (fun p => ⟪(F ∘ shift a) p, w p⟫ - ⟪F p, w p⟫) := by
    filter_upwards [he] with p hp
    rw [hp, inner_sub_left]
    rfl
  rw [L2.inner_def, integral_congr_ae e, integral_sub hi hj, h₁, h₂, sub_zero]

/-- The remaining exterior regularity input is membership of each
field difference in the closed gradient space. No projected field or
quadratic energy enters the weak equation. -/
theorem difference_of_reference (B : Slab ν) (R : Reference B.inside) (M : ℝ)
    (H : ℝ × S → Spin) (hr : ∀ᵐ p ∂cyl B.inside, H p = R.H p)
    (hd : ∀ a, ∃ d ∈ X.gradientSpace, ∀ᵐ p ∂cyl ν, H (shift a p) - H p = d p)
    (hp : X.Solenoidal (B.induction R.r H M)) :
    X.PoissonDifference B R M := by
  intro a
  obtain ⟨d, hmem, he⟩ := hd a
  refine ⟨d, hmem, ?_, ?_⟩
  · filter_upwards [B.restrict_ae he, hr,
      (shift_mp B.inside a).quasiMeasurePreserving.ae hr] with p h k l
    rw [← k, ← l, h]
  apply X.solenoidal_difference hp (a := a)
  filter_upwards [he, B.extend_step R a, Lp.coeFn_add d (M • B.Z (R.step a)),
    Lp.coeFn_smul M (B.Z (R.step a))] with p h k l m
  rw [l, Pi.add_apply, m, Pi.smul_apply, k, ← h, smul_sub]
  unfold Slab.induction
  abel

end TestSpace

end MicromagneticDynamicsLaw.Noether
