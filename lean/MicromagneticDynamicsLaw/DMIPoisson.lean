-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIDemag

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Noether Set

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  (B : Slab ν) (X : TestSpace ν)

/-- Weak Poisson equation Δu = div f for the full exterior field q = ∇u.
Only the pairings against gradients of scalar tests need be integrable.
Membership in the affine gradient space is imposed separately. -/
def Poisson (X : TestSpace ν) (q f : ℝ × S → Vec) : Prop :=
  ∀ v ∈ X.gradients, Integrable (fun p => ⟪q p,v p⟫) (cyl ν) ∧
    Integrable (fun p => ⟪f p,v p⟫) (cyl ν) ∧
    (∫ p, ⟪q p,v p⟫ ∂cyl ν) = ∫ p, ⟪f p,v p⟫ ∂cyl ν

theorem poisson_increment {q f : ℝ × S → Vec} (h : Poisson X q f)
    (d v : Noether.Field ν) :
    Poisson X (fun p => q p + d p) (fun p => f p + v p) ↔
      ∀ w ∈ X.gradients, ⟪v - d, w⟫ = 0 := by
  have aux (w : Noether.Field ν) (hw : w ∈ X.gradients) :
      (∫ p, ⟪q p + d p,w p⟫ ∂cyl ν) = (∫ p, ⟪f p + v p,w p⟫ ∂cyl ν) ↔
      ⟪v - d,w⟫ = 0 := by
    obtain ⟨hi,hj,he⟩ := h w hw
    simp only [inner_add_left]
    rw [integral_add hi (L2.integrable_inner (𝕜 := ℝ) d w),
      integral_add hj (L2.integrable_inner (𝕜 := ℝ) v w), he, inner_sub_left,
      L2.inner_def, L2.inner_def, sub_eq_zero, add_right_inj, eq_comm]
  constructor
  · intro hn w hw
    exact (aux w hw).mp (hn w hw).2.2
  · intro hn w hw
    obtain ⟨hi,hj,_⟩ := h w hw
    refine ⟨?_, ?_, (aux w hw).mpr (hn w hw)⟩
    · simp only [inner_add_left]
      exact hi.add (L2.integrable_inner (𝕜 := ℝ) d w)
    · simp only [inner_add_left]
      exact hj.add (L2.integrable_inner (𝕜 := ℝ) v w)

variable {R : Reference B.inside} {u : Noether.Field B.inside}
  (T : Tails R) (hs : OnSphere R u)

/-- The change from the reference to the pure axial source is exactly
the zero extension of the affine axial increment. -/
theorem source_ae :
    B.film.indicator (fun p => R.wall u p 2 • z) =ᵐ[cyl ν]
      fun p => B.film.indicator R.r p + B.Z (axialIncrement T hs) p := by
  filter_upwards [B.on_film (axial_wall T hs), B.extend_ae (axialIncrement T hs)] with p h k
  change B.Z _ p = _ at k
  rw [k]
  by_cases hp : p ∈ B.film
  · simp only [indicator_of_mem hp]
    exact (h hp).symm
  · simp [indicator_of_notMem hp]

/-- Existence and uniqueness of the correction in the exterior gradient
space, relative to the reference solution. The full field and source
may both fail to be square integrable on the exterior. -/
theorem axial_poisson_iff {q : ℝ × S → Vec}
    (hq : Poisson X q (B.film.indicator R.r)) (d : Noether.Field ν)
    (hd : d ∈ X.gradientSpace) :
    Poisson X (fun p => q p + d p) (B.film.indicator (fun p => R.wall u p 2 • z)) ↔
      d = (X.exterior B).P (axialIncrement T hs) := by
  let v := B.Z (axialIncrement T hs)
  let D := X.exterior B
  have he : Poisson X (fun p => q p + d p) (B.film.indicator (fun p => R.wall u p 2 • z)) ↔
      Poisson X (fun p => q p + d p) (fun p => B.film.indicator R.r p + v p) := by
    unfold Poisson
    apply forall_congr'
    intro w
    have h : (fun p => ⟪B.film.indicator (fun p => R.wall u p 2 • z) p,w p⟫) =ᵐ[cyl ν]
        fun p => ⟪B.film.indicator R.r p + v p,w p⟫ := by
      filter_upwards [source_ae B T hs] with p hp
      rw [hp]
    rw [integrable_congr h, integral_congr_ae h]
  rw [he, poisson_increment X hq d v]
  constructor
  · intro hv
    let L := innerSL ℝ (v - d)
    have orth : X.gradientSpace ≤ L.ker := by
      apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
      exact Submodule.span_le.mpr (fun w h => hv w h)
    have eq : D.W.starProjection v = d := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := D.W) hd
      intro w hw
      exact orth hw
    exact eq.symm
  · rintro rfl w hw
    have h : w ∈ D.W := Submodule.le_topologicalClosure _ (Submodule.subset_span hw)
    exact Submodule.starProjection_inner_eq_zero v w h


/-- Identification with the horizontal part of the weak axial solution.
The only field input is the reference gradient q, with its weak
equation and normalization on the film. -/
theorem axial_solution {q : ℝ × S → Vec} {M : ℝ} (hM : M ≠ 0)
    (hq : Poisson X q (B.film.indicator R.r))
    (href : ∀ᵐ p ∂cyl B.inside, R.H p = (-M) • q p) :
    ∃! d : Noether.Field ν, d ∈ X.gradientSpace ∧
      Poisson X (fun p => q p + d p) (B.film.indicator (fun p => R.wall u p 2 • z)) ∧
      (∀ᵐ p ∂cyl B.inside, gradZ T hs (X.exterior B) M p = tangent z (q p + d p)) := by
  let D := X.exterior B
  let d := D.P (axialIncrement T hs)
  have hd : d ∈ X.gradientSpace := D.W.starProjection_apply_mem _
  refine ⟨d, ⟨hd, (axial_poisson_iff B X T hs hq d hd).mpr rfl, ?_⟩, ?_⟩
  · have hi : D.interior (axialIncrement T hs) =ᵐ[cyl B.inside] d := B.adjoint_restrict _
    filter_upwards [gradZ_ae T hs D hM, href, hi] with p h k l
    change gradZ T hs D M p = _
    have he : D.field R M (axialIncrement T hs) p = (-M) • (q p + d p) := by
      rw [Exterior.field, k, l, smul_add, neg_smul, neg_smul, sub_eq_add_neg]
    rw [h, he, tangent, real_inner_smul_right, mul_smul, ← smul_sub, neg_smul, neg_smul,
      smul_neg, neg_neg, inv_smul_smul₀ hM]
    rfl
  · intro e he
    exact (axial_poisson_iff B X T hs hq e he.1).mp he.2.1

end MicromagneticDynamicsLaw.DMI
