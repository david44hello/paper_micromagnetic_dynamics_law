-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherSobolev

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Realize the exterior Hilbert space, zero extension, restriction
and the gradient projection on a measurable slab in a larger cylinder. -/

open Set

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]

structure Slab (ν : Measure S) where
  region : Set S
  measurable : MeasurableSet region

namespace Slab

variable (B : Slab ν)

abbrev inside := ν.restrict B.region

def film : Set (ℝ × S) := univ ×ˢ B.region

omit [SigmaFinite ν] in
theorem film_meas : MeasurableSet B.film := MeasurableSet.univ.prod B.measurable

theorem inside_eq : cyl B.inside = (cyl ν).restrict B.film := by
  simpa only [Measure.restrict_univ, cyl, inside, film] using
    Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := ν) univ B.region

theorem on_film {P : ℝ × S → Prop} (h : ∀ᵐ p ∂cyl B.inside, P p) :
    ∀ᵐ p ∂cyl ν, p ∈ B.film → P p := by
  rw [B.inside_eq] at h
  exact (ae_restrict_iff' B.film_meas).mp h

theorem restrict_ae {P : ℝ × S → Prop} (h : ∀ᵐ p ∂cyl ν, P p) :
    ∀ᵐ p ∂cyl B.inside, P p := by
  rw [B.inside_eq]
  exact ae_restrict_of_ae h

theorem zero_mem (u : Field B.inside) : MemLp (B.film.indicator u) 2 (cyl ν) := by
  rw [memLp_indicator_iff_restrict B.film_meas.nullMeasurableSet, ← B.inside_eq]
  exact Lp.memLp u

def extend (u : Field B.inside) : Field ν := (B.zero_mem u).toLp _

theorem extend_ae (u : Field B.inside) :
    B.extend u =ᵐ[cyl ν] B.film.indicator u := (B.zero_mem u).coeFn_toLp

theorem extend_add (u v : Field B.inside) : B.extend (u+v) = B.extend u + B.extend v := by
  apply Lp.ext
  filter_upwards [B.extend_ae (u+v), B.extend_ae u, B.extend_ae v,
    Lp.coeFn_add (B.extend u) (B.extend v), B.on_film (Lp.coeFn_add u v)]
    with p h k l m n
  rw [h, m, Pi.add_apply, k, l]
  by_cases hp : p ∈ B.film
  · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp, n hp, Pi.add_apply]
  · simp [hp]

theorem extend_smul (c : ℝ) (u : Field B.inside) : B.extend (c • u) = c • B.extend u := by
  apply Lp.ext
  filter_upwards [B.extend_ae (c • u), B.extend_ae u,
    Lp.coeFn_smul c (B.extend u), B.on_film (Lp.coeFn_smul c u)] with p h k l m
  rw [h, l, Pi.smul_apply, k]
  by_cases hp : p ∈ B.film
  · rw [indicator_of_mem hp, indicator_of_mem hp, m hp, Pi.smul_apply]
  · simp [hp]

theorem extend_norm (u : Field B.inside) : ‖B.extend u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (B.extend_ae u),
    eLpNorm_indicator_eq_eLpNorm_restrict B.film_meas.nullMeasurableSet]
  congr 1
  exact congrArg (fun μ => eLpNorm (⇑u) 2 μ) B.inside_eq.symm

/-- Multiplication by the indicator as a linear isometry. -/
def Z : Field B.inside →ₗᵢ[ℝ] Field ν where
  toFun := B.extend
  map_add' := B.extend_add
  map_smul' := B.extend_smul
  norm_map' := B.extend_norm

theorem Z_shift (a : ℝ) (u : Field B.inside) :
    B.Z (translate B.inside a u) = translate ν a (B.Z u) := by
  apply Lp.ext
  filter_upwards [B.extend_ae (translate B.inside a u), translate_ae a (B.Z u),
    (shift_mp ν a).quasiMeasurePreserving.ae (B.extend_ae u),
    B.on_film (translate_ae a u)] with p h k l m
  change B.Z _ p = _ at h
  change B.Z u (shift a p) = _ at l
  rw [h, k, l]
  by_cases hp : p ∈ B.film
  · rw [indicator_of_mem hp, indicator_of_mem (show shift a p ∈ B.film from hp), m hp]
  · rw [indicator_of_notMem hp, indicator_of_notMem (show shift a p ∉ B.film from hp)]

theorem adjoint_restrict (w : Field ν) :
    B.Z.toContinuousLinearMap.adjoint w =ᵐ[cyl B.inside] w := by
  have hmem : MemLp w 2 (cyl B.inside) := by
    rw [B.inside_eq]
    exact (Lp.memLp _).mono_measure Measure.restrict_le_self
  let r := hmem.toLp _
  have e : B.Z.toContinuousLinearMap.adjoint w = r := by
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
    have e₁ : (∫ p, ⟪r p, u p⟫ ∂cyl B.inside) =
        ∫ p, ⟪w p, u p⟫ ∂cyl B.inside := by
      apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with p hp
      change r p = _ at hp
      rw [hp]
    rw [e₁]
    have e₂ (f : ℝ × S → ℝ) :
        (∫ p, f p ∂cyl B.inside) = ∫ p, B.film.indicator f p ∂cyl ν := by
      rw [integral_indicator B.film_meas, B.inside_eq]
    rw [e₂]
    apply integral_congr_ae
    filter_upwards [B.extend_ae u] with p hp
    change ⟪w p, B.extend u p⟫ = _
    rw [hp]
    by_cases h : p ∈ B.film <;> simp [h]
  rw [e]
  exact hmem.coeFn_toLp

end Slab

namespace TestSpace

variable (J : TestSpace ν)

/-- Gradients of scalar tests, realized as L² vector fields. -/
def gradients : Set (Field ν) :=
  {w | ∃ φ ∈ J.jets, ∀ i, component i w = φ.2 i}

/-- The closed span onto which the Helmholtz gradient projection acts. -/
def gradientSpace : Submodule ℝ (Field ν) :=
  (Submodule.span ℝ J.gradients).topologicalClosure

theorem gradient_shift (a : ℝ) (w : Field ν) (hw : w ∈ J.gradients) :
    translate ν a w ∈ J.gradients := by
  obtain ⟨φ, hφ, h⟩ := hw
  refine ⟨_, J.stable φ hφ a, fun i => ?_⟩
  rw [component_shift, h]

theorem stable_gradientSpace (a : ℝ) (w : Field ν) (hw : w ∈ J.gradientSpace) :
    translate ν a w ∈ J.gradientSpace := by
  let V := J.gradientSpace.comap (translate ν a).toLinearMap
  have hV : IsClosed (V : Set (Field ν)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (translate ν a).continuous
  have h : J.gradientSpace ≤ V := by
    apply Submodule.topologicalClosure_minimal _ _ hV
    apply Submodule.span_le.mpr
    intro u hu
    exact (Submodule.span ℝ J.gradients).le_topologicalClosure
      (Submodule.subset_span (J.gradient_shift a u hu))
  exact h hw

def exterior (B : Slab ν) : Exterior B.inside (Field ν) where
  Z := B.Z.toContinuousLinearMap
  U := translate ν
  inverse := by intro a w; simp [translate_add]
  extend_shift := B.Z_shift
  W := J.gradientSpace
  proj := by unfold gradientSpace; infer_instance
  stable := J.stable_gradientSpace

/-- Weak Poisson input for the translated reference-field difference.
The exterior difference belongs to the closed gradient space and the
change in induction pairs to zero against gradients of scalar tests. -/
def PoissonDifference (B : Slab ν) (R : Reference B.inside) (M : ℝ) : Prop :=
  ∀ a, ∃ d ∈ J.gradientSpace,
    (∀ᵐ p ∂cyl B.inside, R.H (shift a p) - R.H p = d p) ∧
    ∀ w ∈ J.gradients, ⟪d + M • B.Z (R.step a), w⟫ = 0

theorem covariant_of_poisson (B : Slab ν) (R : Reference B.inside) (M : ℝ)
    (h : J.PoissonDifference B R M) : (J.exterior B).Covariant R M := by
  intro a
  obtain ⟨d, hd, he, hw⟩ := h a
  let z := B.Z (R.step a)
  let L := innerSL ℝ (d + M • z)
  have orth : J.gradientSpace ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
    exact Submodule.span_le.mpr (fun w h => hw w h)
  let D := J.exterior B
  have eq : d = (-M) • D.P (R.step a) := by
    have hx : D.W.starProjection ((-M) • z) = d := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := D.W) hd
      intro w h
      have ht : ⟪d + M • z, w⟫ = 0 := orth h
      rw [neg_smul, show -(M • z) - d = -(d + M • z) by abel, inner_neg_left, ht, neg_zero]
    rw [map_smul] at hx
    exact hx.symm
  have hi : D.interior (R.step a) =ᵐ[cyl B.inside] D.P (R.step a) :=
    B.adjoint_restrict _
  rw [eq] at he
  filter_upwards [he, hi, B.restrict_ae (Lp.coeFn_smul (-M) (D.P (R.step a)))] with p hp hs ht
  change R.H (shift a p) = R.H p - M • D.interior (R.step a) p
  rw [hs]
  rw [ht, Pi.smul_apply, neg_smul] at hp
  rw [sub_eq_iff_eq_add] at hp
  rw [hp, add_comm, sub_eq_add_neg]

end TestSpace

end MicromagneticDynamicsLaw.Noether
