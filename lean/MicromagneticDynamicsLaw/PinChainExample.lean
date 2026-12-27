-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinChain

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PinChain

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Pinned Pinned.Periodic Noether.Cylinder

/-! # Spatial examples of the pinning hypothesis

A smooth scalar response to a localized measurement of any first spatial
derivative produces an L² variation by weak integration by parts. The
orthogonal projection gives a tangent representative on the unit sphere.
-/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Noether.Reference ν}

/-- Tangent projection in spatial L², even on the infinite film. -/
def project (tails : Noether.Tails R) {u : Space ν} (hu : Noether.OnSphere R u)
    (q : Space ν) : Space ν :=
  let M := DMI.spin tails hu
  (-M.turn (M.turn q))

theorem project_ae (tails : Noether.Tails R) {u : Space ν} (hu : Noether.OnSphere R u)
    (q : Space ν) :
    ∀ᵐ y ∂Noether.cyl ν, project tails hu q y = tangent (R.wall u y) (q y) := by
  let M := DMI.spin tails hu
  filter_upwards [Lp.coeFn_neg (M.turn (M.turn q)), M.turn_ae (M.turn q),
    M.turn_ae q, M.unit] with y h₀ h₁ h₂ hy
  change (-M.turn (M.turn q)) y = tangent (M.m y) (q y)
  rw [h₀, Pi.neg_apply, h₁, h₂, J_sq _ _ hy, neg_neg]

theorem project_tangent (tails : Noether.Tails R) {u : Space ν}
    (hu : Noether.OnSphere R u) (q : Space ν) :
    Noether.Tangent R u (project tails hu q) := by
  filter_upwards [project_ae tails hu q, hu] with y hy hm
  rw [hy, ← neg_neg (tangent _ _), ← J_sq _ _ hm, inner_neg_right, real_inner_comm,
    J_orth_left, neg_zero]

variable [SigmaFinite ν] {J : Noether.TestSpace ν}
  {F : State ν → ℝ} {z : State ν} {q : Space ν}

theorem IsVariation.projected (hv : IsVariation J R F z q) (tails : Noether.Tails R)
    (hu : Noether.OnSphere R z.1) : IsVariation J R F z (project tails hu q) := by
  obtain ⟨A,hA,hv⟩ := hv
  refine ⟨A,hA,?_⟩
  intro v k hw ht
  rw [hv v k hw ht, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht,project_ae tails hu q] with y hty hy
  rw [hy, tangent_pair _ _ _ hty]

/-- The weak spatial measurement of gradient component (i,j) against φ. -/
def probe (φ : Noether.Scalar ν) (i j : Fin 3) : State ν →L[ℝ] ℝ :=
  let G := ContinuousLinearMap.snd ℝ (Space ν) (Noether.Gradient ν)
  let P : Noether.Gradient ν →L[ℝ] Space ν := ContinuousLinearMap.proj i
  (Noether.TestSpace.test j φ).comp (P.comp G)

omit [SigmaFinite ν] in
theorem probe_eq (φ : Noether.Scalar ν) (i j : Fin 3) (x : State ν) :
    probe φ i j x = ⟪Noether.component j (x.2 i), φ⟫ :=
  Noether.TestSpace.test_eq _ _ _

variable {φ : Noether.Scalar ν × (Fin 3 → Noether.Scalar ν)} {f : ℝ → ℝ}

/-- For a C¹ response to a spatial gradient measurement, weak integration
by parts moves the derivative onto the measuring test function. -/
theorem probe_variation (hφ : φ ∈ J.jets) (hf : ContDiff ℝ 1 f)
    (i j : Fin 3) (x : State ν) :
    IsVariation J R (f ∘ probe φ.1 i j) x
      ((-deriv f (probe φ.1 i j x)) •
        ContinuousLinearMap.adjoint (Noether.component j) (φ.2 i)) := by
  let A := probe φ.1 i j
  have hd := (hf.differentiable one_ne_zero (A x)).hasDerivAt
  refine ⟨_, (hd.comp_hasFDerivAt x A.hasFDerivAt).hasFDerivWithinAt, ?_⟩
  intro v k hw _
  rw [real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  change deriv f (A x) * probe φ.1 i j (v,k) =
    -deriv f (A x) * ⟪Noether.component j v, φ.2 i⟫
  rw [probe_eq φ.1 i j (v,k)]
  change deriv f (A x) * ⟪Noether.component j (k i), φ.1⟫ = _
  rw [hw φ hφ i j, neg_mul, mul_neg, neg_neg]

/-- Both hypotheses for the energy argument hold for the projected
representative. The L² variation is pointwise tangent. -/
theorem probe_pin (tails : Noether.Tails R) (hφ : φ ∈ J.jets) (hf : ContDiff ℝ 1 f)
    (i j : Fin 3) :
    LocallyLipschitzOn (admissible J R) (f ∘ probe φ.1 i j) ∧
    ∀ x ∈ admissible J R, ∃ p : Space ν,
      Noether.Tangent R x.1 p ∧ IsVariation J R (f ∘ probe φ.1 i j) x p := by
  refine ⟨(hf.comp (probe φ.1 i j).contDiff).locallyLipschitz.locallyLipschitzOn, ?_⟩
  intro x hx
  exact ⟨_, project_tangent tails hx.1 _,
    (probe_variation hφ hf i j x).projected tails hx.1⟩

/-- Each nonzero gradient field is detected by a strictly positive
quadratic energy from this family. -/
theorem positive_probe (J : Noether.TestSpace ν) (x : State ν) (i : Fin 3)
    (hx : x.2 i ≠ 0) :
    ∃ φ ∈ J.jets, ∃ j, 0 < (probe φ.1 i j x)^2 := by
  by_contra! hn
  apply hx
  apply J.separates
  intro φ hφ j
  rw [map_zero]
  change probe φ.1 i j x = 0
  by_contra he
  exact (hn φ hφ j).not_gt (sq_pos_of_ne_zero he)

/-- The tangent pin field for the gradient measurement. Values away from
the unit-sphere constraint are immaterial. -/
def probeField (tails : Noether.Tails R) (m : Motion ν)
    (φ : Noether.Scalar ν × (Fin 3 → Noether.Scalar ν)) (i j : Fin 3)
    (f : ℝ → ℝ) (t : ℝ) : Space ν := by
  classical
  exact if hu : Noether.OnSphere R (m.u t) then
    project tails hu ((-deriv f (probe φ.1 i j (state m t))) •
      ContinuousLinearMap.adjoint (Noether.component j) (φ.2 i))
    else 0

section Slab

variable {L h T : ℝ} [Fact (0 < L)] {B : Slab L h} {m : Wall L h}

/-- The periodic law can be applied to this explicit pin field using
only the wall equation and its regularity, for every C¹ response. -/
theorem probe_inputs {ψ : Noether.Scalar (sectionMeasure L h) ×
    (Fin 3 → Noether.Scalar (sectionMeasure L h))}
    (hψ : ψ ∈ (Noether.TestFamily.interior L h).jets)
    (hf : ContDiff ℝ 1 f) (i j : Fin 3)
    (hs : ∀ᵐ t ∂times T, Noether.OnSphere B.film.R (m.u t)) :
    let p := probeField B.film.T m ψ i j f
    let E := f ∘ probe ψ.1 i j
    Represents B m p E T ∧ LocallyLipschitzOn (domain B) E ∧
      ∀ᵐ t ∂times T, Noether.Tangent B.film.R (m.u t) (p t) := by
  intro p E
  refine ⟨?_, (probe_pin B.film.T hψ hf i j).1, ?_⟩
  · unfold Represents
    filter_upwards [hs] with t ht
    simp only [p, probeField, dite_eq_left ht]
    exact (probe_variation hψ hf i j (state m t)).projected B.film.T ht
  · filter_upwards [hs] with t ht
    simp only [p, probeField, dite_eq_left ht]
    exact project_tangent B.film.T ht _

end Slab


end MicromagneticDynamicsLaw.PinChain
