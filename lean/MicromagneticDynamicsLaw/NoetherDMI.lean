-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherLaw

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Recover the two printed DMI densities from the L² forms. The only
divergences removed are derivatives in the two unbounded or periodic
directions. No assumption of vanishing trace on the film faces is used. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}

/-- A measure-preserving family in one direction. -/
structure Motion (ν : Measure S) where
  map : ℝ → (ℝ × S) ≃ᵐ (ℝ × S)
  mp : ∀ a, MeasurePreserving (map a) (cyl ν) (cyl ν)

def longitudinal (ν : Measure S) [SigmaFinite ν] : Motion ν :=
  ⟨shift, shift_mp ν⟩

/-- Directional W¹,¹ difference quotient. The representatives for both
the product and its derivative are required to belong to L¹. -/
def Motion.L1Derivative (Y : Motion ν) (f d : ℝ × S → ℝ) : Prop :=
  ∃ u v : Lp ℝ 1 (cyl ν), u =ᵐ[cyl ν] f ∧ v =ᵐ[cyl ν] d ∧
    HasDerivAt (fun a => Lp.compMeasurePreservingₗᵢ ℝ _ (Y.mp a) u) v 0

theorem Motion.L1Derivative.integral_zero {Y : Motion ν} {f d : ℝ × S → ℝ}
    (h : Y.L1Derivative f d) : (∫ p, d p ∂cyl ν) = 0 := by
  obtain ⟨u, v, _, hv, hd⟩ := h
  let L : Lp ℝ 1 (cyl ν) →L[ℝ] ℝ := L1.integralCLM
  have he (w : Lp ℝ 1 (cyl ν)) : L w = ∫ p, w p ∂cyl ν :=
    (L1.integral_eq w).symm.trans (L1.integral_eq_integral w)
  rw [← integral_congr_ae hv, ← he]
  apply (L.hasFDerivAt.comp_hasDerivAt 0 hd).unique
  apply (hasDerivAt_const (0 : ℝ) (L u)).congr_of_eventuallyEq
  filter_upwards with a
  rw [Function.comp_apply, he, he u, ← (Y.mp a).integral_comp' (fun p => u p)]
  exact integral_congr_ae (Lp.coeFn_compMeasurePreserving u (Y.mp a))

/-- Sobolev product and directional difference quotient inputs along
the line and circle for the four planar fluxes m_z m_j. -/
def PlanarProducts [SigmaFinite ν] (Y : Motion ν) (R : Reference ν)
    (u : Field ν) (g : Gradient ν) : Prop :=
  ∀ i j : Fin 3, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
    (if i = 0 then longitudinal ν else Y).L1Derivative
      (fun p => R.wall u p 2 * R.wall u p j)
      (fun p => R.wall u p 2 * g i p j + R.wall u p j * g i p 2)

def term (R : Reference ν) (u : Field ν) (g : Gradient ν) (i j k : Fin 3)
    (p : ℝ × S) : ℝ := R.wall u p j * g i p k

def atom (R : Reference ν) (u : Field ν) (g : Gradient ν) (i j k : Fin 3) : ℝ :=
  ∫ p, term R u g i j k p ∂cyl ν

theorem term_int (T : Tails R) {u : Field ν} {g : Gradient ν} (hs : OnSphere R u)
    (hg : ∀ i, Integrable (g i) (cyl ν)) (i j k : Fin 3) :
    Integrable (term R u g i j k) (cyl ν) := by
  have hm : AEStronglyMeasurable (R.wall u) (cyl ν) :=
    T.meas.add (Lp.aestronglyMeasurable u)
  have hp : Integrable (fun p => g i p k) (cyl ν) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hg i)
  apply hp.bdd_mul (c := 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hm)
  filter_upwards [hs] with p h
  exact (PiLp.norm_apply_le (R.wall u p) j).trans_eq h

theorem atom_transverse (T : Tails R) (u : Field ν) (g : Gradient ν) (i j k : Fin 3)
    (hj : j = 0 ∨ j = 1) :
    atom R u g i j k = ⟪T.transverse j u, component k (g i)⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.transverse_ae j hj u, component_ae k (g i)] with p h l
  unfold term
  rw [h, l, Real.inner_apply, mul_comm]

theorem atom_swap [SigmaFinite ν] (T : Tails R) {u : Field ν} {g : Gradient ν}
    (hs : OnSphere R u) (hg : ∀ i, Integrable (g i) (cyl ν)) {Y : Motion ν}
    (hd : PlanarProducts Y R u g) (i j : Fin 3) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
    atom R u g i 2 j = -atom R u g i j 2 := by
  apply eq_neg_of_add_eq_zero_left
  unfold atom
  rw [← integral_add (term_int T hs hg _ _ _) (term_int T hs hg _ _ _)]
  exact (hd i j hi hj).integral_zero

/-- Interfacial div and transport terms, and the three components
of m dotted with curl m, expanded in coordinates. -/
def dmiDensity (Di Db : ℝ) (R : Reference ν) (u : Field ν) (g : Gradient ν)
    (p : ℝ × S) : ℝ :=
  Di * ((term R u g 0 2 0 p + term R u g 1 2 1 p) -
    (term R u g 0 0 2 p + term R u g 1 1 2 p)) +
  Db * ((term R u g 1 0 2 p - term R u g 2 0 1 p) +
    (term R u g 2 1 0 p - term R u g 0 1 2 p) +
    (term R u g 0 2 1 p - term R u g 1 2 0 p))

theorem dmiDensity_int (T : Tails R) {u : Field ν} {g : Gradient ν} (hs : OnSphere R u)
    (hg : ∀ i, Integrable (g i) (cyl ν)) (Di Db : ℝ) :
    Integrable (dmiDensity Di Db R u g) (cyl ν) := by
  have h := term_int T hs hg
  exact ((((h 0 2 0).add (h 1 2 1)).sub ((h 0 0 2).add (h 1 1 2))).const_mul Di).add
    (((((h 1 0 2).sub (h 2 0 1)).add ((h 2 1 0).sub (h 0 1 2))).add
      ((h 0 2 1).sub (h 1 2 0))).const_mul Db)

theorem dmiDensity_eq [SigmaFinite ν] (T : Tails R) {u : Field ν} {g : Gradient ν}
    (hs : OnSphere R u) (hg : ∀ i, Integrable (g i) (cyl ν)) {Y : Motion ν}
    (hd : PlanarProducts Y R u g) (Di Db : ℝ) :
    (∫ p, dmiDensity Di Db R u g p ∂cyl ν) = T.chiral Di Db u g := by
  have h := term_int T hs hg
  have h₀ : (0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1 := .inl rfl
  have h₁ : (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1 := .inr rfl
  have e := atom_swap T hs hg hd
  have l := atom_transverse T u g
  unfold dmiDensity
  rw [integral_add
      ((((h 0 2 0).fun_add (h 1 2 1)).sub' ((h 0 0 2).fun_add (h 1 1 2))).const_mul Di)
      (((((h 1 0 2).sub' (h 2 0 1)).fun_add ((h 2 1 0).sub' (h 0 1 2))).fun_add
        ((h 0 2 1).sub' (h 1 2 0))).const_mul Db),
    integral_const_mul, integral_const_mul,
    integral_sub ((h _ _ _).fun_add (h _ _ _)) ((h _ _ _).fun_add (h _ _ _)),
    integral_add (h _ _ _) (h _ _ _), integral_add (h _ _ _) (h _ _ _),
    integral_add (((h _ _ _).sub' (h _ _ _)).fun_add ((h _ _ _).sub' (h _ _ _)))
      ((h _ _ _).sub' (h _ _ _)),
    integral_add ((h _ _ _).sub' (h _ _ _)) ((h _ _ _).sub' (h _ _ _)),
    integral_sub (h _ _ _) (h _ _ _), integral_sub (h _ _ _) (h _ _ _),
    integral_sub (h _ _ _) (h _ _ _)]
  change Di * ((atom R u g 0 2 0 + atom R u g 1 2 1) -
      (atom R u g 0 0 2 + atom R u g 1 1 2)) +
    Db * ((atom R u g 1 0 2 - atom R u g 2 0 1) +
      (atom R u g 2 1 0 - atom R u g 0 1 2) +
      (atom R u g 0 2 1 - atom R u g 1 2 0)) = _
  have l₀ := fun i k => l i 0 k h₀
  have l₁ := fun i k => l i 1 k h₁
  simp only [e 0 0 h₀ h₀, e 1 1 h₁ h₁, e 0 1 h₀ h₁, e 1 0 h₁ h₀,
    l₀, l₁, Tails.chiral, dmi]
  ring

end MicromagneticDynamicsLaw.Noether
