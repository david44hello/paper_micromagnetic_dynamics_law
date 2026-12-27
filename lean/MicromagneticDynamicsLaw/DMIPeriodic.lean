-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIChiral
public import MicromagneticDynamicsLaw.NoetherPeriodic

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Noether

section Tests

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

def coeff (t : ℝ) (j : Fin 3) : Fin 3 → ℝ :=
  ![![Real.cos t, -Real.sin t, 0], ![Real.sin t, Real.cos t, 0], ![0,0,1]] j

theorem rotate_row (t : ℝ) (j : Fin 3) (m : Vec) :
    rotate t m j = ∑ k, coeff t j k * m k := by
  fin_cases j <;> simp [Fin.sum_univ_three, coeff, rotate]
  ring

theorem rotate_test {m n : ℝ × S → Vec} {f : ℝ × S → ℝ}
    (hi : ∀ k : Fin 3, Integrable (fun p => m p k * f p) (cyl ν))
    {t : ℝ} (hr : ∀ᵐ p ∂cyl ν, n p = rotate t (m p)) (j : Fin 3) :
    Integrable (fun p => n p j * f p) (cyl ν) ∧
    (∫ p, n p j * f p ∂cyl ν) =
      ∑ k, coeff t j k * ∫ p, m p k * f p ∂cyl ν := by
  have he : (fun p => n p j * f p) =ᵐ[cyl ν] fun p =>
      ∑ k, coeff t j k * (m p k * f p) := by
    filter_upwards [hr] with p h
    simp only [h, rotate_row, Finset.sum_mul, mul_assoc]
  have hI (k : Fin 3) (_ : k ∈ Finset.univ) := (hi k).const_mul (coeff t j k)
  refine ⟨(integrable_finsetSum _ hI).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ hI]
  simp_rw [integral_const_mul]

theorem test_pair (v : Noether.Field ν) (f : Scalar ν) (j : Fin 3) :
    Integrable (fun p => v p j * f p) (cyl ν) ∧
    (∫ p, v p j * f p ∂cyl ν) = ⟪component j v, f⟫ := by
  have he : (fun p => v p j * f p) =ᵐ[cyl ν] fun p => ⟪component j v p, f p⟫ := by
    filter_upwards [component_ae j v] with p h
    simp [h, mul_comm]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he.symm,
    (integral_congr_ae he).trans (L2.inner_def _ _).symm⟩

variable {R : Reference ν} {u : Noether.Field ν} (T : Tails R) (hs : OnSphere R u)

/-- The rotated jet is the actual weak gradient on every test family. -/
theorem weak_orbit [SigmaFinite ν] {G : Gradient ν} {X : TestSpace ν}
    (hw : X.WeakGradient (R.wall u) G) (t : ℝ) :
    X.WeakGradient (R.wall (orbit T hs t)) (orbitGrad G t) := by
  intro φ hφ i j
  have hm := rotate_test (f := φ.2 i) (fun k => (hw φ hφ i k).1) (orbit_ae T hs t) j
  have hg := rotate_test (f := φ.1) (fun k => (test_pair (G i) φ.1 k).1)
    (show ∀ᵐ p ∂cyl ν, orbitGrad G t i p = rotate t (G i p) from
      (orbitGrad_ae G t).mono fun _ hp => hp i) j
  refine ⟨hm.1, ?_⟩
  rw [hm.2, ← (test_pair (orbitGrad G t i) φ.1 j).2, hg.2]
  simp_rw [(hw φ hφ i _).2, (test_pair (G i) φ.1 _).2, mul_neg, Finset.sum_neg_distrib]

theorem orbitGrad_int {G : Gradient ν} (hg : ∀ i, Integrable (G i) (cyl ν)) (t : ℝ)
    (i : Fin 3) : Integrable (orbitGrad G t i) (cyl ν) := by
  apply (hg i).norm.mono' (Lp.aestronglyMeasurable _)
  filter_upwards [orbitGrad_ae G t] with p h
  rw [h i, rotate_norm]

end Tests

open Noether.Cylinder

variable {L : ℝ} [Fact (0 < L)] {h : ℝ} (P : Profile (sectionMeasure L h))
  (X : TestSpace (sectionMeasure L h))
  {u : Noether.Field (sectionMeasure L h)} {G : Gradient (sectionMeasure L h)}

/-- Theorem 1.2(d) on the periodic film, differentiating the integral
of the original densities along the rotation of the wall. Periodicity
is imposed only on scalar tests. -/
theorem periodic_deriv (hu : Integrable u (cyl (sectionMeasure L h)))
    (hs : OnSphere P.reference u) (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
    (hp : PeriodicTests X) (hw : X.WeakGradient (P.reference.wall u) G) (Di Db : ℝ) :
    HasDerivAt (fun t => ∫ p, dmiDensity Di Db P.reference (orbit P.tails hs t)
        (orbitGrad G t) p ∂cyl (sectionMeasure L h))
      ((axis P.tails hs).torque Di Db (w G)) 0 :=
  torque_of_products P.tails hs hg (planar_products P X hp hu hs hg hw) Di Db


theorem orbit_int (hu : Integrable u (cyl (sectionMeasure L h)))
    (hs : OnSphere P.reference u) (t : ℝ) :
    Integrable (orbit P.tails hs t) (cyl (sectionMeasure L h)) := by
  have hx := P.transverse_int hu 0 (.inl rfl)
  have hy := P.transverse_int hu 1 (.inr rfl)
  let a : Vec := !₂[Real.cos t - 1, Real.sin t, 0]
  let b : Vec := !₂[-Real.sin t, Real.cos t - 1, 0]
  apply ((hu.fun_add (hx.smul_const a)).fun_add (hy.smul_const b)).congr
  filter_upwards [orbit_ae P.tails hs t] with p h
  apply add_left_cancel (a := P.reference.r p)
  change _ = P.reference.wall (orbit P.tails hs t) p
  rw [h]
  ext i
  fin_cases i <;> simp [Reference.wall, rotate, a, b] <;> ring

/-- For every angle the original density is integrable, its gradient
is the weak gradient of the rotated wall, and the integral coincides
with the reduced energy. -/
theorem periodic_energy (hu : Integrable u (cyl (sectionMeasure L h)))
    (hs : OnSphere P.reference u) (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
    (hp : PeriodicTests X) (hw : X.WeakGradient (P.reference.wall u) G) (Di Db t : ℝ) :
    let μ := cyl (sectionMeasure L h)
    let v := orbit P.tails hs t
    let F := orbitGrad G t
    X.WeakGradient (P.reference.wall v) F ∧
    Integrable (dmiDensity Di Db P.reference v F) μ ∧
    (∫ p, dmiDensity Di Db P.reference v F p ∂μ) = P.tails.chiral Di Db v F := by
  have ht := weak_orbit P.tails hs hw t
  have hs' := orbit_unit P.tails hs t
  have hg' := orbitGrad_int hg t
  exact ⟨ht, dmiDensity_int P.tails hs' hg' Di Db, dmiDensity_eq P.tails hs' hg'
    (planar_products P X hp (orbit_int P hu hs t) hs' hg' ht) Di Db⟩

end MicromagneticDynamicsLaw.DMI
