-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIOrbit

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}
  {u : Noether.Field ν} (T : Tails R) (hs : OnSphere R u)

theorem generator_components (v : Noether.Field ν) :
    component 0 (generator v) = -component 1 v ∧
    component 1 (generator v) = component 0 v ∧
    component 2 (generator v) = 0 := by
  refine ⟨Lp.ext ?_, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [component_ae 0 (generator v), generator_ae v, component_ae 1 v,
      Lp.coeFn_neg (component 1 v)] with p h k l n
    rw [h, k, spinJ, n, Pi.neg_apply, l]
    rfl
  · filter_upwards [component_ae 1 (generator v), generator_ae v, component_ae 0 v]
      with p h k l
    simp [h, k, spinJ, l]
  · filter_upwards [component_ae 2 (generator v), generator_ae v,
      Lp.coeFn_zero ℝ 2 (cyl ν)] with p h k l
    rw [h, k, spinJ, l]
    rfl

include T in
theorem atom_int (u : Noether.Field ν) (G : Gradient ν) (i j k : Fin 3)
    (hj : j = 0 ∨ j = 1) : Integrable (term R u G i j k) (cyl ν) := by
  have h := (Lp.memLp (T.transverse j u)).integrable_mul (Lp.memLp (component k (G i)))
  apply h.congr
  filter_upwards [T.transverse_ae j hj u, component_ae k (G i)] with p h1 h2
  simp [term, h1, h2]

theorem pair_components (G : Gradient ν) :
    ⟪(axis T hs).transverse, w G⟫ =
      ⟪T.transverse 0 u, component 2 (G 0)⟫ + ⟪T.transverse 1 u, component 2 (G 1)⟫ ∧
    ⟪(axis T hs).rot, w G⟫ =
      ⟪T.transverse 0 u, component 2 (G 1)⟫ - ⟪T.transverse 1 u, component 2 (G 0)⟫ := by
  have h₀ : (0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1 := .inl rfl
  have h₁ : (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1 := .inr rfl
  rw [pair_along (axis T hs) rfl (w_ae G), pair_across (axis T hs) rfl (w_ae G),
    ← atom_transverse T u G 0 0 2 h₀, ← atom_transverse T u G 1 1 2 h₁,
    ← atom_transverse T u G 1 0 2 h₀, ← atom_transverse T u G 0 1 2 h₁]
  unfold atom
  rw [← integral_add (atom_int T u G _ _ _ h₀) (atom_int T u G _ _ _ h₁),
    ← integral_sub (atom_int T u G _ _ _ h₀) (atom_int T u G _ _ _ h₁)]
  refine ⟨rfl, integral_congr_ae ?_⟩
  filter_upwards with p
  change across (R.wall u p) (gradAt G p) = _
  simp only [across, gradAt, term]
  ring

/-- The weak first variation on the spin-rotation test, including
the rotation of the z derivatives in the two twist summands. -/
theorem variation_eq (G : Gradient ν) (Di Db : ℝ) :
    T.chiralVariation Di Db u G (axis T hs).rot (fun i => generator (G i)) =
      (axis T hs).torque Di Db (w G) := by
  obtain ⟨h₀, h₁⟩ := pair_components T hs G
  rw [Axis.torque, Axis.chiralField, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, h₀, h₁]
  have h : (axis T hs).rot = generator (T.core + u) := rfl
  simp only [Tails.chiralVariation, Tails.chiral, Tails.transverse, dmi, h,
    (generator_components _).1, (generator_components _).2.1,
    (generator_components _).2.2, inner_zero_right, inner_neg_left, inner_neg_right]
  ring

/-- Derivative of the reduced energy directly in L², without any
additional L¹ hypotheses on the wall or its derivatives. -/
theorem chiral_deriv (G : Gradient ν) (Di Db : ℝ) :
    HasDerivAt (fun t => T.chiral Di Db (orbit T hs t) (orbitGrad G t))
      ((axis T hs).torque Di Db (w G)) 0 := by
  have h := T.deriv_chiral Di Db (g := orbitGrad G) (k := fun i => generator (G i))
    (orbit_deriv T hs) (orbitGrad_deriv G)
  rw [orbit_zero, orbitGrad_zero, variation_eq] at h
  exact h

end MicromagneticDynamicsLaw.DMI
