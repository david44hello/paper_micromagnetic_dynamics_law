-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIPeriodic
public import MicromagneticDynamicsLaw.DMIDemag

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {R : Reference ν} {u : Noether.Field ν} {G : Gradient ν}

/-- A global azimuthal variation is in the weak H¹ graph. The constant
axial tails do not have to be in L². -/
theorem generator_H1 (T : Tails R) (hs : OnSphere R u) {X : TestSpace ν}
    (hw : X.WeakGradient (R.wall u) G) :
    H1 X.jets (axis T hs).rot (fun i => generator (G i)) := by
  intro φ hφ i j
  have he (k : Fin 3) (hk : k = 0 ∨ k = 1) :
      ⟪component k (T.core + u), φ.2 i⟫ = -⟪component k (G i), φ.1⟫ := by
    rw [← (hw φ hφ i k).2, ← (test_pair (T.core + u) (φ.2 i) k).2]
    apply integral_congr_ae
    filter_upwards [Anisotropy.offset_ae T u] with p hp
    rw [← hp]
    rcases hk with rfl | rfl
    · simp [T.axis_x]
    · simp [T.axis_y]
  change ⟪component j (generator (T.core + u)), φ.2 i⟫ = _
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [(generator_components _).1, (generator_components _).1,
      inner_neg_left, inner_neg_left, he 1 (.inr rfl)]
  · rw [(generator_components _).2.1, (generator_components _).2.1, he 0 (.inl rfl)]
  · rw [(generator_components _).2.2, (generator_components _).2.2,
      inner_zero_left, inner_zero_left, neg_zero]

omit [SigmaFinite ν] in
theorem exchange_zero (A : Exchange ν) (G : Gradient ν) :
    A.variation G (fun i => generator (G i)) = 0 := by
  unfold Exchange.variation
  apply Finset.sum_eq_zero
  intro i _
  rw [(A.integral_weight _ _).2]
  suffices (∫ p, A.A p.2 * ⟪G i p, generator (G i) p⟫ ∂cyl ν) = 0 by rw [this, mul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [generator_ae (G i)] with p h
  rw [h, real_inner_comm, J_orth, mul_zero]
  rfl

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (F : Film ν K) (hs : OnSphere F.R u)

/-- Anisotropy, joint DMI torque, transverse projection, and axial
potential. The last two terms have the same positive coefficient. -/
def total (G : Gradient ν) : ℝ :=
  let a := axis F.T hs
  F.Φ.variation F.R u a.rot + a.torque F.Di F.Db (w G) +
    (F.μ₀ * F.M^2 * ⟪F.D.Z a.rot, F.D.W.starProjection (F.D.Z a.transverse)⟫ +
     F.μ₀ * F.M^2 * ⟪a.rot, gradZ F.T hs F.D F.M⟫)

theorem total_eq (G : Gradient ν) :
    F.variation u G (axis F.T hs).rot (fun i => generator (G i)) = total F hs G := by
  rw [Film.variation, exchange_zero, zero_add, variation_eq]
  by_cases hM : F.M = 0
  · simp [total, Exterior.work, hM]
  · rw [work_split F.T hs F.D hM]
    rfl

/-- Derivative of the excess energy in the affine chart. -/
theorem total_deriv (G : Gradient ν) :
    HasDerivAt (fun t => F.energy (orbit F.T hs t) (orbitGrad G t)) (total F hs G) 0 := by
  have hd : StrongDerivative (orbit F.T hs) (orbitGrad G) (axis F.T hs).rot
      (fun i => generator (G i)) 0 := ⟨orbit_deriv F.T hs, orbitGrad_deriv G⟩
  have ht := F.deriv_energy hd (Eventually.of_forall (orbit_unit F.T hs))
  rw [orbit_zero, orbitGrad_zero, total_eq] at ht
  exact ht

/-- Weak Robin identifies the computed derivative with the torque of
the representing tangent force. -/
theorem total_work {X : TestSpace ν} {force : ℝ × S → Vec}
    (hw : X.WeakGradient (F.R.wall u) G) (hr : F.WeakRobin X.jets u G force) :
    Integrable (fun p => ⟪force p, (axis F.T hs).rot p⟫) (cyl ν) ∧
    total F hs G = ∫ p, ⟪force p, (axis F.T hs).rot p⟫ ∂cyl ν := by
  have ht : Tangent F.R u (axis F.T hs).rot := (axis F.T hs).tangent_rot
  rw [← total_eq]
  exact hr _ _ (generator_H1 F.T hs hw) ht

end MicromagneticDynamicsLaw.DMI
