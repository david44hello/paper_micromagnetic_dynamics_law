-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedWork

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

/-! # Pinned walls, Theorem 1.1(a)

The applied axial **scalar** need not vanish at infinity. The torque
amplitude and pinning variation are spatial L² inputs, and the latter
need not have any Bochner time norm. We derive the L¹ scalar rates by
testing on each slice. The master bound uses only their time means.

* `Periodic.Strong` lists the distributional and time hypotheses.
* `Periodic.Slab.load`, `torque_integrals` and `axial_integrals` give the
  physical normalizations. `Periodic.Strong.mean_net` splits the net force.
* `Solution.pin_ac` derives AC from the pinning chain rule, scalar work
  integrability, differentiability in the interior and endpoint continuity.
* `Periodic.Strong.increments` evaluates displacement and work on every
  subinterval. The weaker a.e. chain rule already suffices for the
  instantaneous laws and `Solution.master_bound`.
-/

open Periodic

variable {L h T : ℝ} [Fact (0 < L)] {B : Slab L h} {m : Wall L h}
    {pin : Variation L h} {U : ℝ → ℝ}

/-- The axial, spin-orbit, topological and pinning densities used in
the force and power balances are spatially integrable on a.e. slice.
In particular the uniform axial tests use the ordinary linear pairing. -/
theorem spatial_rates (hs : Strong B m pin U T) :
    let μ := Noether.cyl (Noether.Cylinder.sectionMeasure L h)
    ∀ᵐ t ∂times T,
      let w := B.magnetization m t
      let x := m.g t 0
      let p := m.p t
      Integrable (fun y => ⟪Ferri.axis,x y⟫) μ ∧
      Integrable (fun y => ⟪Ferri.axis,p y⟫) μ ∧
      Integrable (fun y => ⟪w y,J (x y) (p y)⟫) μ ∧
      Integrable (fun y => B.drive.d y * ⟪B.drive.pol,J (w y) (x y)⟫) μ ∧
      Integrable (fun y => B.drive.d y * ⟪J (w y) B.drive.pol,p y⟫) μ ∧
      Integrable (fun y => ⟪pin t y,x y⟫) μ ∧
      Integrable (fun y => ⟪pin t y,p y⟫) μ := by
  intro μ
  have hi : ∀ᵐ t ∂times T, t ∈ Ioo 0 T := by
    rw [times, Ferri.window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hs.solution.slices,hi] with t ht hti
  intro w x p
  let q := DMI.spin B.film.T ht.sphere
  let a := DMI.axis B.film.T ht.sphere
  obtain ⟨_,hd,_⟩ := ht.temporal
  have hp := Noether.tangent_of_deriv hd.value
    (Eventually.mono (Icc_mem_nhds hti.1 hti.2) hs.solution.sphere)
  exact ⟨a.axial_integrable x (ht.tangent B.background), a.axial_integrable p hp,
    phase_integrable B.film.T ht.sphere, (B.drive.integrable_sot q x).2,
    (B.drive.integrable_sot q p).1, L2.integrable_inner (pin t) x,
    L2.integrable_inner (pin t) p⟩

/-- Time integrability of all the signed scalar inputs in the balances.
The pin force and power are included individually. -/
theorem rates (hs : Strong B m pin U T) :
    Finite B.drive B.film.R m pin T ∧
    Integrable (speed m) (times T) ∧
    Integrable (spinForce B.drive B.film.R m) (times T) ∧
    Integrable (spinPower B.drive B.film.R m) (times T) ∧
    Integrable (pinForce m pin) (times T) ∧ Integrable (pinPower m pin) (times T) ∧
    Integrable (powerRate B.drive B.film.R m) (times T) := by
  have h := hs.solution
  exact ⟨h.finite B.background, h.speed_integrable, h.spin_integrable.1,
    h.spin_integrable.2, h.pin_force_integrable B.background,
    h.pin_power_integrable B.background, h.power_integrable B.background⟩

/-- Theorem 1.1(a). U(t) is the pinning energy along the given solution.
Its differentiability is the v1 assumption on the path. No absolute
continuity or endpoint identity for U is assumed. All signs use the
wall oriented from +z at the left to −z at the right. -/
theorem theorem_1_1_a (hs : Strong B m pin U T) (hd : DifferentiableOn ℝ U (Icc 0 T)) :
    let d := B.drive
    let P := phase B.film.R m
    let N := netForce d B.film.R m pin
    let E := fun t => B.literal m t + U t
    let X := mean T (stiffness m)
    (∀ᵐ t ∂times T,
      HasDerivAt (position m) (speed m t) t ∧
      d.s * P t + d.α * d.s * correlation m t = N t ∧
      HasDerivAt E (powerRate d B.film.R m t) t ∧
      deriv E t + d.α * d.s * dissipation m t + d.s * d.u * P t -
        d.β * d.s * d.u * correlation m t = d.load * speed m t + spinPower d B.film.R m t) ∧
    AbsolutelyContinuousOnInterval U 0 T ∧ AbsolutelyContinuousOnInterval E 0 T ∧
    (∫ t in (0:ℝ)..T, pinPower m pin t) = U T - U 0 ∧
    (E T - E 0) / T + d.α * d.s * mean T (dissipation m) + d.s * d.u * mean T P -
      d.β * d.s * d.u * mean T (correlation m) =
      d.load * mean T (speed m) + mean T (spinPower d B.film.R m) ∧
    d.s * mean T P + d.α * d.s * mean T (correlation m) = mean T N ∧
    Integrable N (times T) ∧ 0 < X ∧
    d.α * d.s * mean T (dissipation m) ≥
      (1 / (d.α * d.s * X)) *
        ((d.α^2 / (1 + d.α^2)) * (mean T N)^2 +
          (1 + d.α^2) * (d.s * mean T P - mean T N / (1 + d.α^2))^2) := by
  intro d P N E X
  have sol := hs.solution
  have bg := B.background
  have hu := sol.pin_ac_of_differentiable bg hd
  refine ⟨?_, hu, hs.literal_ac.add hu, sol.pin_increment bg hd le_rfl hs.positive.le le_rfl,
    hs.mean_power hd, sol.mean_force bg, (sol.finite bg).net, sol.mean_stiffness_pos bg,
    sol.master_bound bg B.damping B.spin⟩
  filter_upwards [hs.instantaneous] with t ht
  obtain ⟨hv,hf,hp⟩ := ht
  refine ⟨hv,hf,hp,?_⟩
  have he : deriv E t = powerRate d B.film.R m t := hp.deriv
  rw [he, powerRate]
  unfold P
  ring


end MicromagneticDynamicsLaw.Pinned
