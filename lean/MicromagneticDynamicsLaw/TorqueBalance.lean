-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueSolution

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether Noether.Cylinder Fourier.Periodic

/-! Identification of the full averaged torque also for chiral films.
The transverse cap concerns only Term I in this generality. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}

theorem rotation_eq (U : Tails R) {u : Noether.Field ν} (hs : OnSphere R u) (θ : ℝ) :
    Ferri.Bridge.rotated U u θ = DMI.orbit U hs θ := by
  apply Lp.ext
  filter_upwards [Ferri.Bridge.rotated_ae U u θ, DMI.orbit_ae U hs θ] with p hp hq
  apply add_left_cancel (a := R.r p)
  exact hp.trans hq.symm

theorem rotation_gradient_eq (G : Gradient ν) (θ : ℝ) :
    Ferri.Bridge.rotatedGrad G θ = DMI.orbitGrad G θ := by
  funext i
  change G i + (Real.sin θ • DMI.generator (G i) +
    (1-Real.cos θ) • DMI.generator (DMI.generator (G i))) =
    G i + (1-Real.cos θ) • DMI.generator (DMI.generator (G i)) + Real.sin θ • DMI.generator (G i)
  abel

theorem exchange_zero (A : Exchange ν) (G : Gradient ν) :
    HasDerivAt (fun θ => A.energy (DMI.orbitGrad G θ)) 0 0 := by
  have hd := A.deriv (g := DMI.orbitGrad G) (k := fun i => DMI.generator (G i))
    (DMI.orbitGrad_deriv G)
  rw [DMI.orbitGrad_zero, DMI.exchange_zero] at hd
  exact hd

variable {L h : ℝ} [Fact (0 < L)] {T α γe μ₀ Hz Di Db : ℝ}
  {D : Model L h} {A : Exchange (sectionMeasure L h)}
  {Φ : Anisotropy (AddCircle L × ℝ)} {m : Path (sectionMeasure L h) T}

local notation "F" => medium D A Φ Di Db μ₀

/-- Four contributions to the actual derivative, including both DMI
coefficients and both magnetostatic terms. -/
def contributions (F' : Film (sectionMeasure L h) (Ext L))
    (u : Noether.Field (sectionMeasure L h)) (G : Gradient (sectionMeasure L h)) :=
  F'.Φ.variation F'.R u (rot F'.T u) +
    (-2 * ⟪F'.Di • rot F'.T u + F'.Db • plane F'.T u,DMI.w G⟫) +
    (termI F' u + termII F' u)

theorem torque_pair {t : ℝ} (hs : OnSphere D.P.reference (m.u t))
    (hg : ∀ i, Integrable (m.G t i) (cyl (sectionMeasure L h)))
    (ht : m.Slice F (TestFamily.interior L h) t) :
    HasDerivAt (fun θ => DMI.internal F (Ferri.Bridge.rotated D.P.tails (m.u t) θ)
      (Ferri.Bridge.rotatedGrad (m.G t) θ)) (contributions F (m.u t) (m.G t)) 0 ∧
    literal F m t = m.spinTorque F t ∧
    literal F m t = (∫ p, ⟪m.g (t,p), rot D.P.tails (m.u t) p⟫ ∂cyl (sectionMeasure L h)) := by
  have he := DMI.internal_work D.P D.X (TestFamily.interior L h) A Φ Di Db D.M μ₀
    ht.tail hs hg (TestFamily.periodic L h) ht.spatial ht.natural
  have hp := (DMI.internal_deriv D.P D.X _ A Φ Di Db D.M μ₀
    ht.tail hs hg (TestFamily.periodic L h) ht.spatial).2
  have hsum : DMI.total F hs (m.G t) = contributions F (m.u t) (m.G t) := by
    rw [total_split F hs, contributions, plane_eq (F).T hs]
    rfl
  have hd : HasDerivAt (fun θ => DMI.internal F (Ferri.Bridge.rotated D.P.tails (m.u t) θ)
      (Ferri.Bridge.rotatedGrad (m.G t) θ)) (DMI.total F hs (m.G t)) 0 := by
    simp_rw [rotation_eq D.P.tails hs, rotation_gradient_eq]
    exact hp
  have hder : literal F m t = DMI.total F hs (m.G t) := hd.deriv
  exact ⟨hd.congr_deriv hsum,
    hder.trans (orbit_derivative F (m := m) (t := t) hs).deriv.symm, hder.trans he.2.1⟩

/-- Spatial L¹ gradients on almost every slice allow the original
DMI densities. Integrability of the total torque in time is derived
from the space-time force pairing. -/
theorem averaged_work (hh : 0 < h) (sol : Solution m F α γe Hz)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i, Integrable (m.G t i) (cyl (sectionMeasure L h))) :
    IntegrableOn (literal F m) (Ioc 0 T) ∧
    m.torque = (∫ t in Ioc 0 T, literal F m t) / T ∧
    m.torque = (∫ t in Ioc 0 T, contributions F (m.u t) (m.G t)) / T := by
  have hr := regular hh sol
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      literal F m t = m.spinTorque F t ∧ literal F m t = contributions F (m.u t) (m.G t) := by
    filter_upwards [Path.on_window hr.slices,hg,ae_restrict_mem (μ := volume) measurableSet_Ioc]
      with t ht h₁ hi
    have hp := torque_pair (m := m) (t := t) (D := D) (A := A) (Φ := Φ) (Di := Di)
      (Db := Db) (μ₀ := μ₀) (hr.sphere t ⟨hi.1.le,hi.2⟩) h₁ ht
    exact ⟨hp.2.1,hp.1.deriv⟩
  have hi := L2.integrable_inner (𝕜 := ℝ) m.g m.axis.rot
  unfold filmMeasure window at hi
  rw [integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hr.positive))
    ENNReal.ofReal_ne_top] at hi
  have hm : m.torque = (∫ t in Ioc 0 T, literal F m t) / T := by
    rw [torque_eq hr sol.axis, meanTorque,integral_congr_ae (he.mono fun _ h => h.1)]
  refine ⟨hi.integral_prod_left.congr ?_,hm,?_⟩
  · filter_upwards [he,Path.torque_derivative hr sol.axis] with t ht hd
    exact (ht.1.trans hd.deriv).symm
  · rw [hm,integral_congr_ae (he.mono fun _ h => h.2)]

end MicromagneticDynamicsLaw.Torque
