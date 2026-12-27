-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.WallLimits
public import MicromagneticDynamicsLaw.FerriBridgeRotation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Wall

open Set
variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {F : Noether.Film ν K} {T : ℝ} {J : Noether.TestSpace ν}

namespace Path

variable {m : Path ν T}

open Ferri.Bridge

def orbit (m : Path ν T) (F : Noether.Film ν K) (t θ : ℝ) :=
  F.energy (rotated F.T (m.u t) θ) (rotatedGrad (m.G t) θ)

def spinTorque (m : Path ν T) (F : Noether.Film ν K) (t : ℝ) :=
  deriv (m.orbit F t) 0

/-- The weak boundary pairing can be used with the actual generator of a
global rotation. The spin need not be integrable on the infinite film. -/
theorem torque_derivative (h : m.Regular F J) (hz : m.axis.z = Ferri.axis) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (m.orbit F t)
      (∫ y, ⟪m.g (t,y), m.axis.rot (t,y)⟫ ∂Noether.cyl ν) 0 := by
  have he := m.axis.generator
  unfold filmMeasure window at he
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr
    (inv_pos.mpr h.positive))] at he
  filter_upwards [on_window h.slices, Measure.ae_ae_of_ae_prod he,
    on_window (P := fun t => t ∈ Ioo 0 T) (Eventually.of_forall fun _ hi => hi)]
    with t ht hrot hi
  have hs := h.sphere t ⟨hi.1.le, hi.2.le⟩
  have hd := F.chain_rule (rotated_deriv F.T (m.u t) (m.G t))
    (Eventually.of_forall (rotated_sphere F.T hs)) (az_H1 F.T ht.spatial)
    (force := fun y => m.g (t,y)) (by simpa using ht.natural)
  apply hd.congr_deriv
  apply integral_congr_ae
  filter_upwards [ht.spin, hrot, az_ae F.T (m.u t)] with y hm hy ha
  apply congrArg (fun v => ⟪m.g (t,y), v⟫)
  refine ha.trans (Eq.trans ?_ hy.symm)
  rw [hm, hz]
  rfl

theorem torque_mean (h : m.Regular F J) (hz : m.axis.z = Ferri.axis) :
    m.torque = (∫ t in (0:ℝ)..T, m.spinTorque F t) / T := by
  rw [torque, space_time_pair h.positive, intervalIntegral.integral_of_le h.positive.le,
    intervalIntegral.integral_of_le h.positive.le]
  congr 1
  apply integral_congr_ae
  filter_upwards [torque_derivative h hz] with t ht
  exact ht.deriv.symm

theorem axial_balance [IsFiniteMeasure ν] (h : m.Regular F J) (he : m.Ends)
    (hz : m.axis.z = Ferri.axis) {α s H : ℝ} (hd : m.Driven α 0 s 0 H 0 0) :
    2 * m.Sarea * s * m.speed =
      (∫ t in (0:ℝ)..T, m.spinTorque F t) / T + α * s * ⟪m.axis.rot, m.p⟫ := by
  rw [← torque_mean h hz]
  unfold Driven at hd
  rw [zero_smul] at hd
  exact (m.axis.tests m.x m.p m.g α s m.Sarea H h.area hd (noether h) (jump h he)).2.2

/-- A constant orbit has zero torque. -/
theorem invariant (h : m.Regular F J) (hz : m.axis.z = Ferri.axis)
    (hi : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ θ, m.orbit F t θ = m.energy F t) :
    m.torque = 0 := by
  rw [torque_mean h hz, intervalIntegral.integral_of_le h.positive.le]
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), m.spinTorque F t = 0 := by
    filter_upwards [hi] with t ht
    rw [spinTorque, show m.orbit F t = (fun _ => m.energy F t) from funext ht]
    simp
  rw [integral_eq_zero_of_ae he, zero_div]

end Path

end MicromagneticDynamicsLaw.Wall
