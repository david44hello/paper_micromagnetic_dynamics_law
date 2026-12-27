-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedDisplacement

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! The equation in integrated form. We use differentiability of U
along the path, with no time bound on the spatial pinning variation.
In particular, the work of pinning need not be included in the drive. -/

namespace Periodic

open Noether.Cylinder

variable {L h T : ℝ} [Fact (0 < L)] {B : Slab L h} {m : Wall L h}
  {pin : Variation L h} {U : ℝ → ℝ}

namespace Slab
variable (B : Slab L h)

/-- The minus sign in the SOT force uses the polarization paired with
m × ∂x m. The SOT power instead uses m × pol paired with ∂t m. -/
theorem torque_integrals (m : Wall L h) (t : ℝ) :
    spinForce B.drive B.film.R m t = -(B.μ₀ * B.ref.M) *
      (∫ y, B.drive.d y * ⟪B.drive.pol, J (B.magnetization m t y) (m.g t 0 y)⟫
        ∂Noether.cyl (sectionMeasure L h)) ∧
    spinPower B.drive B.film.R m t = -(B.μ₀ * B.ref.M) *
      (∫ y, B.drive.d y * ⟪J (B.magnetization m t y) B.drive.pol, m.p t y⟫
        ∂Noether.cyl (sectionMeasure L h)) := by
  rw [← B.scale]
  exact ⟨rfl,rfl⟩

/-- The physical axial coordinates, including the reference subtraction. -/
theorem axial_integrals (m : Wall L h) (t : ℝ) :
    position m t = (∫ y, (B.magnetization m t y 2 - B.ref.P.r y.1 2)
      ∂Noether.cyl (sectionMeasure L h)) / (2*(L*h)) ∧
    speed m t = (∫ y, m.p t y 2 ∂Noether.cyl (sectionMeasure L h)) / (2*(L*h)) := by
  unfold position speed
  rw [area_eq B.thickness]
  constructor
  · congr 1
    apply integral_congr_ae
    filter_upwards with y
    change ⟪Ferri.axis,m.u t y⟫ = (B.ref.P.r y.1 + m.u t y) 2 - B.ref.P.r y.1 2
    rw [← Ferri.Bridge.ez_axis, PiLp.add_apply, add_sub_cancel_left, Noether.ez,
      EuclideanSpace.inner_single_left]
    simp
  · simp [← Ferri.Bridge.ez_axis, Noether.ez, EuclideanSpace.inner_single_left]

end Slab

namespace Strong
variable (hs : Strong B m pin U T)
include hs

theorem mean_net :
    mean T (netForce B.drive B.film.R m pin) =
      B.drive.load + B.drive.β * B.drive.s * B.drive.u * mean T (stiffness m) +
        mean T (spinForce B.drive B.film.R m) - mean T (pinForce m pin) := by
  have h := hs.solution
  have hc : Integrable (fun _ : ℝ => B.drive.load) (times T) := by
    unfold times Ferri.window
    exact integrable_const _
  have hx := (h.finite B.background).dx.const_mul (B.drive.β * B.drive.s * B.drive.u)
  have hf := h.spin_integrable.1
  have hp := h.pin_force_integrable B.background
  change Ferri.avg T (fun t => B.drive.load + B.drive.β * B.drive.s * B.drive.u *
    stiffness m t + spinForce B.drive B.film.R m t - pinForce m pin t) = _
  rw [Ferri.avg_sub ((hc.fun_add hx).fun_add hf) hp, Ferri.avg_add (hc.fun_add hx) hf,
    Ferri.avg_add hc hx, Ferri.avg_const hs.positive, Ferri.avg_mul]

theorem increments (hd : DifferentiableOn ℝ U (Icc 0 T))
    {a b : ℝ} (h₀ : 0 ≤ a) (hab : a ≤ b) (hT : b ≤ T) :
    (∫ t in a..b, speed m t) = position m b - position m a ∧
    (∫ t in a..b, pinPower m pin t) = U b - U a ∧
    (∫ t in a..b, powerRate B.drive B.film.R m t) =
      (B.literal m b + U b) - (B.literal m a + U a) := by
  have h := hs.solution
  refine ⟨h.displacement B.background h₀ hab hT, h.pin_increment B.background hd h₀ hab hT, ?_⟩
  rw [(hs.literal_eq ⟨h₀.trans hab,hT⟩).2, (hs.literal_eq ⟨h₀,hab.trans hT⟩).2]
  exact h.energy_increment B.background hd h₀ hab hT

/-- The power identity with all endpoint terms evaluated, in the same
time normalization as the force law. -/
theorem mean_power (hd : DifferentiableOn ℝ U (Icc 0 T)) :
    let d := B.drive
    ((B.literal m T + U T) - (B.literal m 0 + U 0)) / T +
      d.α * d.s * mean T (dissipation m) + d.s * d.u * mean T (phase B.film.R m) -
      d.β * d.s * d.u * mean T (correlation m) =
    d.load * mean T (speed m) + mean T (spinPower d B.film.R m) := by
  intro d
  have h := hs.solution
  have hi := h.finite B.background
  have hv := h.speed_integrable.const_mul d.load
  have hp := h.spin_integrable.2
  have hw := hi.dt.const_mul (d.α * d.s)
  have hf := hi.top.const_mul (d.s * d.u)
  have hc := hi.corr.const_mul (d.β * d.s * d.u)
  have he : Ferri.avg T (powerRate d B.film.R m) =
      ((B.literal m T + U T) - (B.literal m 0 + U 0)) / T := by
    rw [Ferri.avg, Ferri.window, ← intervalIntegral.integral_of_le hs.positive.le]
    exact congrArg (· / T) (hs.increments hd le_rfl hs.positive.le le_rfl).2.2
  rw [← he]
  unfold powerRate
  rw [Ferri.avg_add (((hv.fun_add hp).sub' hw).sub' hf) hc,
    Ferri.avg_sub ((hv.fun_add hp).sub' hw) hf, Ferri.avg_sub (hv.fun_add hp) hw,
    Ferri.avg_add hv hp, Ferri.avg_mul, Ferri.avg_mul, Ferri.avg_mul, Ferri.avg_mul]
  unfold mean
  ring

end Strong
end Periodic

end MicromagneticDynamicsLaw.Pinned
