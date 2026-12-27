-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedLaw
public import MicromagneticDynamicsLaw.Mobility

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! Average the force identity only after testing on each spatial slice.
The common real coefficients in the quadratic test are constant in time,
so the Bessel estimate is for the means themselves. -/

variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {Jt : Noether.TestSpace ν}
  {D : Drive ν} {m : Motion ν} {pin : ℝ → Space ν} {U : ℝ → ℝ} {t T : ℝ}

theorem Slice.quadratic (h : Slice F Jt D m pin U t) (bg : Background F) :
    Ferri.Quadratic (stiffness m t) (stiffness m t) (correlation m t)
      (phase F.R m t) (dissipation m t) := by
  let q := DMI.spin F.T h.sphere
  let x := m.g t 0
  let p := m.p t
  intro r b
  have he := norm_shift x (q.turn x) p (q.orth x) (q.isometry x (h.tangent bg)) (-r) b
  have hz := sq_nonneg ‖p - (-r) • x - b • q.turn x‖
  rw [he] at hz
  rw [phase_eq F.T h.sphere]
  change 2*r*(-⟪x,p⟫) + 2*b*⟪q.turn x,p⟫ - r^2*‖x‖^2 - b^2*‖x‖^2 ≤ ‖p‖^2
  linarith only [hz]

/-- All means in the master inequality are genuine Lebesgue integrals. -/
structure Finite (D : Drive ν) (R : Noether.Reference ν) (m : Motion ν)
    (pin : ℝ → Space ν) (T : ℝ) : Prop where
  dx : Integrable (stiffness m) (times T)
  dt : Integrable (dissipation m) (times T)
  corr : Integrable (correlation m) (times T)
  top : Integrable (phase R m) (times T)
  net : Integrable (netForce D R m pin) (times T)

namespace Solution
variable (h : Solution F Jt D m pin U T)

include h in
theorem finite (bg : Background F) : Finite D F.R m pin T := by
  have hx := Ferri.Bridge.ac_mem (h.ac.gradient 0)
  have hj := Ferri.Bridge.act_mem F.T (Ferri.Bridge.ac_mem h.ac.value) hx
  have hc : Integrable (correlation m) (times T) :=
    (Ferri.inner_integrable hx h.velocity).neg
  have hp : Integrable (phase F.R m) (times T) := by
    apply (Ferri.inner_integrable hj h.velocity).congr
    filter_upwards [h.slices] with t ht
    rw [phase_eq F.T ht.sphere, action_eq F.T ht.sphere]
  have hn : Integrable (netForce D F.R m pin) (times T) := by
    apply ((hp.const_mul D.s).add (hc.const_mul (D.α * D.s))).congr
    exact (h.instantaneous bg).mono fun _ ht => ht.force
  exact ⟨(memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx,
    (memLp_two_iff_integrable_sq_norm h.velocity.aestronglyMeasurable).mp h.velocity,
    hc, hp, hn⟩

include h in
theorem mean_stiffness_pos (bg : Background F) : 0 < mean T (stiffness m) := by
  have hi := (h.finite bg).dx
  have hp : ∀ᵐ t ∂times T, 0 < stiffness m t := h.slices.mono fun _ ht =>
    ht.positive_stiffness bg
  have he : Function.support (stiffness m) =ᵐ[times T] univ :=
    hp.mono fun _ ht => ⟨fun _ => mem_univ _, fun _ => ht.ne'⟩
  have hm : 0 < times T (Function.support (stiffness m)) := by
    rw [measure_congr he]
    simp [times, Ferri.window, Real.volume_Ioc, h.positive]
  exact div_pos ((integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ ht => ht.le)
    hi).mpr hm) h.positive

include h in
theorem mean_force (bg : Background F) :
    D.s * mean T (phase F.R m) + D.α * D.s * mean T (correlation m) =
      mean T (netForce D F.R m pin) := by
  have hi := h.finite bg
  have he : (fun t => D.s * phase F.R m t + D.α * D.s * correlation m t)
      =ᵐ[times T] netForce D F.R m pin := (h.instantaneous bg).mono fun _ ht => ht.force
  have hh := Ferri.avg_congr he
  rw [Ferri.avg_add (hi.top.const_mul _) (hi.corr.const_mul _),
    Ferri.avg_mul, Ferri.avg_mul] at hh
  exact hh

include h in
theorem bessel (bg : Background F) :
    mean T (correlation m)^2 + mean T (phase F.R m)^2 ≤
      mean T (stiffness m) * mean T (dissipation m) := by
  have hi := h.finite bg
  have hq := Ferri.avg_quadratic h.positive hi.dx hi.dx hi.corr hi.top hi.dt
    (h.slices.mono fun _ ht => ht.quadratic bg)
  have hx := h.mean_stiffness_pos bg
  have he := hq.bessel hx hx
  rw [← add_div, div_le_iff₀ hx, mul_comm] at he
  exact he

include h in
theorem master_bound (bg : Background F) (ha : 0 < D.α) (hs : 0 < D.s) :
    let B := mean T (netForce D F.R m pin)
    let P := mean T (phase F.R m)
    let X := mean T (stiffness m)
    D.α * D.s * mean T (dissipation m) ≥
      (1 / (D.α * D.s * X)) *
        ((D.α^2 / (1 + D.α^2)) * B^2 +
          (1 + D.α^2) * (D.s * P - B / (1 + D.α^2))^2) :=
  Theorem1.unified_force_dissipation_floor _ _ _ _ _ _ _ ha hs
    (h.mean_stiffness_pos bg) (h.mean_force bg) (h.bessel bg)

end Solution

end MicromagneticDynamicsLaw.Pinned
