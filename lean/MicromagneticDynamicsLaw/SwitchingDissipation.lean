-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingSingle

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {μ : Measure Vec} [IsFiniteMeasure μ] {u : Motion μ} {T α γ s : ℝ}
variable {P : ℝ × Vec → Vec}

/-- Pointwise bound for almost every spin, with the endpoint traces
of the Hilbert-space path and the actual velocity representative. -/
theorem Represents.geodesic_ae (rep : Represents u T P) (h : SpherePath u T) :
    ∀ᵐ x ∂μ, distance u T x ^ 2 ≤ T * ∫ t in Ioc 0 T, ‖P (t,x)‖ ^ 2 := by
  filter_upwards [rep.slicing h] with x hx
  rw [distance, ← hx.2.1, ← hx.2.2]
  exact hx.1.geodesic

/-- Integration of the single-spin inequality and Fubini. -/
theorem Represents.geodesic_prod (rep : Represents u T P) (h : SpherePath u T) :
    (∫ x, distance u T x ^ 2 ∂μ) ≤ T * ∫ w, ‖P w‖ ^ 2 ∂(window T).prod μ := by
  have hi := (rep.square h).integral_prod_right.const_mul T
  have hm : AEStronglyMeasurable (distance u T) μ :=
    Real.continuous_arccos.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (u.m 0)).inner (Lp.aestronglyMeasurable (u.m T)))
  have hb := rep.geodesic_ae h
  have hd := hi.mono_nonneg (hm.pow 2) (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hb
  rw [rep.action_prod h, ← rep.action_eq h, ← integral_const_mul]
  exact integral_mono_ae hd hi hb

theorem SpherePath.geodesic_action (h : SpherePath u T) :
    (∫ x, distance u T x ^ 2 ∂μ) ≤ u.action T * T := by
  obtain ⟨P, rep⟩ := h.representative
  rw [mul_comm, ← rep.action_prod h]
  exact rep.geodesic_prod h

/-- Gilbert dissipation on the finite time interval. -/
def Motion.dissipation (u : Motion μ) (T α s : ℝ) := α * s * u.action T

theorem SpherePath.geodesic (h : SpherePath u T) (ha : 0 ≤ α) (hs : 0 ≤ s) :
    Geodesic u T α s := by
  unfold Geodesic
  rw [mul_assoc (α * s)]
  exact mul_le_mul_of_nonneg_left h.geodesic_action (mul_nonneg ha hs)

/-- Theorem 1.4(a). Neither the force law nor any energy condition is needed. -/
theorem SpherePath.dissipation (h : SpherePath u T)
    (hv : 0 < V μ) (ha : 0 ≤ α) (hs : 0 ≤ s) :
    α * s * V μ * meanDistance u T ^ 2 ≤ α * s * (∫ x, distance u T x ^ 2 ∂μ) ∧
    α * s * (∫ x, distance u T x ^ 2 ∂μ) ≤ u.dissipation T α s * T := by
  refine ⟨?_, h.geodesic ha hs⟩
  rw [mul_assoc (α * s)]
  exact mul_le_mul_of_nonneg_left (distance_jensen hv) (mul_nonneg ha hs)

theorem Strong.geodesic (sol : Strong u T α γ s) : Geodesic u T α s :=
  sol.spherePath.geodesic sol.damping_pos.le sol.spin_pos.le

/-- Theorem 1.4(c)(ii), alternate floor obtained directly from part (a). -/
theorem Strong.distance_floor (sol : Strong u T α γ s) (he : u.E 0 ≤ u.E T) :
    α / γ * meanDistance u T ≤ u.rms T * T :=
  sol.dissipative_geodesic he sol.geodesic

section Magnet

variable {Ω : Set Vec} [IsFiniteMeasure (volume.restrict Ω)] {v : Motion (volume.restrict Ω)}

/-- Theorem 1.4(a) with both spatial and temporal integrations displayed.
The spatial traces are taken at the prescribed times, including the endpoints. -/
theorem dissipation_on_magnet (h : SpherePath v T) (hv : 0 < volume.real Ω)
    (ha : 0 ≤ α) (hs : 0 ≤ s) :
    let d := fun x => Real.arccos ⟪v.m 0 x, v.m T x⟫
    α * s * volume.real Ω * ((∫ x in Ω, d x) / volume.real Ω) ^ 2 ≤
      α * s * (∫ x in Ω, d x ^ 2) ∧
    α * s * (∫ x in Ω, d x ^ 2) ≤
      α * s * (∫ t in Ioc 0 T, ∫ x in Ω, ‖v.p t x‖ ^ 2) * T := by
  have hv' : 0 < V (volume.restrict Ω) := by rwa [V_restrict]
  simpa only [V_restrict, meanDistance, distance, Motion.dissipation, Motion.action,
    norm_sq_integral] using! h.dissipation hv' ha hs

end Magnet

end MicromagneticDynamicsLaw.Switching
