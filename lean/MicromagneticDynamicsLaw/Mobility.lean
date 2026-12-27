-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Axis
public import MicromagneticDynamicsLaw.Forces
public import MicromagneticDynamicsLaw.Theorem1MobilityFloor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : Spin μ}

namespace Spin

/-- Master lower bound on a spatial slice or a normalized space-time window.
The internal variation vanishes in the translation direction. -/
theorem master (q : Spin μ) (x p g pin applied sot : Field μ) (α β s u : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hx : x ≠ 0) (ht : q.Tangent x)
    (h : q.Force p (u • x) g pin applied sot α β s) (htrans : ⟪g, x⟫ = 0) :
    let F := -⟪applied, x⟫ + β * s * u * ‖x‖ ^ 2 + ⟪sot, x⟫ + ⟪pin, x⟫
    α * s * ‖p‖ ^ 2 ≥ (1 / (α * s * ‖x‖ ^ 2)) *
      ((α ^ 2 / (1 + α ^ 2)) * F ^ 2 +
        (1 + α ^ 2) * (s * ⟪q.turn x, p⟫ - F / (1 + α ^ 2)) ^ 2) := by
  exact Theorem1.unified_force_dissipation_floor α s _ _ _ _ _ ha hs
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    (q.wall_tests x p g pin applied sot α β s u h htrans).1
    (by simpa only [neg_sq] using q.bessel x p ht)

end Spin

def floorValue (α s F D P : ℝ) :=
  (α / (1 + α ^ 2)) * (F / (s * D)) +
    ((1 + α ^ 2) / (α * s * F * D)) * (s * P - F / (1 + α ^ 2)) ^ 2

def defect (α s F speed D : ℝ) := speed - (α * s / F) * D

theorem floor_identity (α s F D C P : ℝ) (ha : 0 < α) (hs : 0 < s)
    (hF : 0 < F) (hD : 0 < D) (h : s * P + α * s * C = F) :
    floorValue α s F D P = (α * s / F) * ((C ^ 2 + P ^ 2) / D) := by
  unfold floorValue
  have h1 : 0 < 1 + α ^ 2 := by positivity
  field_simp
  rw [← h]
  ring

/-- The finite-window gap splits into the dissipation defect and the
squared distance from translation plus precession. -/
theorem mobility_gap (x p : Field μ) (α s F speed : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hF : 0 < F) (hx : x ≠ 0) (ht : q.Tangent x)
    (hb : s * ⟪q.turn x, p⟫ + α * s * (-⟪x, p⟫) = F) :
    speed - floorValue α s F (‖x‖ ^ 2) ⟪q.turn x, p⟫ =
      defect α s F speed (‖p‖ ^ 2) + (α * s / F) * ‖remainder x (q.turn x) p‖ ^ 2 := by
  rw [floor_identity _ _ _ _ _ _ ha hs hF (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) hb,
    neg_sq, defect, residual_gap x _ p (q.orth x) (q.isometry x ht) hx]
  ring

/-- Finite window in Theorem 1.1(b) with speed already corrected for the
energy change. This includes the weak dissipation inequality. -/
theorem mobility (x p : Field μ) (α s F speed : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hF : 0 < F) (hx : x ≠ 0) (ht : q.Tangent x)
    (hb : s * ⟪q.turn x, p⟫ + α * s * (-⟪x, p⟫) = F)
    (hd : α * s * ‖p‖ ^ 2 ≤ F * speed) :
    floorValue α s F (‖x‖ ^ 2) ⟪q.turn x, p⟫ ≤ speed ∧
    (speed = floorValue α s F (‖x‖ ^ 2) ⟪q.turn x, p⟫ ↔
      defect α s F speed (‖p‖ ^ 2) = 0 ∧
      ∃ l b : ℝ, ∀ᵐ r ∂μ, p r = (-l) • x r + b • J (q.m r) (x r)) := by
  have hcoeff : 0 < α * s / F := by positivity
  have hn : 0 ≤ defect α s F speed (‖p‖ ^ 2) := by
    rw [defect, sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hF, mul_comm speed]
    exact hd
  have hg := mobility_gap x p α s F speed ha hs hF hx ht hb
  have hrem := mul_nonneg hcoeff.le (sq_nonneg ‖remainder x (q.turn x) p‖)
  have hD := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hproj := residual_gap x _ p (q.orth x) (q.isometry x ht) hx
  refine ⟨by linarith, ?_⟩
  constructor
  · intro he
    have hz : ‖remainder x (q.turn x) p‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (show (α * s / F) * ‖remainder x (q.turn x) p‖ ^ 2 = 0 by
        linarith only [he, hn, hg, hrem])).resolve_left hcoeff.ne'
    rw [hz, add_zero] at hproj
    obtain ⟨c, b, hc⟩ := (q.bessel_eq_iff x p ht hx).1
      (by rw [mul_comm (‖x‖ ^ 2), ← div_eq_iff hD.ne']; exact hproj.symm)
    exact ⟨by linarith only [hn, he, hg, hrem], -c, b, by simpa only [neg_neg] using hc⟩
  · rintro ⟨hzero, l, b, hp⟩
    have he := (q.bessel_eq_iff x p ht hx).2 ⟨-l, b, hp⟩
    rw [floor_identity _ _ _ _ _ _ ha hs hF hD hb, neg_sq, he,
      mul_div_cancel_left₀ _ hD.ne']
    exact sub_eq_zero.mp hzero

theorem second_equality (α s F D P : ℝ) (ha : 0 < α) (hs : 0 < s)
    (hF : 0 < F) (hD : 0 < D) :
    let base := (α / (1 + α ^ 2)) * (F / (s * D))
    base ≤ floorValue α s F D P ∧
      (floorValue α s F D P = base ↔ s * P = F / (1 + α ^ 2)) := by
  have hc : 0 < (1 + α ^ 2) / (α * s * F * D) := by positivity
  simp only [floorValue, le_add_iff_nonneg_right, add_eq_left, mul_eq_zero,
    hc.ne', false_or, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨mul_nonneg hc.le (sq_nonneg _), trivial⟩

end MicromagneticDynamicsLaw
