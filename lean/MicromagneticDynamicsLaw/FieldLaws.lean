-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Mobility

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : Spin μ}

namespace Axis

variable (a : Axis q)

/-- The axial field contributes no azimuthal torque. The three tests give
respectively translation, power and azimuthal balance. H is μ₀ Mₛ H_z. -/
theorem tests (x p g : Field μ) (α s S H : ℝ) (hS : 0 < S)
    (h : q.Force p 0 g 0 (H • a.axial) 0 α 0 s)
    (htrans : ⟪g, x⟫ = 0) (hj : ⟪a.axial, x⟫ = -(2 * S)) :
    s * ⟪q.turn x, p⟫ + α * s * (-⟪x, p⟫) = 2 * S * H ∧
    ⟪g, p⟫ + α * s * ‖p‖ ^ 2 = 2 * S * H * a.velocity S p ∧
    2 * S * s * a.velocity S p = ⟪g, a.rot⟫ + α * s * ⟪a.rot, p⟫ := by
  obtain ⟨h1, h2⟩ := q.wall_tests x p g 0 (H • a.axial) 0 α 0 s 0 (by simpa using h) htrans
  have h3 := q.test p 0 g 0 (H • a.axial) 0 a.rot α 0 s h
  have hrot : ⟪a.axial, a.rot⟫ = 0 := (real_inner_comm _ _).trans (q.orth _)
  have hsk : ⟪q.turn p, a.rot⟫ = -⟪a.axial, p⟫ := q.skew _ _
  simp only [Spin.turn_zero, real_inner_smul_left, inner_zero_left, hj, hrot, hsk,
    real_inner_comm a.rot p, ← a.velocity_formula S hS p] at h1 h2 h3
  exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩

/-- Pure field, including a possible defect in the energy inequality.
The shift δ measures the energy change divided by force and elapsed time. -/
theorem quadratic (p : Field μ) (α s S H δ τ : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hS : 0 < S)
    (hrot : 2 * S * s * a.velocity S p = τ + α * s * ⟪a.rot, p⟫)
    (hd : α * s * ‖p‖ ^ 2 ≤ 2 * S * H * (a.velocity S p - δ)) :
    let v := a.velocity S p
    let vτ := τ / (2 * S * s)
    let v₀ := H * a.width S / (2 * s)
    v ^ 2 + (v - vτ) ^ 2 / α ^ 2 ≤ (v₀ / α) * (v - δ) := by
  dsimp only
  have hw : 0 ≤ a.width S := by unfold width; positivity
  have hp := q.bessel a.rot p a.tangent_rot
  change ⟪a.rot, p⟫ ^ 2 + ⟪a.axial, p⟫ ^ 2 ≤ ‖a.rot‖ ^ 2 * ‖p‖ ^ 2 at hp
  rw [← a.velocity_formula S hS p, ← a.width_formula S hS] at hp
  have hτ : a.velocity S p - τ / (2 * S * s) = α * ⟪a.rot, p⟫ / (2 * S) := by
    field_simp
    linarith
  rw [hτ]
  have hu := mul_le_mul_of_nonneg_left hp (mul_pos hα hs).le
  have hv := mul_le_mul_of_nonneg_left hd (mul_nonneg hS.le hw)
  field_simp
  linarith only [hu, hv]

/-- Pure-field mobility and torque inequalities on the same finite window.
The quantities g and H are the internal first variation and the axial load.
The jump and vanishing translation pairing are stated separately. -/
theorem field_laws (x p g : Field μ) (α s S H : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hS : 0 < S) (hH : 0 < H)
    (ht : q.Tangent x) (h : q.Force p 0 g 0 (H • a.axial) 0 α 0 s)
    (htrans : ⟪g, x⟫ = 0) (hj : ⟪a.axial, x⟫ = -(2 * S)) :
    let v := a.velocity S p
    let F := 2 * S * H
    let δ := ⟪g, p⟫ / F
    let vτ := ⟪g, a.rot⟫ / (2 * S * s)
    let v₀ := H * a.width S / (2 * s)
    floorValue α s F (‖x‖ ^ 2) ⟪q.turn x, p⟫ ≤ v - δ ∧
      (v - δ = floorValue α s F (‖x‖ ^ 2) ⟪q.turn x, p⟫ ↔
        ∃ l b : ℝ, ∀ᵐ r ∂μ, p r = (-l) • x r + b • J (q.m r) (x r)) ∧
      v ^ 2 + (v - vτ) ^ 2 / α ^ 2 ≤ (v₀ / α) * (v - δ) := by
  dsimp only
  have hx : x ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at hj
    linarith
  obtain ⟨h1,h2,h3⟩ := a.tests x p g α s S H hS h htrans hj
  have hF : 0 < 2 * S * H := by positivity
  have hd : α * s * ‖p‖ ^ 2 = 2 * S * H * (a.velocity S p - ⟪g, p⟫ / (2 * S * H)) := by
    rw [mul_sub, mul_div_cancel₀ _ hF.ne']
    linarith
  obtain ⟨hl,he⟩ := mobility x p _ _ _ _ hα hs hF hx ht h1 hd.le
  have hdef : defect α s (2*S*H) (a.velocity S p - ⟪g,p⟫ / (2*S*H)) (‖p‖ ^ 2) = 0 := by
    rw [defect, div_mul_eq_mul_div, hd, mul_div_cancel_left₀ _ hF.ne', sub_self]
  simp only [hdef, true_and] at he
  exact ⟨hl, he, a.quadratic _ _ _ _ _ _ _ hα hs hS h3 hd.le⟩

end Axis

end MicromagneticDynamicsLaw
