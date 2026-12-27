-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.1 — Algebraic Core of 3D Topological-Gyrotropic Mobility & Precessional-Floor Law
-/

namespace MicromagneticDynamicsLaw.Theorem1

/-- Pointwise LLG Pythagorean norm identity in an orthonormal tangent frame `(e_1, e_2)` of `T_m S^2`. -/
theorem llg_pythagorean_norm_identity (α γ₀ H₁ H₂ : ℝ) (hα : 0 < α) :
    let dm₁ := (γ₀ * H₂ + α * γ₀ * H₁) / (1 + α ^ 2)
    let dm₂ := (-γ₀ * H₁ + α * γ₀ * H₂) / (1 + α ^ 2)
    (1 + α ^ 2) * (dm₁ ^ 2 + dm₂ ^ 2) = γ₀ ^ 2 * (H₁ ^ 2 + H₂ ^ 2) := by
  dsimp only
  have hpos : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Pointwise complex-structure identity `(u·w)^2 + ((J u)·w)^2 = |u|^2 |w|^2` on `T_m S^2`. -/
theorem complex_structure_pointwise_identity (u₁ u₂ w₁ w₂ : ℝ) :
    (u₁ * w₁ + u₂ * w₂) ^ 2 + (-u₂ * w₁ + u₁ * w₂) ^ 2 =
      (u₁ ^ 2 + u₂ ^ 2) * (w₁ ^ 2 + w₂ ^ 2) := by
  ring

/-- Unified Force–Dissipation–Topology complete-the-square lower bound (Theorem 1.1(a)). -/
theorem unified_force_dissipation_floor
    (α s Fnet P C Dx Dt : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hDx : 0 < Dx)
    (hnoether : s * P + α * s * C = Fnet)
    (hbessel : C ^ 2 + P ^ 2 ≤ Dx * Dt) :
    α * s * Dt ≥
      (1 / (α * s * Dx)) *
        ((α ^ 2 / (1 + α ^ 2)) * Fnet ^ 2 +
          (1 + α ^ 2) * (s * P - Fnet / (1 + α ^ 2)) ^ 2) := by
  have hC : C = (Fnet - s * P) / (α * s) := by
    field_simp [ne_of_gt hα, ne_of_gt hs]
    linarith
  have h1a : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have hid :
      (α * s / Dx) * (C ^ 2 + P ^ 2) =
        (1 / (α * s * Dx)) *
          ((α ^ 2 / (1 + α ^ 2)) * Fnet ^ 2 +
            (1 + α ^ 2) * (s * P - Fnet / (1 + α ^ 2)) ^ 2) := by
    rw [hC]
    field_simp [ne_of_gt hα, ne_of_gt hs, ne_of_gt hDx, h1a]
    ring
  rw [← hid]
  have hmul : (α * s / Dx) * (C ^ 2 + P ^ 2) ≤ (α * s / Dx) * (Dx * Dt) := by
    apply mul_le_mul_of_nonneg_left hbessel
    positivity
  have hsimp : (α * s / Dx) * (Dx * Dt) = α * s * Dt := by
    field_simp [ne_of_gt hDx]
  linarith

/-- Pure-field mobility floor & two-regime equality test (Theorem 1.1(b)). -/
theorem pure_field_mobility_floor
    (α s Fz P C Dx Dt v : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hFz : 0 < Fz) (hDx : 0 < Dx)
    (hnoether : s * P + α * s * C = Fz)
    (hpower : α * s * Dt = Fz * v)
    (hbessel : C ^ 2 + P ^ 2 ≤ Dx * Dt) :
    v ≥ (α / (1 + α ^ 2)) * (Fz / (s * Dx)) +
      ((1 + α ^ 2) / (α * s * Fz * Dx)) * (s * P - Fz / (1 + α ^ 2)) ^ 2 := by
  have hmain := unified_force_dissipation_floor α s Fz P C Dx Dt hα hs hDx hnoether hbessel
  rw [hpower] at hmain
  have h1a : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have hrhs :
      (1 / (α * s * Dx)) *
        ((α ^ 2 / (1 + α ^ 2)) * Fz ^ 2 +
          (1 + α ^ 2) * (s * P - Fz / (1 + α ^ 2)) ^ 2) =
      Fz * ((α / (1 + α ^ 2)) * (Fz / (s * Dx)) +
        ((1 + α ^ 2) / (α * s * Fz * Dx)) * (s * P - Fz / (1 + α ^ 2)) ^ 2) := by
    field_simp [ne_of_gt hα, ne_of_gt hs, ne_of_gt hFz, ne_of_gt hDx, h1a]
  rw [hrhs] at hmain
  nlinarith

/-- Exact below-Walker (`P = 0`) and high-field (`s P = Fz / (1 + α^2)`) endpoint values of Theorem 1.1(b). -/
theorem pure_field_mobility_endpoints (α s Fz Dx : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hFz : 0 < Fz) (hDx : 0 < Dx) :
    ((α / (1 + α ^ 2)) * (Fz / (s * Dx)) +
      ((1 + α ^ 2) / (α * s * Fz * Dx)) * (s * 0 - Fz / (1 + α ^ 2)) ^ 2 =
      Fz / (α * s * Dx)) ∧
    ((α / (1 + α ^ 2)) * (Fz / (s * Dx)) +
      ((1 + α ^ 2) / (α * s * Fz * Dx)) * (Fz / (1 + α ^ 2) - Fz / (1 + α ^ 2)) ^ 2 =
      (α / (1 + α ^ 2)) * (Fz / (s * Dx))) := by
  have h1a : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  constructor
  · field_simp [ne_of_gt hα, ne_of_gt hs, ne_of_gt hFz, ne_of_gt hDx, h1a]
    ring
  · ring

/-- Pure adiabatic STT (`β = 0`) exact precession-rate ceiling and conditional pinning (Theorem 1.1(c)). -/
theorem adiabatic_stt_precession_ceiling_and_pinning
    (α s ux P C Dx Dt : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hDx : 0 ≤ Dx) (hDt : 0 ≤ Dt)
    (hnoether : s * P + α * s * C = 0)
    (hpower : α * Dt = -ux * P)
    (hbessel : C ^ 2 + P ^ 2 ≤ Dx * Dt) :
    ux * P ≤ 0 ∧ |P| ≤ (α / (1 + α ^ 2)) * |ux| * Dx ∧ (P = 0 → Dt = 0) := by
  have huxP : ux * P ≤ 0 := by nlinarith
  have hC : C = -P / α := by
    have h1 : P + α * C = 0 := by nlinarith
    field_simp [ne_of_gt hα]
    linarith
  have h1a : 0 < 1 + α ^ 2 := by positivity
  have hbound : |P| ≤ (α / (1 + α ^ 2)) * |ux| * Dx := by
    by_cases hP0 : P = 0
    · rw [hP0, abs_zero]
      positivity
    · have hPabs : 0 < |P| := abs_pos.mpr hP0
      have hsq : C ^ 2 + P ^ 2 = ((1 + α ^ 2) / α ^ 2) * P ^ 2 := by
        rw [hC]
        field_simp [ne_of_gt hα]
      have hDt_eq : Dt = (-ux * P) / α := by
        field_simp [ne_of_gt hα]
        linarith
      have hneg : -ux * P = |ux| * |P| := by
        rw [← abs_mul, abs_of_nonpos huxP]
        ring
      have hineq : ((1 + α ^ 2) / α ^ 2) * |P| ^ 2 ≤ Dx * (|ux| * |P| / α) := by
        rw [sq_abs, ← hsq, ← hneg, ← hDt_eq]
        exact hbessel
      have hmul : (1 + α ^ 2) * |P| ^ 2 ≤ α * Dx * |ux| * |P| := by
        have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
        have h1 : ((1 + α ^ 2) / α ^ 2) * |P| ^ 2 * α ^ 2 ≤ Dx * (|ux| * |P| / α) * α ^ 2 :=
          mul_le_mul_of_nonneg_right hineq (le_of_lt hα2)
        have hl : ((1 + α ^ 2) / α ^ 2) * |P| ^ 2 * α ^ 2 = (1 + α ^ 2) * |P| ^ 2 := by
          field_simp [ne_of_gt hα]
        have hr : Dx * (|ux| * |P| / α) * α ^ 2 = α * Dx * |ux| * |P| := by
          field_simp [ne_of_gt hα]
        linarith
      have hdiv : (1 + α ^ 2) * |P| ≤ α * |ux| * Dx := by nlinarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1a]
      nlinarith
  have hpin : P = 0 → Dt = 0 := by
    intro hP0
    rw [hP0, mul_zero] at hpower
    nlinarith
  exact ⟨huxP, hbound, hpin⟩

end MicromagneticDynamicsLaw.Theorem1
