-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.2 — Algebraic Core of All-Field Quadratic Velocity Ceiling & Modica–Mortola Compatibility
-/

namespace MicromagneticDynamicsLaw.Theorem2

/-- Equivalence of the all-field quadratic velocity inequality (Theorem 1.2(a)). -/
theorem all_field_quadratic_equivalence (α v vtau v₀ : ℝ) (hα : 0 < α) :
    v ^ 2 + (v - vtau) ^ 2 / α ^ 2 ≤ (v₀ / α) * v ↔
      (1 + α ^ 2) * v ^ 2 - (2 * vtau + α * v₀) * v + vtau ^ 2 ≤ 0 := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hα2)
    have hl : α ^ 2 * (v ^ 2 + (v - vtau) ^ 2 / α ^ 2) =
        (1 + α ^ 2) * v ^ 2 - 2 * vtau * v + vtau ^ 2 := by
      field_simp [ne_of_gt hα]
      ring
    have hr : α ^ 2 * ((v₀ / α) * v) = α * v₀ * v := by
      field_simp [ne_of_gt hα]
    linarith
  · intro h
    have h1 : α ^ 2 * (v ^ 2 + (v - vtau) ^ 2 / α ^ 2) ≤ α ^ 2 * ((v₀ / α) * v) := by
      have hl : α ^ 2 * (v ^ 2 + (v - vtau) ^ 2 / α ^ 2) =
          (1 + α ^ 2) * v ^ 2 - 2 * vtau * v + vtau ^ 2 := by
        field_simp [ne_of_gt hα]
        ring
      have hr : α ^ 2 * ((v₀ / α) * v) = α * v₀ * v := by
        field_simp [ne_of_gt hα]
      linarith
    exact le_of_mul_le_mul_left h1 hα2

/-- Finite-time all-field quadratic velocity inequality equivalence & nonnegative-energy reduction
    (Theorem 1.2(a)). -/
theorem finite_time_quadratic_equivalence (α vT vtauT v0T dE Fz T : ℝ)
    (hα : 0 < α) (hFz : 0 < Fz) (hT : 0 < T) :
    (vT ^ 2 + (vT - vtauT) ^ 2 / α ^ 2 ≤ (v0T / α) * (vT - dE / (Fz * T)) ↔
      (1 + α ^ 2) * vT ^ 2 - 2 * vtauT * vT + vtauT ^ 2 ≤
        α * v0T * (vT - dE / (Fz * T))) ∧
    (0 ≤ v0T → 0 ≤ dE →
      vT ^ 2 + (vT - vtauT) ^ 2 / α ^ 2 ≤ (v0T / α) * (vT - dE / (Fz * T)) →
      (1 + α ^ 2) * vT ^ 2 - (2 * vtauT + α * v0T) * vT + vtauT ^ 2 ≤ 0) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hl : α ^ 2 * (vT ^ 2 + (vT - vtauT) ^ 2 / α ^ 2) =
      (1 + α ^ 2) * vT ^ 2 - 2 * vtauT * vT + vtauT ^ 2 := by
    field_simp [ne_of_gt hα]
    ring
  have hr : α ^ 2 * ((v0T / α) * (vT - dE / (Fz * T))) =
      α * v0T * (vT - dE / (Fz * T)) := by
    field_simp [ne_of_gt hα]
  have hequiv :
      vT ^ 2 + (vT - vtauT) ^ 2 / α ^ 2 ≤ (v0T / α) * (vT - dE / (Fz * T)) ↔
      (1 + α ^ 2) * vT ^ 2 - 2 * vtauT * vT + vtauT ^ 2 ≤
        α * v0T * (vT - dE / (Fz * T)) := by
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hα2)
      linarith
    · intro h
      have h1 : α ^ 2 * (vT ^ 2 + (vT - vtauT) ^ 2 / α ^ 2) ≤
          α ^ 2 * ((v0T / α) * (vT - dE / (Fz * T))) := by linarith
      exact le_of_mul_le_mul_left h1 hα2
  refine ⟨hequiv, ?_⟩
  intro hv0 hdE hft
  have h1 := hequiv.mp hft
  have hdef : 0 ≤ dE / (Fz * T) := div_nonneg hdE (mul_nonneg (le_of_lt hFz) (le_of_lt hT))
  have hdrop : α * v0T * (vT - dE / (Fz * T)) ≤ α * v0T * vT := by
    have hcoeff : 0 ≤ α * v0T := mul_nonneg (le_of_lt hα) hv0
    nlinarith
  linarith

/-- Below-Walker universal ceiling `v ≤ v₀ / α` with `0 ≤ v₀` (holds for ALL `vtau`, saturated at `vtau = v = v₀ / α`). -/
theorem below_walker_velocity_ceiling_nonneg (α v vtau v₀ : ℝ)
    (hα : 0 < α) (hv : 0 ≤ v) (hv₀ : 0 ≤ v₀)
    (hq : (1 + α ^ 2) * v ^ 2 - (2 * vtau + α * v₀) * v + vtau ^ 2 ≤ 0) :
    v ≤ v₀ / α := by
  have hrew : (1 + α ^ 2) * v ^ 2 - (2 * vtau + α * v₀) * v + vtau ^ 2 =
      (vtau - v) ^ 2 + α ^ 2 * v ^ 2 - α * v₀ * v := by ring
  have hsq : 0 ≤ (vtau - v) ^ 2 := sq_nonneg (vtau - v)
  by_cases hv0 : v = 0
  · rw [hv0]; positivity
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hαv_pos : 0 < α * v := mul_pos hα hv_pos
    have h3 : α * v ≤ v₀ := by nlinarith
    rw [le_div_iff₀ hα]
    linarith

/-- Exact `U(1)`-symmetric precessional ceiling (`vtau = 0` ⇒ `v ≤ α / (1 + α^2) * v₀`). -/
theorem u1_symmetric_precessional_ceiling (α v v₀ : ℝ)
    (hα : 0 < α) (hv : 0 ≤ v) (hv₀ : 0 ≤ v₀)
    (hq : (1 + α ^ 2) * v ^ 2 - (α * v₀) * v ≤ 0) :
    v ≤ (α / (1 + α ^ 2)) * v₀ := by
  have h1a : 0 < 1 + α ^ 2 := by positivity
  by_cases hv0 : v = 0
  · rw [hv0]; positivity
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have h1 : (1 + α ^ 2) * v ≤ α * v₀ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
    linarith

/-- Above-Walker closed-form square-root envelope (Theorem 1.2(a), `v₀ > α v_max`). -/
theorem above_walker_envelope_ceiling (α v vtau v₀ vmax : ℝ)
    (hα : 0 < α) (_hv : 0 ≤ v) (hvmax : 0 ≤ vmax)
    (habove : α * vmax < v₀) (hcap : |vtau| ≤ vmax)
    (hq : (1 + α ^ 2) * v ^ 2 - (2 * vtau + α * v₀) * v + vtau ^ 2 ≤ 0) :
    v ≤ (2 * vmax + α * v₀ +
          Real.sqrt (α ^ 2 * v₀ ^ 2 + 4 * α * v₀ * vmax - 4 * α ^ 2 * vmax ^ 2)) /
        (2 * (1 + α ^ 2)) := by
  have hdisc_ge : (α ^ 2 * vmax) ^ 2 ≤ α ^ 2 * v₀ ^ 2 + 4 * α * v₀ * vmax - 4 * α ^ 2 * vmax ^ 2 := by
    have hdiff : v₀ - α * vmax > 0 := sub_pos.mpr habove
    have hsum : v₀ + α * vmax ≥ 0 := by nlinarith
    have hterm1 : 0 ≤ α ^ 2 * (v₀ - α * vmax) * (v₀ + α * vmax) := by positivity
    have hterm2 : 0 ≤ 4 * α * vmax * (v₀ - α * vmax) := by positivity
    have hid :
        (α ^ 2 * v₀ ^ 2 + 4 * α * v₀ * vmax - 4 * α ^ 2 * vmax ^ 2) - (α ^ 2 * vmax) ^ 2 =
        α ^ 2 * (v₀ - α * vmax) * (v₀ + α * vmax) + 4 * α * vmax * (v₀ - α * vmax) := by ring
    linarith
  have hdisc_pos : 0 ≤ α ^ 2 * v₀ ^ 2 + 4 * α * v₀ * vmax - 4 * α ^ 2 * vmax ^ 2 := by
    linarith [sq_nonneg (α ^ 2 * vmax)]
  have h1a : 0 < 1 + α ^ 2 := by positivity
  by_cases hv_le : v ≤ vmax
  · -- Even if v ≤ vmax, vmax ≤ the upper root!
    have hroot_ge : vmax ≤ (2 * vmax + α * v₀ +
        Real.sqrt (α ^ 2 * v₀ ^ 2 + 4 * α * v₀ * vmax - 4 * α ^ 2 * vmax ^ 2)) /
        (2 * (1 + α ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt (α ^ 2 * v₀ ^ 2 + 4 * α * v₀ * vmax - 4 * α ^ 2 * vmax ^ 2) ≥
          α ^ 2 * vmax := by
        rw [ge_iff_le, Real.le_sqrt (by positivity) hdisc_pos]
        exact hdisc_ge
      nlinarith
    linarith
  · push Not at hv_le
    -- Since v > vmax ≥ vtau, (vmax - v)^2 ≤ (vtau - v)^2, so Q(v, vmax) ≤ Q(v, vtau) ≤ 0!
    have hvtau_le : vtau ≤ vmax := (abs_le.mp hcap).2
    have hq_max : (1 + α ^ 2) * v ^ 2 - (2 * vmax + α * v₀) * v + vmax ^ 2 ≤ 0 := by
      have hdiff :
          ((1 + α ^ 2) * v ^ 2 - (2 * vtau + α * v₀) * v + vtau ^ 2) -
          ((1 + α ^ 2) * v ^ 2 - (2 * vmax + α * v₀) * v + vmax ^ 2) =
          (vmax - vtau) * (2 * v - vmax - vtau) := by ring
      have hge0 : 0 ≤ (vmax - vtau) * (2 * v - vmax - vtau) := by nlinarith
      linarith
    set D := α ^ 2 * v₀ ^ 2 + 4 * α * v₀ * vmax - 4 * α ^ 2 * vmax ^ 2
    have hcomp :
        (2 * (1 + α ^ 2) * v - (2 * vmax + α * v₀)) ^ 2 ≤ D := by
      have hid :
          (2 * (1 + α ^ 2) * v - (2 * vmax + α * v₀)) ^ 2 - D =
          4 * (1 + α ^ 2) * ((1 + α ^ 2) * v ^ 2 - (2 * vmax + α * v₀) * v + vmax ^ 2) := by
        dsimp only [D]; ring
      nlinarith
    have hle_sqrt : 2 * (1 + α ^ 2) * v - (2 * vmax + α * v₀) ≤ Real.sqrt D := by
      calc 2 * (1 + α ^ 2) * v - (2 * vmax + α * v₀)
          ≤ |2 * (1 + α ^ 2) * v - (2 * vmax + α * v₀)| := le_abs_self _
        _ = Real.sqrt ((2 * (1 + α ^ 2) * v - (2 * vmax + α * v₀)) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hcomp
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Continuity of the piecewise all-field envelope at the Walker threshold `v₀ = α vmax`. -/
theorem envelope_continuous_at_walker (α vmax : ℝ) (hα : 0 < α) (hvmax : 0 ≤ vmax) :
    (2 * vmax + α * (α * vmax) +
      Real.sqrt (α ^ 2 * (α * vmax) ^ 2 + 4 * α * (α * vmax) * vmax - 4 * α ^ 2 * vmax ^ 2)) /
      (2 * (1 + α ^ 2)) = vmax := by
  have hrad : α ^ 2 * (α * vmax) ^ 2 + 4 * α * (α * vmax) * vmax - 4 * α ^ 2 * vmax ^ 2 =
      (α ^ 2 * vmax) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  have h1a : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [h1a]
  ring

/-- Modica–Mortola two-sided bracket compatibility uniting Theorems 1.1 and 1.2 (Theorem 1.2(e)). -/
theorem modica_mortola_two_sided_bracket (α s Fz S Dx W : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hFz : 0 < Fz) (hS : 0 < S) (hDx : 0 < Dx)
    (hmm : Dx * (S * W) ≥ 4 * S ^ 2) :
    Fz / (α * s * Dx) ≤ Fz * W / (4 * S * α * s) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmm' : 4 * S ≤ Dx * W := by nlinarith
  have hpos : 0 < Fz * α * s := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmm' (le_of_lt hpos)
  linarith

end MicromagneticDynamicsLaw.Theorem2
