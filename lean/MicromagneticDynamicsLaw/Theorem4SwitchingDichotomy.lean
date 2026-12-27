-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.4 — Algebraic Core of 3D Axial-vs-Precessional Switching Dichotomy & Speed Limit
-/

namespace MicromagneticDynamicsLaw.Theorem4

/-- Instantaneous `U(1)` Bessel + Jensen switching dissipation floor (Theorem 1.4). -/
theorem instantaneous_u1_switching_bessel_jensen
    (α s V M Mdot τφ W Dt : ℝ)
    (hα : 0 < α) (hV : 0 < V) (hM : 0 < 1 - M ^ 2)
    (hW_pos : 0 < W) (hjensen : W ≤ V * (1 - M ^ 2))
    (hbessel : (V * Mdot) ^ 2 + (V * Mdot - τφ / s) ^ 2 / α ^ 2 ≤ W * Dt) :
    V * Mdot ^ 2 / (1 - M ^ 2) +
      (1 / α ^ 2) * ((V * Mdot - τφ / s) ^ 2 / (V * (1 - M ^ 2))) ≤ Dt := by
  have hDt_nonneg : 0 ≤ Dt := by
    have h0 : 0 ≤ (V * Mdot) ^ 2 + (V * Mdot - τφ / s) ^ 2 / α ^ 2 := by positivity
    nlinarith
  have h1 : (V * Mdot) ^ 2 + (V * Mdot - τφ / s) ^ 2 / α ^ 2 ≤ V * (1 - M ^ 2) * Dt := by
    have hmul : W * Dt ≤ V * (1 - M ^ 2) * Dt := mul_le_mul_of_nonneg_right hjensen hDt_nonneg
    linarith
  have hden : 0 < V * (1 - M ^ 2) := mul_pos hV hM
  have hlhs :
      V * Mdot ^ 2 / (1 - M ^ 2) +
        (1 / α ^ 2) * ((V * Mdot - τφ / s) ^ 2 / (V * (1 - M ^ 2))) =
      ((V * Mdot) ^ 2 + (V * Mdot - τφ / s) ^ 2 / α ^ 2) / (V * (1 - M ^ 2)) := by
    field_simp [ne_of_gt hα, ne_of_gt hV, ne_of_gt hM]
  rw [hlhs, div_le_iff₀ hden]
  linarith

/-- Exact 3D `U(1)`-invariant axial pulse-energy floor (Theorem 1.4(b)). -/
theorem u1_symmetric_axial_pulse_energy_floor
    (α γe μ₀ Ms V T ΔΘ Ikin Iwork Ifield : ℝ)
    (hα : 0 < α) (hγ : 0 < γe) (_hμ₀ : 0 < μ₀) (hMs : 0 < Ms) (hV : 0 < V)
    (_hT : 0 < T) (hIkin_pos : 0 < Ikin) (_hIfield_nn : 0 ≤ Ifield)
    (henergy : ((1 + α ^ 2) / α) * (Ms / γe) * V * Ikin ≤ μ₀ * Ms * V * Iwork)
    (hcs : Iwork ^ 2 ≤ Ifield * Ikin)
    (htime_cs : ΔΘ ^ 2 / T ≤ Ikin) :
    μ₀ ^ 2 * Ifield ≥ ((1 + α ^ 2) / (α * γe)) ^ 2 * (ΔΘ ^ 2 / T) := by
  have h1 : ((1 + α ^ 2) / (α * γe)) * Ikin ≤ μ₀ * Iwork := by
    have hrew : ((1 + α ^ 2) / α) * (Ms / γe) * V * Ikin =
        (Ms * V) * (((1 + α ^ 2) / (α * γe)) * Ikin) := by ring
    have hrew2 : μ₀ * Ms * V * Iwork = (Ms * V) * (μ₀ * Iwork) := by ring
    have hMsV : 0 < Ms * V := mul_pos hMs hV
    nlinarith
  have h1_nn : 0 ≤ ((1 + α ^ 2) / (α * γe)) * Ikin := by positivity
  have hsq : (((1 + α ^ 2) / (α * γe)) * Ikin) ^ 2 ≤ (μ₀ * Iwork) ^ 2 :=
    pow_le_pow_left₀ h1_nn h1 2
  have hcs2 : (μ₀ * Iwork) ^ 2 ≤ μ₀ ^ 2 * Ifield * Ikin := by
    have : (μ₀ * Iwork) ^ 2 = μ₀ ^ 2 * Iwork ^ 2 := by ring
    nlinarith [sq_nonneg μ₀]
  have hcancel : ((1 + α ^ 2) / (α * γe)) ^ 2 * Ikin ≤ μ₀ ^ 2 * Ifield := by
    have hpow : (((1 + α ^ 2) / (α * γe)) * Ikin) ^ 2 =
        (((1 + α ^ 2) / (α * γe)) ^ 2 * Ikin) * Ikin := by ring
    nlinarith
  have hfin : ((1 + α ^ 2) / (α * γe)) ^ 2 * (ΔΘ ^ 2 / T) ≤
      ((1 + α ^ 2) / (α * γe)) ^ 2 * Ikin :=
    mul_le_mul_of_nonneg_left htime_cs (by positivity)
  linarith

/-- RMS axial field–time impulse floor `(μ₀ H_z)_rms · T ≥ ((1 + α^2)/(α γe)) ΔΘ` (Theorem 1.4(b)). -/
theorem axial_rms_impulse_floor
    (α γe T ΔΘ Iunw : ℝ)
    (hα : 0 < α) (hγ : 0 < γe) (hT : 0 < T) (hΔΘ : 0 ≤ ΔΘ)
    (hbound : ((1 + α ^ 2) / (α * γe)) ^ 2 * (ΔΘ ^ 2 / T) ≤ Iunw) :
    Real.sqrt (T * Iunw) ≥ ((1 + α ^ 2) / (α * γe)) * ΔΘ := by
  have hIunw_nn : 0 ≤ Iunw := le_trans (by positivity) hbound
  rw [ge_iff_le, Real.le_sqrt (by positivity) (mul_nonneg (le_of_lt hT) hIunw_nn)]
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hT)
  have hsimp : T * (((1 + α ^ 2) / (α * γe)) ^ 2 * (ΔΘ ^ 2 / T)) =
      (((1 + α ^ 2) / (α * γe)) * ΔΘ) ^ 2 := by
    field_simp [ne_of_gt hT]
  linarith

/-- Strict three-tier 3D switching RMS-impulse floor hierarchy & exact floor ratios (Theorem 1.4(c)). -/
theorem three_tier_switching_hierarchy (α γe ΔΘ : ℝ)
    (hα : 0 < α) (hγ : 0 < γe) (hΔΘ : 0 < ΔΘ) :
    (α / γe) * ΔΘ < (Real.sqrt (1 + α ^ 2) / γe) * ΔΘ ∧
    (Real.sqrt (1 + α ^ 2) / γe) * ΔΘ < ((1 + α ^ 2) / (α * γe)) * ΔΘ ∧
    ((Real.sqrt (1 + α ^ 2) / γe) * ΔΘ) / (((1 + α ^ 2) / (α * γe)) * ΔΘ) =
      α / Real.sqrt (1 + α ^ 2) ∧
    ((α / γe) * ΔΘ) / (((1 + α ^ 2) / (α * γe)) * ΔΘ) =
      α ^ 2 / (1 + α ^ 2) := by
  have h1a : 0 < 1 + α ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + α ^ 2) := Real.sqrt_pos.mpr h1a
  have hα_lt_sq : α < Real.sqrt (1 + α ^ 2) := by
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq (le_of_lt hα)).symm
      _ < Real.sqrt (1 + α ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith)
  have hsq_lt : Real.sqrt (1 + α ^ 2) < (1 + α ^ 2) / α := by
    rw [lt_div_iff₀ hα]
    calc Real.sqrt (1 + α ^ 2) * α
        < Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + α ^ 2) :=
          mul_lt_mul_of_pos_left hα_lt_sq hsq_pos
      _ = 1 + α ^ 2 := Real.mul_self_sqrt (le_of_lt h1a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : α / γe < Real.sqrt (1 + α ^ 2) / γe := div_lt_div_of_pos_right hα_lt_sq hγ
    exact mul_lt_mul_of_pos_right h1 hΔΘ
  · have h2 : Real.sqrt (1 + α ^ 2) / γe < (1 + α ^ 2) / (α * γe) := by
      rw [div_lt_div_iff₀ hγ (by positivity)]
      have h3 := mul_lt_mul_of_pos_left hsq_lt (mul_pos hα hγ)
      have hl : α * γe * Real.sqrt (1 + α ^ 2) = Real.sqrt (1 + α ^ 2) * (α * γe) := by ring
      have hr : α * γe * ((1 + α ^ 2) / α) = (1 + α ^ 2) * γe := by
        field_simp [ne_of_gt hα]
      linarith
    exact mul_lt_mul_of_pos_right h2 hΔΘ
  · have hsq_sq : Real.sqrt (1 + α ^ 2) * Real.sqrt (1 + α ^ 2) = 1 + α ^ 2 :=
      Real.mul_self_sqrt (le_of_lt h1a)
    field_simp [ne_of_gt hα, ne_of_gt hγ, ne_of_gt hΔΘ, ne_of_gt h1a, ne_of_gt hsq_pos]
    nlinarith
  · field_simp [ne_of_gt hα, ne_of_gt hγ, ne_of_gt hΔΘ, ne_of_gt h1a]

/-- General arbitrary-3D-vector-drive MAMR floor (Theorem 1.4(c)(ii)). -/
theorem mamr_vector_drive_floor
    (α γe V T d Dtot IB : ℝ)
    (hα : 0 < α) (hγ : 0 < γe) (hV : 0 < V) (_hT : 0 < T) (hDtot : 0 < Dtot)
    (henergy_cs : (α / γe) * Dtot ≤ Real.sqrt (V * IB * Dtot))
    (hgeo : V * d ^ 2 / T ≤ Dtot) :
    IB ≥ (α / γe) ^ 2 * (d ^ 2 / T) := by
  have hl_nn : 0 ≤ (α / γe) * Dtot := by positivity
  have hsq := pow_le_pow_left₀ hl_nn henergy_cs 2
  have hIB_nn : 0 ≤ V * IB * Dtot := by
    by_contra hneg
    push Not at hneg
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hneg)] at henergy_cs
    linarith [mul_pos (div_pos hα hγ) hDtot]
  rw [Real.sq_sqrt hIB_nn] at hsq
  have hcancel : (α / γe) ^ 2 * Dtot ≤ V * IB := by
    have hpow : ((α / γe) * Dtot) ^ 2 = ((α / γe) ^ 2 * Dtot) * Dtot := by ring
    nlinarith
  have hfin : (α / γe) ^ 2 * (V * d ^ 2 / T) ≤ (α / γe) ^ 2 * Dtot :=
    mul_le_mul_of_nonneg_left hgeo (by positivity)
  have hrew : (α / γe) ^ 2 * (V * d ^ 2 / T) = V * ((α / γe) ^ 2 * (d ^ 2 / T)) := by ring
  nlinarith

/-- Axisymmetric macrospin pointwise complete-the-square identity (Theorem 1.4(c); Sun & Wang 2006, Eq. (5)):
    for any axisymmetric internal field `h(θ) = -e'(θ)/(μ₀ M_s)` and `u = sin θ · φ̇`,
    `γ₀^2 |H_a^⊥|^2 = (1 + α^2)(u + γ₀ h / (1 + α^2))^2 + (1 + α^2)(θ̇ - α γ₀ h / (1 + α^2))^2
                     ≥ (1 + α^2) θ̇^2 - 2 α γ₀ h θ̇`. -/
theorem axisymmetric_macrospin_complete_square
    (α γ₀ θdot u h : ℝ) :
    (α * θdot - u - γ₀ * h) ^ 2 + (θdot + α * u) ^ 2 =
      (1 + α ^ 2) * (u + γ₀ * h / (1 + α ^ 2)) ^ 2 +
      (1 + α ^ 2) * (θdot - α * γ₀ * h / (1 + α ^ 2)) ^ 2 ∧
    (α * θdot - u - γ₀ * h) ^ 2 + (θdot + α * u) ^ 2 ≥
      (1 + α ^ 2) * θdot ^ 2 - 2 * α * γ₀ * h * θdot := by
  have h1a : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have hid :
      (α * θdot - u - γ₀ * h) ^ 2 + (θdot + α * u) ^ 2 =
        (1 + α ^ 2) * (u + γ₀ * h / (1 + α ^ 2)) ^ 2 +
        (1 + α ^ 2) * (θdot - α * γ₀ * h / (1 + α ^ 2)) ^ 2 := by
    field_simp [h1a]
    ring
  refine ⟨hid, ?_⟩
  have h1a_pos : (0 : ℝ) < 1 + α ^ 2 := by positivity
  have hsq1 : 0 ≤ (1 + α ^ 2) * (u + γ₀ * h / (1 + α ^ 2)) ^ 2 := by positivity
  have hsq2 :
      (1 + α ^ 2) * (θdot - α * γ₀ * h / (1 + α ^ 2)) ^ 2 =
        (1 + α ^ 2) * θdot ^ 2 - 2 * α * γ₀ * h * θdot +
        (α * γ₀ * h) ^ 2 / (1 + α ^ 2) := by
    field_simp [h1a]
    ring
  have hrem : 0 ≤ (α * γ₀ * h) ^ 2 / (1 + α ^ 2) := by positivity
  linarith

/-- Axisymmetric macrospin RMS impulse floor `(μ₀ H_a)_rms · T ≥ (√(1 + α^2) / γ_e) ΔΘ` for ANY
    axisymmetric internal energy `e(θ)` with `ΔE_int ≥ 0` (Theorem 1.4(c)). -/
theorem axisymmetric_macrospin_rms_floor
    (α γe T ΔΘ I_B I_th dE_term : ℝ)
    (hα : 0 < α) (hγ : 0 < γe) (hT : 0 < T) (hΔΘ : 0 ≤ ΔΘ)
    (hdE : 0 ≤ dE_term)
    (hint : γe ^ 2 * I_B ≥ (1 + α ^ 2) * I_th + dE_term)
    (hcs : ΔΘ ^ 2 / T ≤ I_th) :
    Real.sqrt (T * I_B) ≥ (Real.sqrt (1 + α ^ 2) / γe) * ΔΘ := by
  have h1a : 0 < 1 + α ^ 2 := by positivity
  have hI_th_nn : 0 ≤ I_th := le_trans (by positivity) hcs
  have hIB_ge : ((1 + α ^ 2) / γe ^ 2) * (ΔΘ ^ 2 / T) ≤ I_B := by
    have hmul : (1 + α ^ 2) * (ΔΘ ^ 2 / T) ≤ (1 + α ^ 2) * I_th :=
      mul_le_mul_of_nonneg_left hcs (le_of_lt h1a)
    have h1 : (1 + α ^ 2) * (ΔΘ ^ 2 / T) ≤ γe ^ 2 * I_B := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hγ)]
    linarith
  have hIB_nn : 0 ≤ I_B := le_trans (by positivity) hIB_ge
  rw [ge_iff_le, Real.le_sqrt (by positivity) (mul_nonneg (le_of_lt hT) hIB_nn)]
  have hmulT := mul_le_mul_of_nonneg_left hIB_ge (le_of_lt hT)
  have hsq_rhs :
      ((Real.sqrt (1 + α ^ 2) / γe) * ΔΘ) ^ 2 =
        T * (((1 + α ^ 2) / γe ^ 2) * (ΔΘ ^ 2 / T)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1a)]
    field_simp [ne_of_gt hT, ne_of_gt hγ]
  linarith

/-- Pointwise 3D vector-drive square expansion in `T_m S^2` (Theorem 1.4(c)(iii)):
    for `p = (p₁, p₂)`, `J p = (-p₂, p₁)`, `h = (h₁, h₂)`, and `γ₀ H_a^⊥ = (J p - h) + α p`,
    `|J p - h + α p|^2 = |J p - h|^2 + α^2 |p|^2 - 2 α (h · p)`. -/
theorem spin_u1_3d_vector_drive_square_expansion (α p₁ p₂ h₁ h₂ : ℝ) :
    (-p₂ - h₁ + α * p₁) ^ 2 + (p₁ - h₂ + α * p₂) ^ 2 =
      ((-p₂ - h₁) ^ 2 + (p₁ - h₂) ^ 2) + α ^ 2 * (p₁ ^ 2 + p₂ ^ 2) -
        2 * α * (h₁ * p₁ + h₂ * p₂) := by
  ring

/-- Integrated 3D inhomogeneous spin-`U(1)` vector-drive middle-tier RMS floor (Theorem 1.4(c)(iii)):
    for ANY 3D bounded magnet with spin-`U(1)`-invariant `E_int` (`ΔE_int ≥ 0`) and arbitrary space-time vector drive,
    `(μ₀ H_a)_rms · T ≥ (√(1 + α^2) / γ_e) ΔΘ`. -/
theorem spin_u1_3d_vector_drive_rms_floor
    (α γe V T ΔΘ I_B I_prec I_diss I_kin dE_term : ℝ)
    (hα : 0 < α) (hγ : 0 < γe) (hV : 0 < V) (hT : 0 < T) (hΔΘ : 0 ≤ ΔΘ)
    (hdE : 0 ≤ dE_term)
    (hsq : γe ^ 2 * V * I_B ≥ I_prec + α ^ 2 * I_diss + dE_term)
    (hprec : V * I_kin ≤ I_prec)
    (hdiss : V * I_kin ≤ I_diss)
    (hcs : ΔΘ ^ 2 / T ≤ I_kin) :
    Real.sqrt (T * I_B) ≥ (Real.sqrt (1 + α ^ 2) / γe) * ΔΘ := by
  have h1a : 0 < 1 + α ^ 2 := by positivity
  have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
  have hcomb : V * ((1 + α ^ 2) * I_kin) ≤ γe ^ 2 * V * I_B := by
    have hmul_diss : α ^ 2 * (V * I_kin) ≤ α ^ 2 * I_diss :=
      mul_le_mul_of_nonneg_left hdiss hα2
    nlinarith
  have hcancel : (1 + α ^ 2) * I_kin ≤ γe ^ 2 * I_B := by
    have hrew : γe ^ 2 * V * I_B = V * (γe ^ 2 * I_B) := by ring
    rw [hrew] at hcomb
    exact le_of_mul_le_mul_left hcomb hV
  have hIB_ge : ((1 + α ^ 2) / γe ^ 2) * (ΔΘ ^ 2 / T) ≤ I_B := by
    have hmul : (1 + α ^ 2) * (ΔΘ ^ 2 / T) ≤ (1 + α ^ 2) * I_kin :=
      mul_le_mul_of_nonneg_left hcs (le_of_lt h1a)
    have h1 : (1 + α ^ 2) * (ΔΘ ^ 2 / T) ≤ γe ^ 2 * I_B := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hγ)]
    linarith
  have hIB_nn : 0 ≤ I_B := le_trans (by positivity) hIB_ge
  rw [ge_iff_le, Real.le_sqrt (by positivity) (mul_nonneg (le_of_lt hT) hIB_nn)]
  have hmulT := mul_le_mul_of_nonneg_left hIB_ge (le_of_lt hT)
  have hsq_rhs :
      ((Real.sqrt (1 + α ^ 2) / γe) * ΔΘ) ^ 2 =
        T * (((1 + α ^ 2) / γe ^ 2) * (ΔΘ ^ 2 / T)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1a)]
    field_simp [ne_of_gt hT, ne_of_gt hγ]
  linarith

end MicromagneticDynamicsLaw.Theorem4
