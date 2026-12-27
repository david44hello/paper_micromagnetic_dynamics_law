-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.3 — Algebraic Core of Ansatz-Free 2D/3D Skyrmion Hermitian Gram–Schur & Hall-Angle Laws
-/

namespace MicromagneticDynamicsLaw.Theorem3

/-- Anisotropic Belavin–Polyakov determinant bound `det D ≥ g^2` from `2×2` Hermitian PSD form `G = D + i g ε ⪰ 0`. -/
theorem anisotropic_belavin_polyakov_det (Dxx Dyy Dxy g : ℝ)
    (hpsd : ∀ a₁ b₁ a₂ b₂ : ℝ,
      Dxx * (a₁ ^ 2 + b₁ ^ 2) + Dyy * (a₂ ^ 2 + b₂ ^ 2) +
      2 * Dxy * (a₁ * a₂ + b₁ * b₂) + 2 * g * (a₁ * b₂ - b₁ * a₂) ≥ 0) :
    0 ≤ Dxx ∧ 0 ≤ Dyy ∧ Dxx * Dyy - Dxy ^ 2 ≥ g ^ 2 := by
  have hDxx : 0 ≤ Dxx := by
    have h := hpsd 1 0 0 0
    linarith
  have hDyy : 0 ≤ Dyy := by
    have h := hpsd 0 0 1 0
    linarith
  have hdet : Dxx * Dyy - Dxy ^ 2 ≥ g ^ 2 := by
    by_cases h0 : Dxx = 0
    · -- If Dxx = 0, then Dxy = 0 and g = 0
      have hDxy0 : Dxy = 0 := by
        by_contra hne
        have h := hpsd (-Dyy / Dxy - 1 / Dxy) 0 1 0
        rw [h0] at h
        have hsimp : Dyy * 1 + 2 * Dxy * ((-Dyy / Dxy - 1 / Dxy) * 1 + 0) = -Dyy - 2 := by
          field_simp [hne]; ring
        linarith
      have hg0 : g = 0 := by
        by_contra hne
        have h := hpsd 0 (Dyy / g + 1 / g) 1 0
        rw [h0, hDxy0] at h
        have hsimp : Dyy * 1 + 2 * g * (0 - (Dyy / g + 1 / g) * 1) = -Dyy - 2 := by
          field_simp [hne]; ring
        linarith
      rw [h0, hDxy0, hg0]; norm_num
    · have hDxx_pos : 0 < Dxx := lt_of_le_of_ne hDxx (Ne.symm h0)
      have h := hpsd (-Dxy) g Dxx 0
      have hid :
          Dxx * ((-Dxy) ^ 2 + g ^ 2) + Dyy * (Dxx ^ 2 + 0 ^ 2) +
          2 * Dxy * (-Dxy * Dxx + g * 0) + 2 * g * (-Dxy * 0 - g * Dxx) =
          Dxx * (Dxx * Dyy - Dxy ^ 2 - g ^ 2) := by ring
      rw [hid] at h
      nlinarith
  exact ⟨hDxx, hDyy, hdet⟩

/-- Exact algebraic decomposition of the Hermitian Schur form `w^* G^{-1} w` around rigid motion `w = G v_G + δC`. -/
theorem hermitian_schur_nonrigid_decomposition
    (Dxx Dyy Dxy g vx vy dCx dCy : ℝ)
    (hdetG : Dxx * Dyy - Dxy ^ 2 - g ^ 2 ≠ 0) :
    let Cx := Dxx * vx + Dxy * vy + dCx
    let Cy := Dxy * vx + Dyy * vy + dCy
    let Px := -g * vy
    let Py := g * vx
    let schur :=
      (Dyy * (Cx ^ 2 + Px ^ 2) + Dxx * (Cy ^ 2 + Py ^ 2) -
        2 * Dxy * (Cx * Cy + Px * Py) - 2 * g * (Cx * Py - Px * Cy)) /
      (Dxx * Dyy - Dxy ^ 2 - g ^ 2)
    let rigid := Dxx * vx ^ 2 + 2 * Dxy * vx * vy + Dyy * vy ^ 2
    let cross := 2 * (vx * dCx + vy * dCy)
    let deform := (Dyy * dCx ^ 2 - 2 * Dxy * dCx * dCy + Dxx * dCy ^ 2) /
      (Dxx * Dyy - Dxy ^ 2 - g ^ 2)
    schur = rigid + cross + deform := by
  dsimp only
  set detG := Dxx * Dyy - Dxy ^ 2 - g ^ 2
  have hdet : detG ≠ 0 := hdetG
  apply (div_eq_iff hdet).mpr
  have hmul :
      (Dxx * vx ^ 2 + 2 * Dxy * vx * vy + Dyy * vy ^ 2 + 2 * (vx * dCx + vy * dCy) +
        (Dyy * dCx ^ 2 - 2 * Dxy * dCx * dCy + Dxx * dCy ^ 2) / detG) * detG =
      (Dxx * vx ^ 2 + 2 * Dxy * vx * vy + Dyy * vy ^ 2 + 2 * (vx * dCx + vy * dCy)) * detG +
        (Dyy * dCx ^ 2 - 2 * Dxy * dCx * dCy + Dxx * dCy ^ 2) := by
    rw [add_mul, div_mul_cancel₀ _ hdet]
  rw [hmul]
  dsimp only [detG]
  ring

/-- Schur velocity–dissipation lower bound `D_t ≥ w^* G^{-1} w` from the `3×3` Hermitian PSD Gram matrix
    (exact real expansion of `c^* M c ≥ 0` for `M = [[D + i g ε, C - i P], [C^T + i P^T, D_t]]`). -/
theorem schur_floor_from_3x3_gram_psd
    (Dxx Dyy Dxy g Cx Cy Px Py Dt : ℝ)
    (hdetG : 0 < Dxx * Dyy - Dxy ^ 2 - g ^ 2)
    (hpsd3 : ∀ a₁ b₁ a₂ b₂ : ℝ,
      Dxx * (a₁ ^ 2 + b₁ ^ 2) + Dyy * (a₂ ^ 2 + b₂ ^ 2) +
      2 * Dxy * (a₁ * a₂ + b₁ * b₂) - 2 * g * (a₁ * b₂ - b₁ * a₂) +
      2 * (a₁ * Cx - b₁ * Px + a₂ * Cy - b₂ * Py) + Dt ≥ 0) :
    Dt ≥
      (Dyy * (Cx ^ 2 + Px ^ 2) + Dxx * (Cy ^ 2 + Py ^ 2) -
        2 * Dxy * (Cx * Cy + Px * Py) - 2 * g * (Cx * Py - Px * Cy)) /
      (Dxx * Dyy - Dxy ^ 2 - g ^ 2) := by
  set detG := Dxx * Dyy - Dxy ^ 2 - g ^ 2
  have hdet_ne : detG ≠ 0 := ne_of_gt hdetG
  set n1 := -(Dyy * Cx - Dxy * Cy - g * Py)
  set m1 := (Dyy * Px - Dxy * Py + g * Cy)
  set n2 := -(-Dxy * Cx + Dxx * Cy + g * Px)
  set m2 := (-Dxy * Px + Dxx * Py - g * Cx)
  have h := hpsd3 (n1 / detG) (m1 / detG) (n2 / detG) (m2 / detG)
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg detG)
  have hclear :
      detG ^ 2 *
        (Dxx * ((n1 / detG) ^ 2 + (m1 / detG) ^ 2) + Dyy * ((n2 / detG) ^ 2 + (m2 / detG) ^ 2) +
        2 * Dxy * ((n1 / detG) * (n2 / detG) + (m1 / detG) * (m2 / detG)) -
        2 * g * ((n1 / detG) * (m2 / detG) - (m1 / detG) * (n2 / detG)) +
        2 * ((n1 / detG) * Cx - (m1 / detG) * Px + (n2 / detG) * Cy - (m2 / detG) * Py) + Dt) =
      Dxx * (n1 ^ 2 + m1 ^ 2) + Dyy * (n2 ^ 2 + m2 ^ 2) +
        2 * Dxy * (n1 * n2 + m1 * m2) - 2 * g * (n1 * m2 - m1 * n2) +
        2 * detG * (n1 * Cx - m1 * Px + n2 * Cy - m2 * Py) + detG ^ 2 * Dt := by
    field_simp [hdet_ne]
  rw [hclear, mul_zero] at hmul
  have halg :
      Dxx * (n1 ^ 2 + m1 ^ 2) + Dyy * (n2 ^ 2 + m2 ^ 2) +
        2 * Dxy * (n1 * n2 + m1 * m2) - 2 * g * (n1 * m2 - m1 * n2) +
        2 * detG * (n1 * Cx - m1 * Px + n2 * Cy - m2 * Py) + detG ^ 2 * Dt =
      detG * (detG * Dt - (Dyy * (Cx ^ 2 + Px ^ 2) + Dxx * (Cy ^ 2 + Py ^ 2) -
        2 * Dxy * (Cx * Cy + Px * Py) - 2 * g * (Cx * Py - Px * Cy))) := by
    dsimp only [n1, m1, n2, m2, detG]
    ring
  rw [halg] at hmul
  have hpos : detG * Dt ≥ Dyy * (Cx ^ 2 + Px ^ 2) + Dxx * (Cy ^ 2 + Py ^ 2) -
      2 * Dxy * (Cx * Cy + Px * Py) - 2 * g * (Cx * Py - Px * Cy) := by nlinarith
  rw [ge_iff_le, div_le_iff₀ hdetG]
  linarith

/-- Universal Belavin–Polyakov geometric-mean Hall-angle bound `√(|tan θ₁ · tan θ₂|) ≤ 1 / α` (Theorem 1.3(d)). -/
theorem geometric_mean_hall_angle_bound (α d₁ d₂ g : ℝ)
    (hα : 0 < α) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hbp : g ^ 2 ≤ d₁ * d₂) :
    Real.sqrt (|(-g / (α * d₂)) * (-g / (α * d₁))|) ≤ 1 / α := by
  have hprod : |(-g / (α * d₂)) * (-g / (α * d₁))| = g ^ 2 / (α ^ 2 * d₁ * d₂) := by
    have hrew : (-g / (α * d₂)) * (-g / (α * d₁)) = g ^ 2 / (α ^ 2 * d₁ * d₂) := by
      field_simp [ne_of_gt hα, ne_of_gt hd₁, ne_of_gt hd₂]
    rw [hrew, abs_of_nonneg (by positivity)]
  rw [hprod]
  have hle : g ^ 2 / (α ^ 2 * d₁ * d₂) ≤ (1 / α) ^ 2 := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hα]
  calc Real.sqrt (g ^ 2 / (α ^ 2 * d₁ * d₂))
      ≤ Real.sqrt ((1 / α) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 1 / α := Real.sqrt_sq (by positivity)

/-- Elliptical-stretch witness: single axis exceeds `1 / α` while geometric mean stays strictly below `1 / α`. -/
theorem elliptical_stretch_exceeds_single_axis (α g : ℝ) (hα : 0 < α) (hg : 0 < g) :
    let d₁ := 4 * g
    let d₂ := g / 2
    g ^ 2 ≤ d₁ * d₂ ∧
    |-g / (α * d₂)| > 1 / α ∧
    Real.sqrt (|(-g / (α * d₂)) * (-g / (α * d₁))|) < 1 / α := by
  dsimp only
  refine ⟨by nlinarith, ?_, ?_⟩
  · have h1 : |-g / (α * (g / 2))| = 2 / α := by
      have hrew : -g / (α * (g / 2)) = -(2 / α) := by
        field_simp [ne_of_gt hα, ne_of_gt hg]
      rw [hrew, abs_neg, abs_of_pos (by positivity)]
    rw [h1, gt_iff_lt, div_lt_div_iff_of_pos_right hα]
    norm_num
  · have h2 : |(-g / (α * (g / 2))) * (-g / (α * (4 * g)))| = (1 / (2 * α ^ 2)) := by
      have hrew : (-g / (α * (g / 2))) * (-g / (α * (4 * g))) = 1 / (2 * α ^ 2) := by
        field_simp [ne_of_gt hα, ne_of_gt hg]
        ring
      rw [hrew, abs_of_pos (by positivity)]
    rw [h2]
    have hlt : 1 / (2 * α ^ 2) < (1 / α) ^ 2 := by
      rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hα]
    calc Real.sqrt (1 / (2 * α ^ 2))
        < Real.sqrt ((1 / α) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 1 / α := Real.sqrt_sq (by positivity)

/-- Pure adiabatic STT (`β = 0`): mandatory Hall deflection for `Q ≠ 0` and the zero-phase implication for `Q = 0` (Theorem 1.3(c)–(d)). -/
theorem adiabatic_stt_mandatory_hall_deflection (α g ux uy vx vy Dt : ℝ)
    (hα : 0 < α) (hbal : α * Dt = g * (ux * vy - uy * vx)) :
    (0 < Dt → 0 < g * (ux * vy - uy * vx)) ∧ (g = 0 → Dt = 0) := by
  constructor
  · intro hDt; nlinarith
  · intro hg0; rw [hg0, zero_mul] at hbal; nlinarith

/-- Pure adiabatic STT (`β = 0`, `g ≠ 0`, `u ≠ 0`): zero guiding-center velocity `v̄_G = 0` is strictly excluded from
    the feasible Hermitian-Schur ellipse (Theorem 1.3(c), since at `v̄_G = 0`, `D̄_t = 0` while `w^* G^{-1} w > 0`). -/
theorem adiabatic_stt_zero_velocity_excluded
    (α Dxx Dyy Dxy g ux uy : ℝ)
    (hα : 0 < α) (hDxx : 0 < Dxx) (hdetG : 0 < Dxx * Dyy - Dxy ^ 2 - g ^ 2)
    (hg : g ≠ 0) (hu : ux ^ 2 + uy ^ 2 > 0) :
    let Cx := (g / α) * (-uy)
    let Cy := (g / α) * ux
    let schur0 :=
      (Dyy * Cx ^ 2 + Dxx * Cy ^ 2 - 2 * Dxy * Cx * Cy) / (Dxx * Dyy - Dxy ^ 2 - g ^ 2)
    schur0 > 0 := by
  dsimp only
  have hquad : Dxx * (Dyy * (-uy) ^ 2 + Dxx * ux ^ 2 - 2 * Dxy * (-uy) * ux) =
      (Dxx * ux + Dxy * uy) ^ 2 + (Dxx * Dyy - Dxy ^ 2) * uy ^ 2 := by ring
  have hdetD_pos : 0 < Dxx * Dyy - Dxy ^ 2 := by nlinarith [sq_nonneg g]
  have hnum_u_pos : 0 < Dyy * (-uy) ^ 2 + Dxx * ux ^ 2 - 2 * Dxy * (-uy) * ux := by
    by_contra hle
    push Not at hle
    have hmul : Dxx * (Dyy * (-uy) ^ 2 + Dxx * ux ^ 2 - 2 * Dxy * (-uy) * ux) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hDxx) hle
    rw [hquad] at hmul
    have huy0 : uy = 0 := by
      by_contra hne
      have : 0 < (Dxx * Dyy - Dxy ^ 2) * uy ^ 2 := mul_pos hdetD_pos (sq_pos_of_ne_zero hne)
      nlinarith [sq_nonneg (Dxx * ux + Dxy * uy)]
    subst huy0
    have hux0 : ux = 0 := by
      have : (Dxx * ux) ^ 2 ≤ 0 := by nlinarith
      have hprod : Dxx * ux = 0 := sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hDxx)
    subst hux0
    linarith
  have hfac : Dyy * ((g / α) * (-uy)) ^ 2 + Dxx * ((g / α) * ux) ^ 2 -
      2 * Dxy * ((g / α) * (-uy)) * ((g / α) * ux) =
      (g / α) ^ 2 * (Dyy * (-uy) ^ 2 + Dxx * ux ^ 2 - 2 * Dxy * (-uy) * ux) := by ring
  rw [hfac]
  have hga : 0 < (g / α) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hg (ne_of_gt hα))
  exact div_pos (mul_pos hga hnum_u_pos) hdetG

/-- Zero-charge (`Q = 0`, `g = 0`) nonsingular Schur inequality `D_t ≥ C^T D^{-1} C + P^T D^{-1} P`
    from the `3×3` PSD Gram matrix (Theorem 1.3(b)). -/
theorem q0_nonsingular_schur_floor
    (Dxx Dyy Dxy Cx Cy Px Py Dt : ℝ)
    (hdetD : 0 < Dxx * Dyy - Dxy ^ 2)
    (hpsd3 : ∀ a₁ b₁ a₂ b₂ : ℝ,
      Dxx * (a₁ ^ 2 + b₁ ^ 2) + Dyy * (a₂ ^ 2 + b₂ ^ 2) +
      2 * Dxy * (a₁ * a₂ + b₁ * b₂) +
      2 * (a₁ * Cx - b₁ * Px + a₂ * Cy - b₂ * Py) + Dt ≥ 0) :
    Dt ≥
      (Dyy * Cx ^ 2 - 2 * Dxy * Cx * Cy + Dxx * Cy ^ 2) / (Dxx * Dyy - Dxy ^ 2) +
      (Dyy * Px ^ 2 - 2 * Dxy * Px * Py + Dxx * Py ^ 2) / (Dxx * Dyy - Dxy ^ 2) := by
  have hdetG : 0 < Dxx * Dyy - Dxy ^ 2 - (0 : ℝ) ^ 2 := by nlinarith
  have h3 := schur_floor_from_3x3_gram_psd Dxx Dyy Dxy 0 Cx Cy Px Py Dt hdetG (by
    intro a₁ b₁ a₂ b₂
    have h := hpsd3 a₁ b₁ a₂ b₂
    linarith)
  have heq :
      (Dyy * (Cx ^ 2 + Px ^ 2) + Dxx * (Cy ^ 2 + Py ^ 2) -
        2 * Dxy * (Cx * Cy + Px * Py) - 2 * 0 * (Cx * Py - Px * Cy)) /
      (Dxx * Dyy - Dxy ^ 2 - (0 : ℝ) ^ 2) =
      (Dyy * Cx ^ 2 - 2 * Dxy * Cx * Cy + Dxx * Cy ^ 2) / (Dxx * Dyy - Dxy ^ 2) +
      (Dyy * Px ^ 2 - 2 * Dxy * Px * Py + Dxx * Py ^ 2) / (Dxx * Dyy - Dxy ^ 2) := by
    have hne : Dxx * Dyy - Dxy ^ 2 ≠ 0 := ne_of_gt hdetD
    field_simp [hne]
    ring
  rw [heq] at h3
  exact h3

end MicromagneticDynamicsLaw.Theorem3
