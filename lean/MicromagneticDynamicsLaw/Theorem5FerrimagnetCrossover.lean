-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.5 — Algebraic Core of Two-Sublattice Ferrimagnetic Walker-Suppression & Dispersion
-/

namespace MicromagneticDynamicsLaw.Theorem5

/-- Exact weighted two-sublattice mobility floor (Theorem 1.5(a)). -/
theorem two_sublattice_weighted_mobility_floor
    (Fz P Dα Dinv v : ℝ)
    (hFz : 0 < Fz) (hDα : 0 < Dα) (hDinv : 0 < Dinv)
    (hbessel : (Fz - P) ^ 2 / Dα + P ^ 2 / Dinv ≤ Fz * v) :
    v ≥ Fz / (Dα + Dinv) +
      ((Dα + Dinv) / (Fz * Dα * Dinv)) * (P - (Dinv / (Dα + Dinv)) * Fz) ^ 2 := by
  have hsum : (Dα + Dinv : ℝ) ≠ 0 := by positivity
  have hid :
      (Fz - P) ^ 2 / Dα + P ^ 2 / Dinv =
      Fz * (Fz / (Dα + Dinv) +
        ((Dα + Dinv) / (Fz * Dα * Dinv)) * (P - (Dinv / (Dα + Dinv)) * Fz) ^ 2) := by
    field_simp [ne_of_gt hFz, ne_of_gt hDα, ne_of_gt hDinv, hsum]
    ring
  rw [hid] at hbessel
  nlinarith

/-- Exact reduction of Theorem 1.5(a) to Theorem 1.1(b) in the single-sublattice ferromagnetic limit `s₂ → 0`. -/
theorem ferrimagnet_reduces_to_theorem1 (α s Fz P Dx : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hFz : 0 < Fz) (hDx : 0 < Dx) :
    let Dα := α * s * Dx
    let Dinv := (s / α) * Dx
    Fz / (Dα + Dinv) +
      ((Dα + Dinv) / (Fz * Dα * Dinv)) * (P - (Dinv / (Dα + Dinv)) * Fz) ^ 2 =
    (α / (1 + α ^ 2)) * (Fz / (s * Dx)) +
      ((1 + α ^ 2) / (α * s * Fz * Dx)) * (P - Fz / (1 + α ^ 2)) ^ 2 := by
  dsimp only
  have h1a : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have hsum : (α * s * Dx + s / α * Dx : ℝ) ≠ 0 := by positivity
  field_simp [ne_of_gt hα, ne_of_gt hs, ne_of_gt hFz, ne_of_gt hDx, h1a, hsum]
  ring

/-- 3D scalar triple product helper `a · (b × c)`. -/
def triple (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ) : ℝ :=
  a₁ * (b₂ * c₃ - b₃ * c₂) + a₂ * (b₃ * c₁ - b₁ * c₃) + a₃ * (b₁ * c₂ - b₂ * c₁)

/-- Exact Néel–canting decomposition of `P₁ + P₂` showing complete cancellation at zero canting (Theorem 1.5(b)). -/
theorem neel_canting_gyrotropy_sum_identity
    (n₁ n₂ n₃ l₁ l₂ l₃ nx₁ nx₂ nx₃ lx₁ lx₂ lx₃ nt₁ nt₂ nt₃ lt₁ lt₂ lt₃ : ℝ) :
    triple (n₁ + l₁) (n₂ + l₂) (n₃ + l₃)
           (nx₁ + lx₁) (nx₂ + lx₂) (nx₃ + lx₃)
           (nt₁ + lt₁) (nt₂ + lt₂) (nt₃ + lt₃) +
    triple (-n₁ + l₁) (-n₂ + l₂) (-n₃ + l₃)
           (-nx₁ + lx₁) (-nx₂ + lx₂) (-nx₃ + lx₃)
           (-nt₁ + lt₁) (-nt₂ + lt₂) (-nt₃ + lt₃) =
    2 * (triple l₁ l₂ l₃ nx₁ nx₂ nx₃ nt₁ nt₂ nt₃ +
         triple n₁ n₂ n₃ lx₁ lx₂ lx₃ nt₁ nt₂ nt₃ +
         triple n₁ n₂ n₃ nx₁ nx₂ nx₃ lt₁ lt₂ lt₃ +
         triple l₁ l₂ l₃ lx₁ lx₂ lx₃ lt₁ lt₂ lt₃) := by
  unfold triple
  ring

/-- Compensated ferrimagnetic Walker ceiling `|v| ≤ |τφ| / (2 S |s₁ - s₂|)` (Theorem 1.5(b)). -/
theorem compensated_walker_ceiling_divergence (S s₁ s₂ v τφ : ℝ)
    (hS : 0 < S) (hneq : s₁ ≠ s₂)
    (hbal : 2 * S * (s₁ - s₂) * v = τφ) :
    |v| ≤ |τφ| / (2 * S * |s₁ - s₂|) := by
  have hdiff_pos : 0 < |s₁ - s₂| := abs_pos.mpr (sub_ne_zero.mpr hneq)
  have hden_pos : 0 < 2 * S * |s₁ - s₂| := by positivity
  rw [le_div_iff₀ hden_pos]
  have habs : |τφ| = 2 * S * |s₁ - s₂| * |v| := by
    rw [← hbal, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hS]
  linarith

/-- Exact compensated two-sublattice spin-wave secular determinant with coercive inter-sublattice gradient exchange `|A₁₂| < A` (Theorem 1.5(c)). -/
theorem exact_two_sublattice_dispersion_with_A12 (A A₁₂ Jaf k : ℝ)
    (hcoerc : |A₁₂| < A) (hJ : 0 < Jaf) (hk : 0 < k) :
    let Aeff := 2 * (A - A₁₂)
    let Aplus := 2 * (A + A₁₂)
    (2 * A * k ^ 2 + Jaf) ^ 2 - (Jaf + 2 * A₁₂ * k ^ 2) ^ 2 =
      2 * Aeff * k ^ 2 * (Jaf + (1 / 2) * Aplus * k ^ 2) ∧
    0 < Aeff ∧ 0 < Aplus ∧
    0 < 2 * Aeff * k ^ 2 * (Jaf + (1 / 2) * Aplus * k ^ 2) := by
  dsimp only
  have hA1 : -A < A₁₂ := (abs_lt.mp hcoerc).1
  have hA2 : A₁₂ < A := (abs_lt.mp hcoerc).2
  have hAeff : 0 < 2 * (A - A₁₂) := by linarith
  have hAplus : 0 < 2 * (A + A₁₂) := by linarith
  refine ⟨by ring, hAeff, hAplus, by positivity⟩

/-- Conservative reduced `σ`-model Derrick–Pohozaev longitudinal rescaling identity forces strict Lorentz ceiling `|v| < c_sw`
    (Theorem 1.5(c); Kim, Tserkovnyak & Tchernyshyov 2014). -/
theorem sigma_model_lorentz_contraction_ceiling
    (Aeff v csw Ix Iperp Keff Iz : ℝ)
    (hA : 0 < Aeff) (hc : 0 < csw) (hIx : 0 < Ix) (hIperp : 0 ≤ Iperp)
    (hK : 0 < Keff) (hIz : 0 < Iz)
    (hdp : Aeff * (1 - v ^ 2 / csw ^ 2) * Ix = Aeff * Iperp + Keff * Iz) :
    |v| < csw := by
  have hrhs : 0 < Aeff * Iperp + Keff * Iz := by positivity
  have hfac : 0 < 1 - v ^ 2 / csw ^ 2 := by
    by_contra hle
    push Not at hle
    have : Aeff * (1 - v ^ 2 / csw ^ 2) * Ix ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA) hle) (le_of_lt hIx)
    linarith
  have hsq : v ^ 2 < csw ^ 2 := by
    have h1 : v ^ 2 / csw ^ 2 < 1 := by linarith
    rwa [div_lt_one (sq_pos_of_pos hc)] at h1
  have habs_sq : |v| ^ 2 < csw ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg v]

end MicromagneticDynamicsLaw.Theorem5
