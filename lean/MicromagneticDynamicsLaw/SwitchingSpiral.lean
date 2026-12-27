-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingUniform

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real

namespace Spiral

/-- Spherical frame for axial switching. -/
def spin (θ φ : ℝ) : Vec := !₂[sin θ * cos φ, sin θ * sin φ, cos θ]

def polar (θ φ : ℝ) : Vec := !₂[cos θ * cos φ, cos θ * sin φ, -sin θ]

def azim (φ : ℝ) : Vec := !₂[-sin φ, cos φ, 0]

def speed (θ φ k α : ℝ) : Vec := k • polar θ φ - (k/α) • azim φ

def amplitude (θ k α γ : ℝ) := -((1 + α ^ 2) / (α * γ)) * k / sin θ

lemma unit (θ φ : ℝ) : ‖spin θ φ‖ = 1 := by
  have h : ‖spin θ φ‖ ^ 2 = 1 := by
    rw [spin, vec_sq]
    linear_combination sin θ ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (spin θ φ)]

lemma tangent (θ φ k α : ℝ) : ⟪speed θ φ k α, spin θ φ⟫ = 0 := by
  rw [speed, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    spin, polar, azim, vec_inner, vec_inner]
  linear_combination k * sin θ * cos θ * sin_sq_add_cos_sq φ

lemma cross_polar (θ φ : ℝ) : cross (spin θ φ) (polar θ φ) = azim φ := by
  ext i
  fin_cases i <;> simp [spin, polar, azim, cross, cross_apply]
  · linear_combination -sin φ * sin_sq_add_cos_sq θ
  · linear_combination cos φ * sin_sq_add_cos_sq θ
  · ring

lemma cross_azim (θ φ : ℝ) : cross (spin θ φ) (azim φ) = -polar θ φ := by
  ext i
  fin_cases i <;> simp [spin, polar, azim, cross, cross_apply]
  linear_combination sin θ * sin_sq_add_cos_sq φ

lemma project_axis (θ φ A : ℝ) :
    perp (spin θ φ) (A • axis) = (-A * sin θ) • polar θ φ := by
  rw [perp, real_inner_smul_left, axis, spin, vec_inner]
  ext i
  fin_cases i <;> simp [polar]
  all_goals first | ring1 | linear_combination -A * sin_sq_add_cos_sq θ

lemma cross_speed (θ φ k α : ℝ) :
    cross (spin θ φ) (speed θ φ k α) = k • azim φ + (k/α) • polar θ φ := by
  have h : cross (spin θ φ) (speed θ φ k α) =
      k • cross (spin θ φ) (polar θ φ) - (k/α) • cross (spin θ φ) (azim φ) := by
    unfold speed cross
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, map_sub, map_smul, WithLp.toLp_sub,
      WithLp.toLp_smul]
  rw [h, cross_polar, cross_azim, smul_neg, sub_neg_eq_add]

variable {T α γ s θ φ k : ℝ}

lemma force (ha : 0 < α) (hg : 0 < γ) (hθ : θ ∈ Ioo 0 π) (φ k : ℝ) :
    γ • perp (spin θ φ) (amplitude θ k α γ • axis) =
      cross (spin θ φ) (speed θ φ k α) + α • speed θ φ k α := by
  have hsin := sin_pos_of_mem_Ioo hθ
  have he : γ * (-amplitude θ k α γ * sin θ) = k/α + α*k := by
    unfold amplitude
    field_simp
  rw [project_axis, smul_smul, he, cross_speed, speed, smul_sub, smul_smul,
    smul_smul, mul_div_cancel₀ _ ha.ne', add_smul]
  abel

/-- The azimuthal drift needed by force balance under a purely axial field. -/
def phase (α θ : ℝ) := (log (1 + cos θ) - log (1 - cos θ)) / (2 * α)

lemma phase_deriv (ha : 0 < α) (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (phase α) (-1 / (α * sin θ)) θ := by
  have hs := sin_pos_of_mem_Ioo hθ
  have hp : 1 + cos θ ≠ 0 := by nlinarith [sin_sq_add_cos_sq θ]
  have hm : 1 - cos θ ≠ 0 := by nlinarith [sin_sq_add_cos_sq θ]
  have h := ((((hasDerivAt_const θ (1 : ℝ)).add (hasDerivAt_cos θ)).log hp).sub
    (((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_cos θ)).log hm)).div_const (2 * α)
  convert h using 1
  · rfl
  simp only [Pi.add_apply, Pi.sub_apply, zero_add, zero_sub, neg_neg]
  field_simp
  nlinarith [sin_sq_add_cos_sq θ]

lemma spin_deriv {q : ℝ → ℝ} {t : ℝ} (hq : HasDerivAt q k t) (ha : 0 < α)
    (hθ : q t ∈ Ioo 0 π) :
    HasDerivAt (fun x => spin (q x) (phase α (q x))) (speed (q t) (phase α (q t)) k α) t := by
  have hs := sin_pos_of_mem_Ioo hθ
  have hf := (phase_deriv ha hθ).comp t hq
  have h := vec_deriv (hq.sin.mul hf.cos) (hq.sin.mul hf.sin) hq.cos
  convert h using 1
  · rfl
  ext i
  fin_cases i <;> simp [speed, polar, azim] <;> field_simp
  ring

end Spiral

end MicromagneticDynamicsLaw.Switching
