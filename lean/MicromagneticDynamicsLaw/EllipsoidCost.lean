-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidField
public import MicromagneticDynamicsLaw.Triaxial

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

/-- Spatially uniform extension of a time-dependent vector. -/
def uniform (u : ℝ → Vec) (t : ℝ) (_x : Vec) : Vec := u t

/-- Change in the polar angle of the spatial mean, measured by the mean z-component. -/
def angleChange (Ω : Set Vec) (T : ℝ) (m : ℝ → Vec → Vec) : ℝ :=
  let Θ (t : ℝ) := arccos ((volume.real Ω)⁻¹ * ∫ x in Ω, m t x 2)
  |Θ T - Θ 0|

/-- Space-time RMS of μ₀ times a vector field. -/
def rms (Ω : Set Vec) (μ₀ T : ℝ) (H : ℝ → Vec → Vec) : ℝ :=
  √((volume.real Ω * T)⁻¹ *
    ∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖μ₀ • H t x‖ ^ 2)

variable {Ω : Set Vec} {μ₀ Ms α γe T : ℝ}

theorem full_reversal (hΩ : 0 < volume.real Ω) (hT : 0 < T) :
    angleChange Ω T (uniform (spin T)) = π := by
  simp only [angleChange, uniform, setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hΩ.ne',
    spin_end hT, spin_start]
  simp [pole, arccos_neg_one, arccos_one, abs_of_pos pi_pos]

/-- Spatial normalization cancels the volume exactly, leaving the time integral. -/
theorem uniform_rms_sq (hΩ : 0 < volume.real Ω) (hT : 0 < T) (μ₀ : ℝ) (u : ℝ → Vec) :
    rms Ω μ₀ T (uniform u) ^ 2 * T ^ 2 = T * ∫ t in (0 : ℝ)..T, ‖μ₀ • u t‖ ^ 2 := by
  have hn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖μ₀ • u t‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT.le (fun _ => sq_nonneg _)
  simp only [rms, uniform, setIntegral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem pulse_integrable (N : Demag) (μ₀ Ms α γe T : ℝ) :
    IntervalIntegrable (fun t => ‖μ₀ • pulse N Ms α (μ₀ * γe) T t‖ ^ 2) volume 0 T := by
  apply Continuous.intervalIntegrable
  have hc : Continuous (fun _ : ℝ => μ₀) := continuous_const
  exact (hc.smul (pulse_continuous N Ms α (μ₀ * γe) T)).norm.pow 2

/-- The speed π/T contributes the Jacobian T/π. -/
theorem angle_substitution (hT : 0 < T) (f : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..T, f (π / T * t)) = T / π * ∫ θ in (0 : ℝ)..π, f θ := by
  rw [intervalIntegral.integral_comp_mul_left f (div_pos pi_pos hT).ne', mul_zero,
    div_mul_cancel₀ π hT.ne', inv_div, smul_eq_mul]

/-- Exact time integral of the squared applied field in physical units. -/
theorem pulse_integral (N : Demag) (hμ : 0 < μ₀) (hT : 0 < T) (Ms α γe : ℝ) :
    (∫ t in (0 : ℝ)..T, ‖μ₀ • pulse N Ms α (μ₀ * γe) T t‖ ^ 2) =
      let A := γe⁻¹ * (π / T)
      let B := μ₀ * Ms * (N.gap / 2)
      let C := -μ₀ * Ms * N.offset
      T / π * (π * ((1 + α ^ 2) * A ^ 2 + B ^ 2 / 2 + C ^ 2 / 8) - 4 * A * B) := by
  simp_rw [pulse_norm N hμ.ne']
  rw [angle_substitution hT]
  exact congrArg (fun z : ℝ => T / π * z) (Triaxial.meridian_cost _ _ _ α)

/-- The physical RMS impulse for a uniform pulse with γ₀ = μ₀ γe. -/
def impulse (N : Demag) (Ω : Set Vec) (μ₀ Ms α γe T : ℝ) : ℝ :=
  rms Ω μ₀ T (uniform (pulse N Ms α (μ₀ * γe) T)) * T

/-- Theorem 1.4(c)(iv). Exact RMS impulse squared, including the linear term in T. -/
theorem triaxial_cost (N : Demag) (hΩ : 0 < volume.real Ω) (hμ : 0 < μ₀)
    (hγ : 0 < γe) (hT : 0 < T) (Ms α : ℝ) :
    impulse N Ω μ₀ Ms α γe T ^ 2 =
      (1 + α ^ 2) / γe ^ 2 * π ^ 2 - 2 * μ₀ * Ms * T / γe * (N.Ny - N.Nx) +
      (μ₀ * Ms * T) ^ 2 / 8 * ((N.Ny - N.Nx) ^ 2 + ((N.Nx + N.Ny) / 2 - N.Nz) ^ 2) := by
  rw [impulse, mul_pow, uniform_rms_sq hΩ hT, pulse_integral N hμ hT]
  dsimp only [Demag.offset, Demag.gap]
  have hp := pi_pos
  field_simp
  ring

end MicromagneticDynamicsLaw.Ellipsoid
