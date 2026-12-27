-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingTime

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {μ : Measure Vec} {u : Motion μ} {T α γ s : ℝ}

/-- Endpoint geodesic distances on the unit sphere. -/
def distance (u : Motion μ) (T : ℝ) (x : Vec) : ℝ :=
  Real.arccos ⟪u.m 0 x, u.m T x⟫

def meanDistance (u : Motion μ) (T : ℝ) : ℝ := (∫ x, distance u T x ∂μ) / V μ

/-- The geodesic dissipation input from Theorem 1.4(a), before spatial Jensen. -/
def Geodesic (u : Motion μ) (T α s : ℝ) : Prop :=
  α * s * (∫ x, distance u T x ^ 2 ∂μ) ≤ α * s * u.action T * T

theorem distance_jensen [IsFiniteMeasure μ] (hv : 0 < V μ) :
    V μ * meanDistance u T ^ 2 ≤ ∫ x, distance u T x ^ 2 ∂μ := by
  have hm : AEStronglyMeasurable (distance u T) μ :=
    Real.continuous_arccos.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (u.m 0)).inner (Lp.aestronglyMeasurable (u.m T)))
  have hd : MemLp (distance u T) 2 μ := by
    refine (memLp_const Real.pi).mono' hm ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, distance, abs_of_nonneg (Real.arccos_nonneg _)]
    exact Real.arccos_le_pi _
  have hc := integral_CS (memLp_const (1 : ℝ)) hd
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at hc
  change (∫ x, distance u T x ∂μ) ^ 2 ≤ V μ * _ at hc
  rw [meanDistance]
  field_simp
  exact hc

namespace Strong

variable (sol : Strong u T α γ s)
include sol

/-- Integrated universal estimate with the change in internal energy. -/
theorem dissipative_action :
    α ^ 2 * u.action T + 2 * α * ((u.E T - u.E 0) / s) ≤ γ ^ 2 * u.exposure T := by
  have h := integral_mono_ae
    ((sol.action_integrable.const_mul (α ^ 2)).add
      (sol.energy_integrable.const_mul (2 * α)))
    (sol.exposure_integrable.const_mul (γ ^ 2)) (by
      filter_upwards [sol.equation] with t ht
      change α ^ 2 * ‖u.p t‖ ^ 2 + 2 * α * (-⟪u.h t, u.p t⟫) ≤ _
      linarith only [ht.square_le, sq_nonneg ‖J ht.unit (u.p t) - u.h t‖])
  simp only [Pi.add_apply] at h
  rw [integral_add (sol.action_integrable.const_mul _) (sol.energy_integrable.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, sol.energy_integral] at h
  exact h

lemma rms_of_sq {c d : ℝ} (hb : c ^ 2 * V μ * d ^ 2 ≤ γ ^ 2 * T * u.exposure T) :
    c / γ * d ≤ u.rms T * T := by
  have ht := sol.time_pos
  have hv := sol.volume_pos
  have hg := sol.gyro_pos
  have he : 0 ≤ u.exposure T := integral_nonneg (fun _ => sq_nonneg _)
  unfold Motion.rms
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  linarith only [hb]

theorem dissipative_of_action {d : ℝ} (he : u.E 0 ≤ u.E T)
    (hd : V μ * d ^ 2 ≤ u.action T * T) : α / γ * d ≤ u.rms T * T := by
  have hE := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) sol.damping_pos.le)
    (div_nonneg (sub_nonneg.mpr he) sol.spin_pos.le)
  have h : α ^ 2 * u.action T ≤ γ ^ 2 * u.exposure T :=
    (le_add_of_nonneg_right hE).trans sol.dissipative_action
  apply sol.rms_of_sq
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg α),
    mul_le_mul_of_nonneg_right h sol.time_pos.le]

variable [IsFiniteMeasure μ]

/-- Theorem 1.4(c)(ii), geodesic version. -/
theorem dissipative_geodesic (he : u.E 0 ≤ u.E T) (hd : Geodesic u T α s) :
    α / γ * meanDistance u T ≤ u.rms T * T := by
  apply sol.dissipative_of_action he
  refine (distance_jensen sol.volume_pos).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos sol.damping_pos sol.spin_pos)
  rw [← mul_assoc]
  exact hd

variable {z : Vec} (hz : ‖z‖ = 1)
include hz

/-- Theorem 1.4(c)(i) for almost every interior-mean time. -/
theorem escape :
    ∀ᵐ t ∂window T, |u.M z t| < 1 →
      V μ * u.D z t ^ 2 / u.weight z t +
        1 / α ^ 2 * ((V μ * u.D z t - torque s γ (u.h t) (u.B t) (eta hz (u.m t)) / s) ^ 2 /
        (V μ * u.weight z t)) ≤ ‖u.p t‖ ^ 2 := by
  filter_upwards [sol.equation] with t ht
  exact ht.escape hz sol.volume_pos sol.damping_pos sol.spin_pos

/-- Integrated kinetic lower bound including the polar times. -/
theorem polar_action : V μ * u.polarAction z T ≤ u.action T := by
  have h := integral_mono_ae ((sol.rate_integrable hz).const_mul (V μ))
    sol.action_integrable (by
      filter_upwards [sol.equation] with t ht
      exact kinetic_rate hz sol.volume_pos ht.unit ht.tangent)
  rw [integral_const_mul] at h
  exact h

/-- Theorem 1.4(c)(ii), change-of-mean-angle version. -/
theorem dissipative (he : u.E 0 ≤ u.E T) (hang : u.Angular z T) :
    α / γ * u.delta z T ≤ u.rms T * T := by
  apply sol.dissipative_of_action he
  have hd : u.delta z T ^ 2 ≤ T * u.polarAction z T := by
    rw [Motion.delta, sq_abs]; exact hang
  linarith only [mul_le_mul_of_nonneg_left hd sol.volume_pos.le,
    mul_le_mul_of_nonneg_right (sol.polar_action hz) sol.time_pos.le]

/-- Integrated vector estimate for general space-time drives, with the
signed energy change and without an angular-length hypothesis. -/
theorem vector_action (hi : u.Symmetric hz T) :
    (1 + α ^ 2) * V μ * u.polarAction z T + 2 * α * ((u.E T - u.E 0) / s) ≤
      γ ^ 2 * u.exposure T := by
  have h := integral_mono_ae
    (((sol.rate_integrable hz).const_mul ((1 + α ^ 2) * V μ)).add
      (sol.energy_integrable.const_mul (2 * α)))
    (sol.exposure_integrable.const_mul (γ ^ 2)) (by
      filter_upwards [sol.equation, hi] with t ht hi'
      exact ht.vector_rate hz sol.volume_pos hi')
  simp only [Pi.add_apply] at h
  rw [integral_add ((sol.rate_integrable hz).const_mul _) (sol.energy_integrable.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, sol.energy_integral] at h
  exact h

/-- Theorem 1.4(c)(iii). No uniformity assumption on either magnetization
or drive. The coefficient uses the residual projection as well as damping. -/
theorem vector (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T) (hang : u.Angular z T) :
    Real.sqrt (1 + α ^ 2) / γ * u.delta z T ≤ u.rms T * T := by
  have hE := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) sol.damping_pos.le)
    (div_nonneg (sub_nonneg.mpr he) sol.spin_pos.le)
  have h : (1 + α ^ 2) * V μ * u.polarAction z T ≤ γ ^ 2 * u.exposure T :=
    (le_add_of_nonneg_right hE).trans (sol.vector_action hz hi)
  have hd : u.delta z T ^ 2 ≤ T * u.polarAction z T := by
    rw [Motion.delta, sq_abs]; exact hang
  apply sol.rms_of_sq
  rw [Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg
      (show 0 ≤ 1 + α ^ 2 by positivity) sol.volume_pos.le),
    mul_le_mul_of_nonneg_right h sol.time_pos.le]

end Strong

end MicromagneticDynamicsLaw.Switching
