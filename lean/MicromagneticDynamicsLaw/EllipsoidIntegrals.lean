-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidEnergy
public import MicromagneticDynamicsLaw.EllipsoidCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

variable {T : ℝ}

theorem speed (hT : 0 < T) (t : ℝ) : ‖velocity T t‖ = π / T := by
  have hu : ‖forward (π / T * t)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, forward_sq,
      Real.sqrt_one]
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos pi_pos hT), hu, mul_one]

/-- Constant speed gives equality in the squared geodesic action bound. -/
theorem spin_action (Ω : Set Vec) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, ‖deriv (fun s => uniform (spin T) s x) t‖ ^ 2) * T =
      volume.real Ω * π ^ 2 := by
  have hd (x : Vec) (t : ℝ) : deriv (fun s => uniform (spin T) s x) t = velocity T t :=
    (spin_derivative T t).deriv
  simp_rw [hd, speed hT, setIntegral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- Energy-gradient component of the projected demagnetizing tensor. -/
theorem projected_work_derivative (N : Demag) (T t : ℝ) :
    HasDerivAt (fun s => ⟪spin T s, N.act (spin T s)⟫ / 2)
      ⟪velocity T t, tangent (spin T t) (N.act (spin T t))⟫ t := by
  rw [real_inner_comm _ (velocity T t), tangent_pair _ _ _ (spin_tangent T t),
    real_inner_comm (velocity T t)]
  simpa [energy, internal, div_eq_mul_inv, mul_comm] using
    energy_derivative N 1 1 1 (spin_derivative T t)

theorem projected_work_zero (N : Demag) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, ⟪velocity T t, tangent (spin T t) (N.act (spin T t))⟫) = 0 := by
  have hc : Continuous (fun t => ⟪velocity T t, tangent (spin T t) (N.act (spin T t))⟫) := by
    simp_rw [spin, tangent_demag, velocity, forward]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => projected_work_derivative N T t) (hc.intervalIntegrable 0 T)]
  simp [spin, quadratic_meridian, div_mul_cancel₀ π hT.ne']

theorem gyrotropic_component (N : Demag) (T t : ℝ) :
    ⟪J (spin T t) (velocity T t), tangent (spin T t) (N.act (spin T t))⟫ =
      -(π / (2 * T)) * (N.Ny - N.Nx) * sin (π / T * t) := by
  have hn : ⟪normal, forward (π / T * t)⟫ = 0 := by
    rw [← cross_forward (π / T * t), J_orth]
  rw [spin, velocity, map_smul, cross_forward, tangent_demag]
  simp only [real_inner_smul_left, inner_add_right, real_inner_smul_right, normal_sq, hn]
  simp only [Demag.gap, div_eq_mul_inv, mul_inv]
  ring

/-- The signed gyrotropic integral is independent of the traversal time. -/
theorem gyrotropic_integral (N : Demag) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, ⟪J (spin T t) (velocity T t),
      tangent (spin T t) (N.act (spin T t))⟫) = -(N.Ny - N.Nx) := by
  simp_rw [gyrotropic_component]
  rw [intervalIntegral.integral_const_mul, angle_substitution hT sin, integral_sin,
    cos_zero, cos_pi]
  have hp := pi_pos
  field_simp
  ring

/-- The remaining quadratic demagnetizing term in the cost. -/
theorem mean_projected_sq (N : Demag) (hT : 0 < T) :
    (1 / T) * (∫ t in (0 : ℝ)..T, ‖tangent (spin T t) (N.act (spin T t))‖ ^ 2) =
      ((N.Ny - N.Nx) ^ 2 + ((N.Nx + N.Ny) / 2 - N.Nz) ^ 2) / 8 := by
  have he (t : ℝ) :
      ‖tangent (spin T t) (N.act (spin T t))‖ ^ 2 =
        density 0 (N.gap / 2) (-N.offset) 0 (π / T * t) := by
    rw [spin, tangent_demag, frame_norm, density]
    ring
  simp_rw [he]
  rw [angle_substitution hT]
  unfold density
  rw [Triaxial.meridian_cost]
  unfold Demag.gap Demag.offset
  have hp := pi_pos
  field_simp
  ring

end MicromagneticDynamicsLaw.Ellipsoid
