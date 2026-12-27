-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidPath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

/-- Diagonal entries in principal coordinates. No restrictions on their sum are needed. -/
structure Demag where
  Nx : ℝ
  Ny : ℝ
  Nz : ℝ

def Demag.act (N : Demag) (m : Vec) : Vec :=
  toLp 2 ((Matrix.diagonal ![N.Nx, N.Ny, N.Nz]) *ᵥ ofLp m)

def Demag.gap (N : Demag) : ℝ := N.Ny - N.Nx
def Demag.offset (N : Demag) : ℝ := (N.Nx + N.Ny) / 2 - N.Nz

/-- Uniform internal field at zero anisotropy. -/
def internal (N : Demag) (Ms : ℝ) (m : Vec) : Vec := -(Ms • N.act m)

/-- Uniform demagnetizing energy in a body of volume V. -/
def energy (N : Demag) (μ₀ Ms V : ℝ) (m : Vec) : ℝ :=
  μ₀ * Ms ^ 2 * V / 2 * ⟪m, N.act m⟫

/-- The applied field of Theorem 1.4(c)(iv), with γ₀ in field units. -/
def pulse (N : Demag) (Ms α γ₀ T t : ℝ) : Vec :=
  γ₀⁻¹ • (J (spin T t) (velocity T t) + α • velocity T t) +
    Ms • tangent (spin T t) (N.act (spin T t))

theorem cross_self_vec (m : Vec) : J m m = 0 := by
  apply ofLp_injective 2
  rw [J_apply, cross_self]
  rfl

/-- Only the longitudinal part of the demagnetizing field survives in the
effective field, and the cross product annihilates it. -/
theorem gilbert (N : Demag) (Ms α : ℝ) {γ₀ : ℝ} (hγ : γ₀ ≠ 0) (T t : ℝ) :
    Gilbert (spin T t) (velocity T t) 0
      (pulse N Ms α γ₀ T t + internal N Ms (spin T t)) 0 α 0 γ₀ 0 := by
  simp only [Gilbert, pulse, internal, tangent, map_add, map_smul, map_neg, map_sub,
    cross_self_vec, J_sq_tangent _ _ (spin_unit T t) (spin_tangent T t),
    map_zero, smul_zero, sub_zero, add_zero, add_neg_cancel_right]
  rw [smul_smul, neg_mul, mul_inv_cancel₀ hγ]
  module

theorem normal_orth (θ : ℝ) : ⟪meridian θ, normal⟫ = 0 := by
  rw [← cross_forward θ, real_inner_comm, J_orth_left]

theorem normal_sq : ⟪normal, normal⟫ = 1 := by
  rw [← cross_forward 0, J_inner _ _ _ (meridian_norm 0), orthogonal, forward_sq,
    zero_mul, sub_zero]

theorem frame_norm (θ a b : ℝ) : ‖a • normal + b • forward θ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hn : ⟪normal, forward θ⟫ = 0 := by rw [← cross_forward θ, J_orth]
  have hn' : ⟪forward θ, normal⟫ = 0 := by rw [real_inner_comm, hn]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hn, hn', normal_sq, forward_sq]
  ring

theorem resolve_bisector (θ : ℝ) :
    bisector = sin θ • meridian θ + cos θ • forward θ := by
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) • bisector := by rw [sin_sq_add_cos_sq, one_smul]
    _ = _ := by unfold meridian forward; module

theorem act_meridian (N : Demag) (θ : ℝ) :
    N.act (meridian θ) =
      N.Nz • meridian θ + (N.offset * sin θ) • bisector -
        (N.gap / 2 * sin θ) • normal := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [Demag.act, Matrix.mulVec_diagonal, meridian, bisector, normal, pole,
      Demag.offset, Demag.gap, smul_eq_mul] <;> ring

theorem resolve_demag (N : Demag) (θ : ℝ) :
    N.act (meridian θ) =
      (N.Nz + N.offset * sin θ ^ 2) • meridian θ +
      (-(N.gap / 2 * sin θ)) • normal +
      (N.offset * sin θ * cos θ) • forward θ := by
  rw [act_meridian, resolve_bisector θ]
  module

theorem quadratic_meridian (N : Demag) (θ : ℝ) :
    ⟪meridian θ, N.act (meridian θ)⟫ = N.Nz + N.offset * sin θ ^ 2 := by
  rw [resolve_demag]
  simp only [inner_add_right, real_inner_smul_right, normal_orth, orthogonal, meridian_sq]
  ring

theorem tangent_demag (N : Demag) (θ : ℝ) :
    tangent (meridian θ) (N.act (meridian θ)) =
      (-(N.gap / 2 * sin θ)) • normal + (N.offset * sin θ * cos θ) • forward θ := by
  rw [tangent, quadratic_meridian, resolve_demag]
  abel

theorem energy_ends (N : Demag) (μ₀ Ms V : ℝ) {T : ℝ} (hT : 0 < T) :
    energy N μ₀ Ms V (spin T 0) = μ₀ * Ms ^ 2 * V / 2 * N.Nz ∧
    energy N μ₀ Ms V (spin T T) = μ₀ * Ms ^ 2 * V / 2 * N.Nz := by
  simp [energy, spin, quadratic_meridian, div_mul_cancel₀ π hT.ne']

theorem energy_change (N : Demag) (μ₀ Ms V : ℝ) {T : ℝ} (hT : 0 < T) :
    energy N μ₀ Ms V (spin T T) - energy N μ₀ Ms V (spin T 0) = 0 := by
  exact sub_eq_zero.mpr ((energy_ends N μ₀ Ms V hT).2.trans (energy_ends N μ₀ Ms V hT).1.symm)

/-- Tangential component expansion in the oriented moving frame. -/
theorem pulse_frame (N : Demag) (Ms α γ₀ T t : ℝ) :
    pulse N Ms α γ₀ T t =
      (γ₀⁻¹ * (π / T) - Ms * (N.gap / 2) * sin (π / T * t)) • normal +
      (α * (γ₀⁻¹ * (π / T)) - (-Ms * N.offset) * sin (π / T * t) *
        cos (π / T * t)) • forward (π / T * t) := by
  rw [pulse, spin, velocity, map_smul, cross_forward, tangent_demag]
  module

theorem pulse_transverse (N : Demag) (Ms α γ₀ T t : ℝ) :
    ⟪spin T t, pulse N Ms α γ₀ T t⟫ = 0 := by
  rw [pulse_frame, spin]
  simp only [inner_add_right, real_inner_smul_right, normal_orth, orthogonal, mul_zero,
    add_zero]

theorem pulse_continuous (N : Demag) (Ms α γ₀ T : ℝ) :
    Continuous (pulse N Ms α γ₀ T) := by
  change Continuous (fun t => pulse N Ms α γ₀ T t)
  simp_rw [pulse_frame, forward]
  fun_prop

/-- The integrand in the angle variable, with both components squared. -/
def density (A B C α θ : ℝ) : ℝ :=
  (A - B * sin θ) ^ 2 + (α * A - C * sin θ * cos θ) ^ 2

theorem pulse_norm (N : Demag) {μ₀ : ℝ} (hμ : μ₀ ≠ 0) (Ms α γe T t : ℝ) :
    ‖μ₀ • pulse N Ms α (μ₀ * γe) T t‖ ^ 2 =
      density (γe⁻¹ * (π / T)) (μ₀ * Ms * (N.gap / 2)) (-μ₀ * Ms * N.offset) α
        (π / T * t) := by
  have h : μ₀ * (μ₀ * γe)⁻¹ = γe⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  rw [pulse_frame, smul_add, smul_smul, smul_smul, frame_norm, density]
  rw [mul_sub μ₀, mul_sub μ₀, mul_left_comm μ₀ α]
  simp only [← mul_assoc, h]
  ring

end MicromagneticDynamicsLaw.Ellipsoid
