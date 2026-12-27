-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Vectors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

/-- In-plane component of the unit vector of azimuth π/4. -/
def q : ℝ := (√2)⁻¹

theorem q_sq : q ^ 2 = 1 / 2 := by
  rw [q, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

def bisector : Vec := toLp 2 ![q, q, 0]
def normal : Vec := toLp 2 ![q, -q, 0]
def pole : Vec := toLp 2 ![0, 0, 1]

/-- Unit spin and increasing-angle tangent on the π/4 meridian. -/
def meridian (θ : ℝ) : Vec := sin θ • bisector - cos θ • pole
def forward (θ : ℝ) : Vec := cos θ • bisector + sin θ • pole

theorem dot_three (v w : Vec) :
    ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  rw [dot_eq, dotProduct, Fin.sum_univ_three]

@[simp] theorem bisector_sq : ⟪bisector, bisector⟫ = 1 := by
  rw [dot_three]
  norm_num [bisector, ← sq, q_sq]

@[simp] theorem pole_sq : ⟪pole, pole⟫ = 1 := by rw [dot_three]; simp [pole]
@[simp] theorem bisector_pole : ⟪bisector, pole⟫ = 0 := by simp [dot_three, bisector, pole]
@[simp] theorem pole_bisector : ⟪pole, bisector⟫ = 0 := by rw [real_inner_comm, bisector_pole]

theorem meridian_sq (θ : ℝ) : ⟪meridian θ, meridian θ⟫ = 1 := by
  simp only [meridian, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, bisector_sq, bisector_pole, pole_bisector, pole_sq]
  linear_combination sin_sq_add_cos_sq θ

theorem meridian_norm (θ : ℝ) : ‖meridian θ‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, meridian_sq, Real.sqrt_one]

theorem forward_sq (θ : ℝ) : ⟪forward θ, forward θ⟫ = 1 := by
  simp only [forward, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, bisector_sq, bisector_pole, pole_bisector, pole_sq]
  linear_combination sin_sq_add_cos_sq θ

theorem orthogonal (θ : ℝ) : ⟪meridian θ, forward θ⟫ = 0 := by
  simp only [meridian, forward, inner_sub_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, bisector_sq, bisector_pole, pole_bisector, pole_sq]
  ring

/-- The order of the two horizontal components fixes the sign of the cost reduction. -/
theorem cross_forward (θ : ℝ) : J (meridian θ) (forward θ) = normal := by
  apply ofLp_injective 2
  rw [J_apply, cross_apply]
  funext i
  fin_cases i <;> simp [meridian, forward, bisector, pole, normal, smul_eq_mul]
  · linear_combination q * sin_sq_add_cos_sq θ
  · linear_combination -q * sin_sq_add_cos_sq θ

def spin (T t : ℝ) : Vec := meridian (π / T * t)
def velocity (T t : ℝ) : Vec := (π / T) • forward (π / T * t)

theorem spin_derivative (T t : ℝ) : HasDerivAt (spin T) (velocity T t) t := by
  have h : HasDerivAt (fun s : ℝ => π / T * s) (π / T) t := by
    simpa using (hasDerivAt_id' t).const_mul (π / T)
  convert (h.sin.smul_const bisector).sub (h.cos.smul_const pole) using 1
  · rfl
  unfold velocity forward
  module

theorem spin_unit (T t : ℝ) : ‖spin T t‖ = 1 := meridian_norm _

theorem spin_tangent (T t : ℝ) : ⟪spin T t, velocity T t⟫ = 0 := by
  simp [spin, velocity, real_inner_smul_right, orthogonal]

theorem spin_start (T : ℝ) : spin T 0 = -pole := by
  simp [spin, meridian]

theorem spin_end {T : ℝ} (hT : 0 < T) : spin T T = pole := by
  simp [spin, div_mul_cancel₀ π hT.ne', meridian]

end MicromagneticDynamicsLaw.Ellipsoid
