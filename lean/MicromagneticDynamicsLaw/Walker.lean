-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Fourier
public import MicromagneticDynamicsLaw.Vectors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Walker

open Real MicromagneticDynamicsLaw.Fourier WithLp
open scoped Matrix

def ex : Vec := EuclideanSpace.single 0 1
def ey : Vec := EuclideanSpace.single 1 1
def ez : Vec := EuclideanSpace.single 2 1
def radial (a : ℝ) := cos a • ex + sin a • ey
def lateral (a : ℝ) := -sin a • ex + cos a • ey
def wall (y a : ℝ) := sech y • radial a - tanh y • ez
def eta (y a : ℝ) := sech y • lateral a
def meridian (y a : ℝ) := (tanh y * sech y) • radial a + (sech y)^2 • ez

lemma wall_unit (y a : ℝ) : ‖wall y a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, dot_eq, Matrix.vec3_dotProduct]
  simp [wall, radial, ex, ey, ez, EuclideanSpace.single]
  linear_combination (sech y)^2 * Real.sin_sq_add_cos_sq a + sech_sq y

lemma eta_sq (y a : ℝ) : ‖eta y a‖ ^ 2 = sech y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot_eq, Matrix.vec3_dotProduct]
  simp [eta, lateral, ex, ey, EuclideanSpace.single]
  linear_combination (sech y)^2 * Real.sin_sq_add_cos_sq a

theorem rotate (y a : ℝ) : J (wall y a) ez = -eta y a := by
  ext i
  change (ofLp (J _ _)) i = _
  rw [J_apply]
  fin_cases i <;> simp [wall, eta, lateral, radial, ex, ey, ez, EuclideanSpace.single,
    cross_apply]

lemma eta_tangent (y a : ℝ) : ⟪wall y a, eta y a⟫ = 0 := by
  rw [← neg_neg (eta y a), ← rotate, inner_neg_right, real_inner_comm, J_orth_left, neg_zero]

theorem rotate_eta (y a : ℝ) : J (wall y a) (eta y a) = meridian y a := by
  rw [← neg_neg (eta y a), ← rotate, map_neg, J_sq _ _ (wall_unit _ _), neg_neg,
    tangent, dot_eq, Matrix.vec3_dotProduct]
  simp [wall, radial, ex, ey, ez, EuclideanSpace.single, meridian, sech_sq]
  module

lemma rotate_meridian (y a : ℝ) : J (wall y a) (meridian y a) = -eta y a := by
  rw [← rotate_eta, J_sq_tangent _ _ (wall_unit _ _) (eta_tangent _ _)]

lemma meridian_sq (y a : ℝ) : ‖meridian y a‖ ^ 2 = sech y ^ 2 := by
  rw [← rotate_eta, norm_J_sq _ _ (wall_unit _ _) (eta_tangent _ _), eta_sq]

lemma radial_derivative (a : ℝ) : HasDerivAt radial (lateral a) a := by
  simpa [radial, lateral] using!
    ((hasDerivAt_cos a).smul_const ex).add ((hasDerivAt_sin a).smul_const ey)

lemma wall_derivative {y a : ℝ → ℝ} {v w t : ℝ}
    (hy : HasDerivAt y v t) (ha : HasDerivAt a w t) :
    HasDerivAt (fun s => wall (y s) (a s))
      (w • eta (y t) (a t) - v • meridian (y t) (a t)) t := by
  have hh := (((Fourier.sech_deriv _).comp t hy).smul ((radial_derivative (a t)).scomp t ha)).sub
    (((tanh_deriv _).comp t hy).smul_const ez)
  apply hh.congr_deriv
  simp only [eta, meridian, Function.comp_apply]
  module

/-- Homogeneous azimuth, with dimensionless position y = x/Δ - αωt. -/
def family (Δ α ω x t : ℝ) := wall (x/Δ - α * ω * t) (ω*t)

def velocity (α ω y a : ℝ) := ω • eta y a + (α * ω) • meridian y a

theorem family_dt (Δ α ω x t : ℝ) :
    HasDerivAt (family Δ α ω x)
      (velocity α ω (x/Δ - α*ω*t) (ω*t)) t := by
  have hy := ((hasDerivAt_id' t).const_mul (α * ω)).const_sub (x/Δ)
  have ha := (hasDerivAt_id' t).const_mul ω
  simpa [family, velocity, neg_smul] using! wall_derivative hy ha

theorem family_dx (Δ α ω x t : ℝ) :
    HasDerivAt (fun r => family Δ α ω r t)
      (-(1 / Δ) • meridian (x/Δ - α*ω*t) (ω*t)) x := by
  have hy := ((hasDerivAt_id' x).div_const Δ).sub_const (α*ω*t)
  simpa [family] using! wall_derivative hy (hasDerivAt_const x (ω*t))

/-- Gilbert dynamics with an arbitrary longitudinal component of the
effective field parallel to the spin. -/
theorem precessing (α ω γ H k y a : ℝ) (hw : (1 + α^2) * ω = γ * H) :
    Gilbert (wall y a) (velocity α ω y a) 0 (H • ez + k • wall y a) 0 α 0 γ 0 := by
  have hz : J (wall y a) (wall y a) = 0 := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    exact cross_self _
  simp only [Gilbert, velocity, map_add, map_smul, map_zero, hz, smul_zero,
    add_zero, rotate, rotate_eta, rotate_meridian]
  rw [smul_neg, neg_smul, smul_neg, neg_neg, ← mul_smul γ H, ← hw]
  module

end MicromagneticDynamicsLaw.Walker
