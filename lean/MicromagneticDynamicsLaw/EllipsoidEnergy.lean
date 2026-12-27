-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.EllipsoidField

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real WithLp
open scoped RealInnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Ellipsoid

variable {N : Demag} {μ₀ Ms V T : ℝ}

theorem energy_coordinates (N : Demag) (μ₀ Ms V : ℝ) (m : Vec) :
    energy N μ₀ Ms V m = μ₀ * Ms ^ 2 * V / 2 *
      (N.Nx * (m 0 * m 0) + N.Ny * (m 1 * m 1) + N.Nz * (m 2 * m 2)) := by
  rw [energy, dot_three]
  congr 1
  simp [Demag.act, Matrix.mulVec_diagonal]
  ring

/-- Energy chain rule for every differentiable uniform spin path. -/
theorem energy_derivative (N : Demag) (μ₀ Ms V : ℝ) {m : ℝ → Vec} {v : Vec} {t : ℝ}
    (hm : HasDerivAt m v t) :
    HasDerivAt (fun s => energy N μ₀ Ms V (m s))
      (-(μ₀ * Ms * V) * ⟪v, internal N Ms (m t)⟫) t := by
  have h (i : Fin 3) : HasDerivAt (fun s => m s i) (v i) t := by
    let p : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
    exact p.hasFDerivAt.comp_hasDerivAt t hm
  have hx := ((h 0).mul (h 0)).const_mul N.Nx
  have hy := ((h 1).mul (h 1)).const_mul N.Ny
  have hz := ((h 2).mul (h 2)).const_mul N.Nz
  simp_rw [energy_coordinates]
  convert (((hx.add hy).add hz).const_mul (μ₀ * Ms ^ 2 * V / 2)) using 1
  simp [internal, dot_three, Demag.act, Matrix.mulVec_diagonal, smul_eq_mul]
  ring

/-- Rotation of the spin alone about the z-axis. -/
def rotate (φ : ℝ) (m : Vec) : Vec :=
  cos φ • m + sin φ • J pole m + ((1 - cos φ) * m 2) • pole

theorem rotate_zero (m : Vec) : rotate 0 m = m := by simp [rotate]

theorem rotate_norm (φ : ℝ) (m : Vec) : ‖rotate φ m‖ = ‖m‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, dot_three, dot_three]
  simp [rotate, J_apply, cross_apply, pole, smul_eq_mul]
  linear_combination (m 0 ^ 2 + m 1 ^ 2) * sin_sq_add_cos_sq φ

theorem rotate_derivative (m : Vec) :
    HasDerivAt (fun φ => rotate φ m) (J pole m) 0 := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have hz := ((hc.const_sub 1).mul_const (m 2)).smul_const pole
  have h := ((hc.smul_const m).add (hs.smul_const (J pole m))).add hz
  simpa only [sin_zero, cos_zero, neg_zero, zero_mul, zero_smul, zero_add, one_smul,
    add_zero] using! h

/-- The axial derivative of the internal energy in the uniform model. -/
def torque (N : Demag) (μ₀ Ms V : ℝ) (m : Vec) : ℝ :=
  -(μ₀ * Ms * V) * ⟪J pole m, internal N Ms m⟫

theorem torque_derivative (N : Demag) (μ₀ Ms V : ℝ) (m : Vec) :
    HasDerivAt (fun φ => energy N μ₀ Ms V (rotate φ m)) (torque N μ₀ Ms V m) 0 := by
  simpa only [rotate_zero, torque] using energy_derivative N μ₀ Ms V (rotate_derivative m)

theorem torque_formula (N : Demag) (μ₀ Ms V : ℝ) (m : Vec) :
    torque N μ₀ Ms V m = μ₀ * Ms ^ 2 * V * N.gap * m 0 * m 1 := by
  simp [torque, internal, dot_three, Demag.act, Matrix.mulVec_diagonal, J_apply, cross_apply,
    pole, Demag.gap, smul_eq_mul]
  ring

theorem spin_half (hT : 0 < T) : spin T (T / 2) = bisector := by
  have h : π / T * (T / 2) = π / 2 := by field_simp
  simp [spin, h, meridian]

theorem torque_half (N : Demag) (μ₀ Ms V : ℝ) (hT : 0 < T) :
    torque N μ₀ Ms V (spin T (T / 2)) = μ₀ * Ms ^ 2 * V * (N.Ny - N.Nx) / 2 := by
  rw [torque_formula, spin_half hT]
  simp [bisector, Demag.gap, mul_assoc, ← sq, q_sq]
  ring

theorem torque_half_pos (hN : N.Nx < N.Ny) (hμ : 0 < μ₀) (hM : 0 < Ms)
    (hV : 0 < V) (hT : 0 < T) : 0 < torque N μ₀ Ms V (spin T (T / 2)) := by
  rw [torque_half N μ₀ Ms V hT]
  have hd := sub_pos.mpr hN
  positivity

/-- Spin-rotation invariance already fails on a unit spin of the reversal. -/
theorem breaks_symmetry (hN : N.Nx < N.Ny) (hμ : 0 < μ₀) (hM : 0 < Ms)
    (hV : 0 < V) (hT : 0 < T) :
    ∃ φ : ℝ, energy N μ₀ Ms V (rotate φ (spin T (T / 2))) ≠
      energy N μ₀ Ms V (spin T (T / 2)) := by
  by_contra! h
  have he : (fun φ => energy N μ₀ Ms V (rotate φ (spin T (T / 2)))) =
      fun _ : ℝ => energy N μ₀ Ms V (spin T (T / 2)) := funext h
  have hd := torque_derivative N μ₀ Ms V (spin T (T / 2))
  rw [he] at hd
  exact (torque_half_pos hN hμ hM hV hT).ne' (hd.unique (hasDerivAt_const _ _))

end MicromagneticDynamicsLaw.Ellipsoid
