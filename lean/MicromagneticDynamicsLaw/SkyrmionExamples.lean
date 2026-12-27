-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionSphere
public import MicromagneticDynamicsLaw.SkyrmionDrive

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open WithLp
open scoped RealInnerProductSpace

namespace Examples

/-- A tangent basis at the north pole gives BP equality and the moving
singleton of the adiabatic ellipse. This is local Gram data. -/
theorem north_pole :
    ∃ (F : Frame Spin) (T : Spin), F.D.det = F.g^2 ∧ F.g = 1 ∧
      (F.gram T).Adiabatic 1 (2, 0) ∧ (F.gram T).velocity = (1, 1) ∧
      region F.D F.g (F.g / 1) (2, 0) = {(1, 1)} := by
  let X : Spin := toLp 2 ![1, 0, 0]
  let Y : Spin := toLp 2 ![0, 1, 0]
  let m : Spin := toLp 2 ![0, 0, 1]
  have hm : ‖m‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg m) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
    norm_num [dotProduct, Fin.sum_univ_succ]
  have hx : ⟪m, X⟫ = 0 := by
    norm_num [m, X, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  have hy : ⟪m, Y⟫ = 0 := by
    norm_num [m, Y, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  let F := Spin.frame m X Y hm hx hy
  refine ⟨F, F.rigid (1, 1), ?_⟩
  have hd : F.D = ⟨1, 0, 1⟩ := by
    unfold Frame.D
    norm_num only [F, Spin.frame, X, Y, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Fin.sum_univ_succ, Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.sum_empty]
  have hg : F.g = 1 := by
    change ⟪Spin.rot m X, Y⟫ = 1
    rw [Spin.triple]
    norm_num [m, X, Y, cross_apply, dotProduct, Fin.sum_univ_succ]
  rw [F.gram_rigid, hd, hg]
  let D : Tensor := ⟨1, 0, 1⟩
  have hp : D.Pos := by constructor <;> norm_num [D, Tensor.det]
  have he : D.det = (1 : ℝ)^2 := by norm_num [D, Tensor.det]
  refine ⟨he, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext <;> norm_num [eps, Tensor.act, smul_eq_mul]
  · norm_num [eps, Tensor.act, Tensor.quad, dot, smul_eq_mul]
  · ext <;> norm_num [Gram.velocity, eps, smul_eq_mul]
  · rw [region_rank_drop hp he]
    norm_num [thieleVelocity, Tensor.det, eps, Tensor.act, smul_eq_mul, Prod.ext_iff]

abbrev Six := EuclideanSpace ℝ (Fin 6)

/-- A six-dimensional tangent frame with independent orthogonal time motion. -/
def stretched : Frame Six where
  X := toLp 2 ![2, 0, 0, 0, 0, 0]
  Y := toLp 2 ![0, 1, 0, 1, 0, 0]
  JX := toLp 2 ![0, 2, 0, 0, 0, 0]
  JY := toLp 2 ![-1, 0, -1, 0, 0, 0]
  isoXX := by
    rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
    norm_num [dotProduct, Fin.sum_univ_succ]
  isoXY := by norm_num [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  isoYY := by
    rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
    norm_num [dotProduct, Fin.sum_univ_succ]
  skewX := by norm_num [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  skewY := by norm_num [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  skewXY := by norm_num [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]

def timeVector : Six := toLp 2 ![-7, -7, -3, -7, 2, 2 * Real.sqrt 2]

theorem stretched_data :
    stretched.gram timeVector = ⟨⟨4, 0, 2⟩, 2, (14, 14), (-14, 10), 168⟩ := by
  have he : 2 * Real.sqrt 2 * (2 * Real.sqrt 2) = 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold Frame.gram Frame.D Frame.g
  norm_num only [stretched, timeVector, EuclideanSpace.inner_toLp_toLp, dotProduct,
    Fin.sum_univ_succ, Pi.star_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.sum_empty]
  norm_num [he]

/-- A strictly interior, nonrigid velocity realized by genuine scalar products. -/
theorem strict_interior :
    let A := stretched.gram timeVector
    A.g^2 < A.D.det ∧ A.Adiabatic 1 (12, 0) ∧ A.velocity = (5, 7) ∧
    A.C ≠ A.D.act A.velocity ∧ ellipse A.D A.g (A.g / 1) (12, 0) A.velocity < 0 := by
  rw [stretched_data]
  dsimp only
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Tensor.det, Tensor.act, Gram.velocity, dot, eps, smul_eq_mul, Prod.ext_iff,
      ellipse, Tensor.quad, cross]

end Examples

end MicromagneticDynamicsLaw.Skyrmion
