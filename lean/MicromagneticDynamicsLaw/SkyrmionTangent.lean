-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionGram

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- X, Y are the two spatial derivatives and JX, JY are their quarter turns.
Only these four vectors need belong to the ambient real inner product space. -/
structure Frame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  X : H
  Y : H
  JX : H
  JY : H
  isoXX : ⟪JX, JX⟫ = ⟪X, X⟫
  isoXY : ⟪JX, JY⟫ = ⟪X, Y⟫
  isoYY : ⟪JY, JY⟫ = ⟪Y, Y⟫
  skewX : ⟪JX, X⟫ = 0
  skewY : ⟪JY, Y⟫ = 0
  skewXY : ⟪X, JY⟫ = -⟪JX, Y⟫

namespace Frame

/-- Construct the frame in the tangent Hilbert space with orthogonal complex structure J. -/
def ofRotation (J : H →ₗᵢ[ℝ] H) (hJ : ∀ x, J (J x) = -x) (X Y : H) : Frame H :=
  have skew : ∀ x y, ⟪x, J y⟫ = -⟪J x, y⟫ := by
    intro x y
    rw [← J.inner_map_map x (J y), hJ, inner_neg_right]
  have perp : ∀ x, ⟪J x, x⟫ = 0 := by
    intro x
    linarith [skew x x, real_inner_comm x (J x)]
  ⟨X, Y, J X, J Y, J.inner_map_map X X, J.inner_map_map X Y, J.inner_map_map Y Y,
    perp X, perp Y, skew X Y⟩

variable (F : Frame H)

def D : Tensor := ⟨⟪F.X, F.X⟫, ⟪F.X, F.Y⟫, ⟪F.Y, F.Y⟫⟩

def g : ℝ := ⟪F.JX, F.Y⟫

/-- T is the time derivative itself. The last Gram vector is -T. -/
def gram (T : H) : Gram :=
  ⟨F.D, F.g, (-⟪F.X, T⟫, -⟪F.Y, T⟫), (⟪F.JX, T⟫, ⟪F.JY, T⟫), ⟪T, T⟫⟩

def combination (a b : Plane) : H :=
  a.1 • F.X + a.2 • F.Y + b.1 • F.JX + b.2 • F.JY

/-- The real quadratic test is exactly a squared norm. -/
theorem form_real (T : H) (a b : Plane) (t : ℝ) :
    (F.gram T).form a b t 0 = ‖F.combination a b - t • T‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [gram, Gram.form, D, g, Tensor.quad, Tensor.act, dot, cross, combination,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ← real_inner_comm F.Y F.X, ← real_inner_comm F.X F.JX,
    ← real_inner_comm F.Y F.JY, ← real_inner_comm F.JY F.X, ← real_inner_comm F.Y F.JX,
    ← real_inner_comm F.JY F.JX, ← real_inner_comm T F.X, ← real_inner_comm T F.Y,
    ← real_inner_comm T F.JX, ← real_inner_comm T F.JY, F.isoXX, F.isoXY, F.isoYY,
    F.skewX, F.skewY, F.skewXY]
  ring

/-- Full complex PSD via rotation of the test coefficients to a real last coefficient.
The construction does not require extending the tangent rotation off the tangent space. -/
theorem psd (T : H) : (F.gram T).PSD := by
  intro a b t s
  by_cases hz : t = 0 ∧ s = 0
  · rw [hz.1, hz.2, form_real]
    exact sq_nonneg _
  have hr : 0 < t^2 + s^2 := by
    by_cases ht : t = 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (fun e ↦ hz ⟨ht, e⟩))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)
  apply nonneg_of_mul_nonneg_right _ hr
  have he : (t^2 + s^2) * (F.gram T).form a b t s =
      (F.gram T).form (t • a + s • b) (t • b - s • a) (t^2 + s^2) 0 := by
    simp [Gram.form, Tensor.quad, Tensor.act, dot, cross, smul_eq_mul]
    ring
  rw [he, form_real]
  exact sq_nonneg _

theorem bp : |F.g| ≤ Real.sqrt F.D.det := (F.psd 0).bp_sqrt

/-- The normalized tangent residual vanishes precisely at equality in BP. -/
theorem bp_eq_iff (hx : F.X ≠ 0) :
    F.D.det = F.g^2 ↔ F.Y = (F.D.xy / F.D.xx) • F.X + (F.g / F.D.xx) • F.JX := by
  have hp : 0 < F.D.xx := real_inner_self_pos.mpr hx
  let Z := (F.D.xy / F.D.xx) • F.X + (F.g / F.D.xx) • F.JX
  have he : F.D.xx * ‖F.Y - Z‖^2 = F.D.det - F.g^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hp' : 0 < ⟪F.X, F.X⟫ := hp
    simp only [Z, Tensor.det, D, g, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ← real_inner_comm F.Y F.X, ← real_inner_comm F.X F.JX, ← real_inner_comm F.Y F.JX,
      F.isoXX, F.skewX]
    field_simp
    ring
  rw [← sub_eq_zero, ← he, mul_eq_zero, or_iff_right hp.ne', sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

end Frame


namespace Frame

variable (F : Frame H) (T : H) (v : Plane)

/-- Rigid time derivative at a specified velocity. -/
def rigid (v : Plane) : H := -(v.1 • F.X + v.2 • F.Y)

theorem gram_rigid :
    F.gram (F.rigid v) = ⟨F.D, F.g, F.D.act v, -F.g • eps v, F.D.quad v⟩ := by
  unfold gram
  congr 1
  · ext <;> simp only [D, Tensor.act, rigid, inner_neg_right, inner_add_right,
      real_inner_smul_right, ← real_inner_comm F.Y F.X] <;> ring
  · ext <;> simp [eps, rigid, inner_add_right, real_inner_smul_right, F.skewX, F.skewY,
      ← real_inner_comm F.JY F.X, F.skewXY, g, smul_eq_mul] <;> ring
  · simp only [D, Tensor.quad, Tensor.act, dot, rigid, inner_neg_left, inner_neg_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ← real_inner_comm F.Y F.X]
    ring

theorem residual_eq :
    (F.gram T).Dt - 2 * dot v (F.gram T).C + F.D.quad v = ‖F.rigid v - T‖^2 := by
  have he := F.form_real T (-v) 0 1
  have hc : F.combination (-v) 0 = F.rigid v := by simp [combination, rigid, add_comm]
  rw [hc, one_smul] at he
  rw [← he]
  simp [Gram.form, gram, Tensor.quad, Tensor.act, dot, cross]
  ring

/-- Exact rigidity criterion. Correlation equality alone allows orthogonal time motion. -/
theorem rigid_iff : T = F.rigid v ↔
    (F.gram T).C = F.D.act v ∧ (F.gram T).Dt = F.D.quad v := by
  constructor
  · rintro rfl
    rw [F.gram_rigid]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hc, ht⟩
    have he := F.residual_eq T v
    rw [hc, ht, ← Tensor.quad] at he
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith :
      ‖F.rigid v - T‖^2 = 0)))).symm

theorem rigid_velocity (hg : F.g ≠ 0) : (F.gram (F.rigid v)).velocity = v := by
  rw [gram_rigid]
  exact Gram.Flux.velocity_eq (v := v) rfl hg

/-- At BP equality with nonzero charge the correlation has no deformation part,
even when the time derivative has a component outside the spatial span. -/
theorem rank_drop (hg : F.g ≠ 0) (hd : F.D.det = F.g^2) :
    (F.gram T).C = F.D.act (F.gram T).velocity :=
  (F.psd T).rank_drop hg (Gram.flux_velocity hg) hd

end Frame

end MicromagneticDynamicsLaw.Skyrmion
