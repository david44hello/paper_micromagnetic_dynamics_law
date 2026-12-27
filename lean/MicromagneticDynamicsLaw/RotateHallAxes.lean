-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionHall

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.RotateHall

open Skyrmion

/-- A positively oriented orthonormal frame in the original spatial coordinates.
Only the components of integrated quantities will be changed. -/
structure Axes where
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1

namespace Axes

variable (R : Axes)

def e₁ : Plane := (R.c, R.s)
def e₂ : Plane := (-R.s, R.c)

def coords (v : Plane) : Plane := (dot R.e₁ v, dot R.e₂ v)

def world (v : Plane) : Plane := (R.c * v.1 - R.s * v.2, R.s * v.1 + R.c * v.2)

theorem oriented :
    dot R.e₁ R.e₁ = 1 ∧ dot R.e₂ R.e₂ = 1 ∧ dot R.e₁ R.e₂ = 0 ∧ cross R.e₁ R.e₂ = 1 := by
  simp only [e₁, e₂, dot, cross]
  exact ⟨by linarith [R.unit], by linarith [R.unit], by ring, by linarith [R.unit]⟩

@[simp] theorem coords_world (v : Plane) : R.coords (R.world v) = v := by
  apply Prod.ext <;> simp only [coords, dot, e₁, e₂, world] <;>
    linarith only [congrArg (· * v.1) R.unit, congrArg (· * v.2) R.unit]

@[simp] theorem world_coords (v : Plane) : R.world (R.coords v) = v := by
  apply Prod.ext <;> simp only [coords, dot, e₁, e₂, world] <;>
    linarith only [congrArg (· * v.1) R.unit, congrArg (· * v.2) R.unit]

theorem coords_eps (v : Plane) : R.coords (eps v) = eps (R.coords v) := by
  ext <;> simp [coords, e₁, e₂, eps, dot]; ring


theorem coords_dot (v w : Plane) : dot (R.coords v) (R.coords w) = dot v w := by
  simp only [coords, dot, e₁, e₂]
  linear_combination (v.1 * w.1 + v.2 * w.2) * R.unit

theorem coords_cross (v w : Plane) : cross (R.coords v) (R.coords w) = cross v w := by
  simp only [coords, dot, cross, e₁, e₂]
  linear_combination (v.1 * w.2 - v.2 * w.1) * R.unit

theorem coords_smul (a : ℝ) (v : Plane) : R.coords (a • v) = a • R.coords v := by
  ext <;> simp [coords, dot, smul_eq_mul] <;> ring

theorem coords_sub (v w : Plane) : R.coords (v - w) = R.coords v - R.coords w := by
  ext <;> simp [coords, dot] <;> ring

theorem coords_injective : Function.Injective R.coords :=
  Function.LeftInverse.injective R.world_coords

@[simp] theorem coords_first (a : ℝ) : R.coords (a • R.e₁) = (a, 0) := by
  rw [show a • R.e₁ = R.world (a, 0) by ext <;> simp [world, e₁, smul_eq_mul, mul_comm],
    coords_world]

@[simp] theorem coords_second (a : ℝ) : R.coords (a • R.e₂) = (0, a) := by
  rw [show a • R.e₂ = R.world (0, a) by ext <;> simp [world, e₂, smul_eq_mul, mul_comm],
    coords_world]

/-- The symmetric matrix Rᵀ D R, with the columns of R given by the two axes. -/
def tensor (D : Tensor) : Tensor :=
  ⟨D.quad R.e₁, dot R.e₂ (D.act R.e₁), D.quad R.e₂⟩

theorem coords_act (D : Tensor) (v : Plane) :
    R.coords (D.act v) = (R.tensor D).act (R.coords v) := by
  calc
    _ = R.coords (D.act (R.world (R.coords v))) := by rw [world_coords]
    _ = _ := by
      generalize R.coords v = w
      ext <;> simp only [coords, tensor, world, e₁, e₂, Tensor.act, Tensor.quad, dot] <;> ring

@[simp] theorem det_tensor (D : Tensor) : (R.tensor D).det = D.det := by
  simp only [tensor, e₁, e₂, Tensor.det, Tensor.quad, Tensor.act, dot]
  linear_combination ((R.c ^ 2 + R.s ^ 2 + 1) * (D.xx * D.yy - D.xy ^ 2)) * R.unit

theorem quad_coords (D : Tensor) (v : Plane) : (R.tensor D).quad (R.coords v) = D.quad v := by
  rw [Tensor.quad, ← coords_act, coords_dot]
  rfl

theorem pos {D : Tensor} (hD : D.Pos) : (R.tensor D).Pos := by
  refine ⟨hD.quad_pos (v := R.e₁) ?_, by rw [det_tensor]; exact hD.2⟩
  intro h
  have he := R.oriented.1
  simp [h, dot] at he

/-- Conjugation of the integrated force equation is reversible. In particular,
the gyro coefficient keeps its sign. -/
theorem force_iff {D : Tensor} {α g : ℝ} {v f : Plane} :
    Force D α g v f ↔ Force (R.tensor D) α g (R.coords v) (R.coords f) := by
  unfold Force
  rw [← R.coords_injective.eq_iff, coords_sub, coords_smul, coords_smul, coords_act, coords_eps]

def gram (A : Gram) : Gram := ⟨R.tensor A.D, A.g, R.coords A.C, R.coords A.P, A.Dt⟩

theorem form (A : Gram) (a b : Plane) (t u : ℝ) :
    (R.gram A).form (R.coords a) (R.coords b) t u = A.form a b t u := by
  simp only [gram, Gram.form, quad_coords, coords_dot, coords_cross]

theorem psd {A : Gram} (h : A.PSD) : (R.gram A).PSD := by
  intro a b t u
  have e := R.form A (R.world a) (R.world b) t u
  rw [coords_world, coords_world] at e
  rw [e]
  exact h _ _ _ _


/-- In a principal frame the first axis is an eigenvector. Symmetry then
makes the positively oriented perpendicular axis an eigenvector as well. -/
def Principal (D : Tensor) : Prop := (R.tensor D).xy = 0

theorem principal_iff (D : Tensor) :
    R.Principal D ↔ cross R.e₁ (D.act R.e₁) = 0 := by
  have e : (R.tensor D).xy = cross R.e₁ (D.act R.e₁) := by
    simp only [tensor, dot, cross, e₁, e₂]
    ring
  unfold Principal
  rw [e]

theorem eigenvectors {D : Tensor} (h : R.Principal D) :
    D.act R.e₁ = (R.tensor D).xx • R.e₁ ∧
    D.act R.e₂ = (R.tensor D).yy • R.e₂ := by
  have h₁ : R.coords R.e₁ = (1, 0) := by simpa using R.coords_first 1
  have h₂ : R.coords R.e₂ = (0, 1) := by simpa using R.coords_second 1
  unfold Principal at h
  constructor
  · apply R.coords_injective
    rw [coords_act, coords_first, h₁]
    simp [Tensor.act, h]
  · apply R.coords_injective
    rw [coords_act, coords_second, h₂]
    simp [Tensor.act, h]

theorem principal_of_eigen {D : Tensor} {d : ℝ} (h : D.act R.e₁ = d • R.e₁) :
    R.Principal D := by
  rw [principal_iff, h]
  simp [cross, smul_eq_mul]
  ring

theorem eigenvalues_det {D : Tensor} (h : R.Principal D) :
    (R.tensor D).xx * (R.tensor D).yy = D.det := by
  unfold Principal at h
  simpa [Tensor.det, h] using R.det_tensor D

/-- Construct an oriented frame starting on any prescribed nonzero ray. -/
theorem along {v : Plane} (hv : v ≠ 0) : ∃ R : Axes, ∃ a : ℝ, 0 < a ∧ v = a • R.e₁ := by
  have hq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_cases h : v.1 = 0
    · have hh : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
      simpa [h] using sq_pos_of_ne_zero hh
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  let a := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr hq
  have hu : (v.1 / a) ^ 2 + (v.2 / a) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), one_mul]
    exact (Real.sq_sqrt hq.le).symm
  refine ⟨⟨_, _, hu⟩, a, ha, ?_⟩
  ext <;> simp only [e₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp

theorem principal_of_multiple {D : Tensor} {v : Plane} {a : ℝ} (ha : a ≠ 0)
    (hv : v = a • R.e₁) (he : cross v (D.act v) = 0) : R.Principal D := by
  rw [principal_iff]
  apply (mul_eq_zero.mp (show a ^ 2 * cross R.e₁ (D.act R.e₁) = 0 from ?_)).resolve_left
    (pow_ne_zero _ ha)
  rw [← he, hv]
  simp only [cross, Tensor.act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Normalizing the first drive fixes the orientation. The second drive can
point in either sense along the perpendicular axis. -/
theorem of_drives {D : Tensor} {f k : Plane} (hf : f ≠ 0) (hk : k ≠ 0)
    (he : cross f (D.act f) = 0) (ho : dot f k = 0) :
    ∃ R : Axes, R.Principal D ∧ ∃ a b : ℝ, 0 < a ∧ b ≠ 0 ∧ f = a • R.e₁ ∧ k = b • R.e₂ := by
  obtain ⟨U, a, ha, h⟩ := along hf
  have h₀ : dot U.e₁ k = 0 := by
    apply (mul_eq_zero.mp (show a * dot U.e₁ k = 0 from ?_)).resolve_left ha.ne'
    rw [← ho, h]
    simp [dot, smul_eq_mul]
    ring
  have h₂ : k = (U.coords k).2 • U.e₂ := by
    apply U.coords_injective
    rw [U.coords_second]
    exact Prod.ext h₀ rfl
  refine ⟨U, U.principal_of_multiple ha.ne' h he, a, _, ha, ?_, h, h₂⟩
  intro hz
  apply hk
  simpa [hz] using h₂

/-- Swap the principal directions while preserving orientation. -/
def quarter : Axes := ⟨-R.s, R.c, by rw [neg_sq, add_comm, R.unit]⟩

theorem quarter_tensor (D : Tensor) :
    R.quarter.tensor D = ⟨(R.tensor D).yy, -(R.tensor D).xy, (R.tensor D).xx⟩ := by
  simp only [tensor, quarter, e₁, e₂, dot, Tensor.quad, Tensor.act, Tensor.mk.injEq]
  constructor
  · trivial
  constructor <;> ring


/-- Every real symmetric planar tensor has an oriented principal frame.
The explicit eigenvector covers nonzero mixed entry, including equal diagonals. -/
theorem exists_principal (D : Tensor) : ∃ U : Axes, U.Principal D := by
  by_cases h : D.xy = 0
  · refine ⟨⟨1, 0, by norm_num⟩, ?_⟩
    simp [Principal, tensor, e₁, e₂, dot, Tensor.act, h]
  let d := D.yy - D.xx
  let r := Real.sqrt (d ^ 2 + 4 * D.xy ^ 2)
  let v : Plane := (2 * D.xy, d + r)
  have hs : r ^ 2 = d ^ 2 + 4 * D.xy ^ 2 := Real.sq_sqrt (by positivity)
  have hn : v ≠ 0 := fun e => (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) h) (congrArg Prod.fst e)
  obtain ⟨U, a, ha, hv⟩ := along hn
  refine ⟨U, U.principal_of_multiple ha.ne' hv ?_⟩
  simp only [v, cross, Tensor.act]
  unfold d at hs ⊢
  linear_combination -D.xy * hs

/-- Order the axes with the larger eigenvalue first, including repeated
eigenvalues and rank loss. -/
theorem exists_ordered (D : Tensor) :
    ∃ U : Axes, U.Principal D ∧ (U.tensor D).yy ≤ (U.tensor D).xx := by
  obtain ⟨U, hU⟩ := exists_principal D
  rcases le_total (U.tensor D).yy (U.tensor D).xx with h | h
  · exact ⟨U, hU, h⟩
  · refine ⟨U.quarter, ?_⟩
    unfold Principal at *
    simp only [quarter_tensor, hU, neg_zero, h, and_self]

/-- Spectral decomposition in the positive case, with both physical
eigenvectors, ordered positive eigenvalues and their product. -/
theorem diagonalize {D : Tensor} (hD : D.Pos) :
    ∃ U : Axes, ∃ d₁ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ d₁ ∧ d₁ * d₂ = D.det ∧
      U.tensor D = ⟨d₁, 0, d₂⟩ ∧ D.act U.e₁ = d₁ • U.e₁ ∧ D.act U.e₂ = d₂ • U.e₂ := by
  obtain ⟨U, h, ho⟩ := exists_ordered D
  refine ⟨U, _, _, (U.pos hD).yy, ho, U.eigenvalues_det h, ?_, U.eigenvectors h⟩
  unfold Principal at h
  rw [← h]

end Axes

end MicromagneticDynamicsLaw.RotateHall
