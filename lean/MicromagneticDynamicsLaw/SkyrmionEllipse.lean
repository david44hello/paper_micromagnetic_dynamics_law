-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionGram

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open Filter Topology

/-- Left side of the adiabatic velocity ellipse, with b = g / α.
The mixed term is signed by the orientation of the topological charge. -/
def ellipse (D : Tensor) (g b : ℝ) (u v : Plane) : ℝ :=
  b^2 * D.quad (v - u) + g^2 * D.quad v - (D.det + g^2) * b * cross u v

def region (D : Tensor) (g b : ℝ) (u : Plane) : Set Plane :=
  {v | ellipse D g b u v ≤ 0}

/-- Planar rigid Thiele equation in the absence of pinning or applied force. -/
def Thiele (D : Tensor) (b : ℝ) (u v : Plane) : Prop :=
  D.act v = b • eps (v - u)

/-- Explicit solution of the rigid equation, including at BP equality. -/
def thieleVelocity (D : Tensor) (b : ℝ) (u : Plane) : Plane :=
  (D.det + b^2)⁻¹ • (b^2 • u - b • eps (D.act u))

variable {D : Tensor} {g b α : ℝ} {u v : Plane}

theorem thiele_iff (hD : D.Pos) :
    Thiele D b u v ↔ v = thieleVelocity D b u := by
  have hp : 0 < D.det + b^2 := add_pos_of_pos_of_nonneg hD.2 (sq_nonneg _)
  constructor
  · intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp [Tensor.act, eps, smul_eq_mul] at hx hy
    unfold thieleVelocity
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [← mul_right_inj' hp.ne', mul_inv_cancel_left₀ hp.ne']
      simp [Tensor.det, Tensor.act, eps, smul_eq_mul]
      linear_combination D.yy * hx + (b - D.xy) * hy
    · rw [← mul_right_inj' hp.ne', mul_inv_cancel_left₀ hp.ne']
      simp [Tensor.det, Tensor.act, eps, smul_eq_mul]
      linear_combination -(D.xy + b) * hx + D.xx * hy
  · rintro rfl
    unfold Thiele thieleVelocity
    ext <;> simp [eps, Tensor.act, smul_eq_mul] <;> field_simp <;> unfold Tensor.det <;> ring

/-- The difference from a rigid solution controls the ellipse exactly at rank drop. -/
theorem ellipse_split (D : Tensor) (g b : ℝ) (u v : Plane) :
    ellipse D g b u v =
      D.adj.quad (b • eps (v - u) - D.act v) +
        (D.det - g^2) * (b * cross u v - D.quad v) := by
  simp [ellipse, Tensor.quad, Tensor.act, Tensor.det, Tensor.adj, eps, dot, cross, smul_eq_mul]
  ring

theorem Thiele.work (h : Thiele D b u v) : D.quad v = b * cross u v := by
  unfold Tensor.quad
  rw [show D.act v = _ from h]
  simp [dot, cross, eps, smul_eq_mul]
  ring

theorem Thiele.level (h : Thiele D b u v) (g : ℝ) : ellipse D g b u v = 0 := by
  rw [ellipse_split, ← h.work, show D.act v = _ from h]
  simp

theorem region_rank_drop (hD : D.Pos) (hd : D.det = g^2) :
    region D g b u = {thieleVelocity D b u} := by
  ext v
  change ellipse D g b u v ≤ 0 ↔ v = thieleVelocity D b u
  rw [← thiele_iff hD]
  constructor
  · rw [ellipse_split, hd, sub_self, zero_mul, add_zero]
    exact fun he ↦ (sub_eq_zero.mp (hD.adj.eq_zero he)).symm
  · exact fun h ↦ (h.level g).le

theorem ellipse_continuous (D : Tensor) (g b : ℝ) (u : Plane) :
    Continuous (ellipse D g b u) := by
  unfold ellipse Tensor.quad dot Tensor.act cross
  fun_prop

theorem region_closed (D : Tensor) (g b : ℝ) (u : Plane) : IsClosed (region D g b u) :=
  isClosed_le (ellipse_continuous D g b u) continuous_const

theorem region_strict (hD : D.Pos) (hg : g ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0)
    (hv : v ∈ region D g b u) : 0 < b * cross u v := by
  have hp : 0 < b^2 * D.quad (v - u) + g^2 * D.quad v := by
    by_cases hz : v = 0
    · subst v
      rw [Tensor.quad_zero, mul_zero, add_zero, zero_sub]
      exact mul_pos (sq_pos_of_ne_zero hb) (hD.quad_pos (neg_ne_zero.mpr hu))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hD.quad_nonneg _))
        (mul_pos (sq_pos_of_ne_zero hg) (hD.quad_pos hz))
  have hle := sub_nonpos.mp (show ellipse D g b u v ≤ 0 from hv)
  have hp' := hp.trans_le hle
  rw [mul_assoc] at hp'
  exact pos_of_mul_pos_right hp' (add_nonneg hD.2.le (sq_nonneg _))

theorem zero_excluded (hD : D.Pos) (hg : g ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) :
    (0 : Plane) ∉ region D g b u := by
  intro h
  simpa [cross] using region_strict hD hg hb hu h


/-- Every point at level zero is on the topological boundary, even for a
singleton region. Perturb in both directions of the first coordinate. -/
theorem level_mem_frontier (hD : D.Pos) (hg : g ≠ 0) (hv : ellipse D g b u v = 0) :
    v ∈ frontier (region D g b u) := by
  refine ⟨subset_closure (show v ∈ region D g b u from hv.le), ?_⟩
  intro hi
  have hn : ∀ᶠ w in 𝓝 v, w ∈ region D g b u := mem_interior_iff_mem_nhds.mp hi
  have tp : Tendsto (fun r : ℝ ↦ (v.1 + r, v.2)) (𝓝[>] 0) (𝓝 v) := by
    simpa [ContinuousWithinAt] using (((continuous_const (y := v.1)).add continuous_id).prodMk
      (continuous_const (y := v.2))).continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0)
  have tm : Tendsto (fun r : ℝ ↦ (v.1 - r, v.2)) (𝓝[>] 0) (𝓝 v) := by
    simpa [ContinuousWithinAt] using (((continuous_const (y := v.1)).sub continuous_id).prodMk
      (continuous_const (y := v.2))).continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0)
  have hr0 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨r, hr, hp, hm⟩ := (hr0.and
    ((tp.eventually hn).and (tm.eventually hn))).exists
  have hsum : ellipse D g b u (v.1 + r, v.2) + ellipse D g b u (v.1 - r, v.2) =
      2 * ellipse D g b u v + 2 * (b^2 + g^2) * D.xx * r^2 := by
    simp [ellipse, Tensor.quad, Tensor.act, cross, dot]
    ring
  have hle := add_nonpos (show ellipse D g b u (v.1 + r, v.2) ≤ 0 from hp)
    (show ellipse D g b u (v.1 - r, v.2) ≤ 0 from hm)
  rw [hsum, hv, mul_zero, zero_add] at hle
  have hr' : 0 < r := hr
  have hx := hD.1
  exact (by positivity : 0 < 2 * (b^2 + g^2) * D.xx * r^2).not_ge hle

theorem rigid_boundary (hD : D.Pos) (hg : g ≠ 0) (b : ℝ) (u : Plane) :
    thieleVelocity D b u ∈ frontier (region D g b u) :=
  level_mem_frontier hD hg (((thiele_iff hD).mpr rfl).level g)

/-- Stationary point of the quadratic polynomial defining the ellipse. -/
def center (D : Tensor) (g b : ℝ) (u : Plane) : Plane :=
  (b^2 + g^2)⁻¹ • (b^2 • u - (b * (D.det + g^2) / (2 * D.det)) • eps (D.act u))

/-- Completing the square identifies the entire velocity region as a tensor ball.
The squared radius is proportional to the square of the Gram determinant. -/
theorem ellipse_center (hD : D.Pos) (hg : g ≠ 0) (b : ℝ) (u v : Plane) :
    ellipse D g b u v = (b^2 + g^2) * D.quad (v - center D g b u) -
      b^2 * (D.det - g^2)^2 * D.quad u / (4 * D.det * (b^2 + g^2)) := by
  have hd := hD.2
  have hk : 0 < b^2 + g^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hg)
  simp [ellipse, center, Tensor.quad, Tensor.act, dot, eps, cross, smul_eq_mul]
  field_simp
  unfold Tensor.det
  ring

theorem center_interior (hD : D.Pos) (hg : g ≠ 0) (hb : b ≠ 0)
    (hu : u ≠ 0) (hd : g^2 < D.det) :
    center D g b u ∈ interior (region D g b u) := by
  apply mem_interior_iff_mem_nhds.mpr
  have he : ellipse D g b u (center D g b u) < 0 := by
    rw [ellipse_center hD hg, sub_self, Tensor.quad_zero, mul_zero, zero_sub, neg_lt_zero]
    have hq := hD.quad_pos hu
    have hdet := hD.2
    have hgap := sub_pos.mpr hd
    positivity
  exact ((ellipse_continuous D g b u).continuousAt.eventually
    (gt_mem_nhds he)).mono fun _ h ↦ le_of_lt h

end MicromagneticDynamicsLaw.Skyrmion
