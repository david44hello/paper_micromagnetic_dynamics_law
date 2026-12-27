-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.RotateHallAxes
public import MicromagneticDynamicsLaw.SkyrmionNeutral

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.RotateHall

open Skyrmion

/-- Signed angle from the actual drive to the velocity. For a nonzero drive
the longitudinal dot product is strictly positive by the force law below.
At zero drive this function is set to zero and has no directional meaning. -/
def angle (f v : Plane) : ℝ := Real.arctan (cross f v / dot f v)

/-- Geometric mean of the absolute Hall tangents in fixed spatial coordinates. -/
def mean (f k v w : Plane) : ℝ :=
  Real.sqrt |Real.tan (angle f v) * Real.tan (angle k w)|

theorem longitudinal_pos {D : Tensor} {α g : ℝ} {v f : Plane}
    (hD : D.Pos) (hα : 0 < α) (hf : f ≠ 0) (h : Force D α g v f) : 0 < dot f v := by
  have hn : v ≠ 0 := by
    intro he
    apply hf
    rw [← h, he]
    ext <;> simp [Tensor.act, eps]
  have e : dot f v = α * D.quad v := by
    rw [← h]
    simp only [Tensor.quad, eps, dot, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  exact mul_pos hα (hD.quad_pos hn)

namespace Axes

variable (U : Axes) {a b : ℝ} {f k v w : Plane} {D : Tensor}

theorem angle_coords (f v : Plane) : angle (U.coords f) (U.coords v) = angle f v := by
  rw [angle, coords_dot, coords_cross]
  rfl

theorem angle_first (ha : a ≠ 0) (h : f = a • U.e₁) (v : Plane) :
    angle f v = firstAngle (U.coords v) := by
  rw [← U.angle_coords, h, coords_first]
  simp only [angle, cross, dot, firstAngle, zero_mul, sub_zero, add_zero, mul_div_mul_left _ _ ha]

theorem angle_second (hb : b ≠ 0) (h : k = b • U.e₂) (w : Plane) :
    angle k w = secondAngle (U.coords w) := by
  rw [← U.angle_coords, h, coords_second]
  simp only [angle, cross, dot, secondAngle, zero_mul, zero_sub, zero_add, ← mul_neg,
    mul_div_mul_left _ _ hb]

theorem mean_coords (ha : a ≠ 0) (hb : b ≠ 0) (hf : f = a • U.e₁) (hk : k = b • U.e₂)
    (v w : Plane) : mean f k v w = hallMean (U.coords v) (U.coords w) := by
  rw [mean, U.angle_first ha hf, U.angle_second hb hk]
  rfl

theorem eigenvalues {d₁ d₂ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : f = a • U.e₁) (hk : k = b • U.e₂)
    (h₁ : D.act f = d₁ • f) (h₂ : D.act k = d₂ • k) :
    (U.tensor D).xx = d₁ ∧ (U.tensor D).yy = d₂ := by
  have e₁ := congrArg U.coords h₁
  have e₂ := congrArg U.coords h₂
  rw [coords_act, coords_smul, hf, coords_first] at e₁
  rw [coords_act, coords_smul, hk, coords_second] at e₂
  have x := congrArg Prod.fst e₁
  have y := congrArg Prod.snd e₂
  simp [Tensor.act, smul_eq_mul] at x y
  exact ⟨x.resolve_right ha, y.resolve_right hb⟩

end Axes


/-- The charged law uses the true directions of the two forces, in either
sense on their respective axes. The first eigenvalue need not be the larger. -/
structure HallLaw (D : Tensor) (α Q h d₁ d₂ : ℝ) (f k v w : Plane) : Prop where
  positive : 0 < d₁ ∧ 0 < d₂
  product : d₁ * d₂ = D.det
  forward : 0 < dot f v ∧ 0 < dot k w
  first : Real.tan (angle f v) = -gyro Q h / (α * d₂)
  second : Real.tan (angle k w) = -gyro Q h / (α * d₁)
  identity : mean f k v w = 4 * Real.pi * |Q| * h / (α * Real.sqrt D.det)
  bound : mean f k v w ≤ 1 / α
  equality : mean f k v w = 1 / α ↔ D.det = (gyro Q h) ^ 2
  excess : 1 / α < |Real.tan (angle f v)| ↔ d₂ < 4 * Real.pi * |Q| * h
  soft : d₂ ≤ d₁ → |Real.tan (angle k w)| ≤ 1 / α
  isotropic : d₁ = d₂ → |Real.tan (angle f v)| ≤ 1 / α ∧ |Real.tan (angle k w)| ≤ 1 / α

/-- Apply the diagonal Hall law to a conjugated *integrated* Gram matrix.
A positive spin density has already been divided out of each drive. -/
theorem hall_of_frame {A : Gram} {α Q h a b : ℝ} {f k v w : Plane}
    (U : Axes) (hU : U.Principal A.D)
    (hp : A.PSD) (hα : 0 < α) (hh : 0 < h) (hQ : Q ≠ 0) (hg : A.g = gyro Q h)
    (ha : a ≠ 0) (hb : b ≠ 0) (hf : f = a • U.e₁) (hk : k = b • U.e₂)
    (hv : Force A.D α A.g v f) (hw : Force A.D α A.g w k) :
    HallLaw A.D α Q h (U.tensor A.D).xx (U.tensor A.D).yy f k v w := by
  have hD := hp.pos (hg.symm ▸ gyro_ne hQ hh)
  have hT := U.pos hD
  have hv' := U.force_iff.mp hv
  have hw' := U.force_iff.mp hw
  rw [hf, U.coords_first] at hv'
  rw [hk, U.coords_second] at hw'
  have hl : f ≠ 0 := by
    intro hz
    have he : U.coords f = (a, 0) := by rw [hf, Axes.coords_first]
    simp [hz, Axes.coords, dot, ha.symm] at he
  have hr : k ≠ 0 := by
    intro hz
    have he : U.coords k = (0, b) := by rw [hk, Axes.coords_second]
    simp [hz, Axes.coords, dot, hb.symm] at he
  have hu := U.psd hp
  have hm := hu.hall hα hh hQ hg hU ha hb hv' hw'
  simp only [Axes.gram, Axes.det_tensor, ← U.mean_coords ha hb hf hk] at hm
  have h₁ : Real.tan (angle f v) = -A.g / (α * (U.tensor A.D).yy) := by
    rw [U.angle_first ha hf, (hv'.first hα hT hU ha).2]
  have h₂ : Real.tan (angle k w) = -A.g / (α * (U.tensor A.D).xx) := by
    rw [U.angle_second hb hk, (hw'.second hα hT hU hb).2]
  have hs (ho : (U.tensor A.D).yy ≤ (U.tensor A.D).xx) :
      |Real.tan (angle k w)| ≤ 1 / α := by
    have he := U.eigenvalues_det hU
    have hsq : |A.g| ≤ (U.tensor A.D).xx := by
      apply le_of_sq_le_sq _ hT.1.le
      rw [sq_abs, sq (U.tensor A.D).xx]
      exact hp.bp.trans (he ▸ mul_le_mul_of_nonneg_left ho hT.1.le)
    rw [h₂, abs_div, abs_neg, abs_of_pos (mul_pos hα hT.1),
      div_le_div_iff₀ (mul_pos hα hT.1) hα, one_mul, mul_comm |A.g|]
    exact mul_le_mul_of_nonneg_left hsq hα.le
  refine ⟨⟨hT.1, hT.yy⟩, U.eigenvalues_det hU,
    ⟨longitudinal_pos hD hα hl hv, longitudinal_pos hD hα hr hw⟩,
    by rw [h₁, hg], by rw [h₂, hg], hm.1, hm.2.1, hm.2.2, ?_, hs, ?_⟩
  · rw [U.angle_first ha hf, hv'.exceeds_iff hα hT hU ha, hg, gyro_abs hh]
  · intro hi
    rw [U.angle_first ha hf]
    exact ⟨hu.isotropic hα hT hU hi ha hv', hs hi.ge⟩

/-- Orthogonal eigenvector drives in the original coordinate system. The
oriented frame is constructed internally, even for repeated eigenvalues. -/
theorem signed_hall {A : Gram} {α Q h d₁ d₂ : ℝ} {f k v w : Plane}
    (hp : A.PSD) (hα : 0 < α) (hh : 0 < h) (hQ : Q ≠ 0) (hg : A.g = gyro Q h)
    (hf : f ≠ 0) (hk : k ≠ 0) (ho : dot f k = 0)
    (h₁ : A.D.act f = d₁ • f) (h₂ : A.D.act k = d₂ • k)
    (hv : Force A.D α A.g v f) (hw : Force A.D α A.g w k) :
    HallLaw A.D α Q h d₁ d₂ f k v w := by
  have he : cross f (A.D.act f) = 0 := by rw [h₁]; simp [cross, smul_eq_mul]; ring
  obtain ⟨U, hU, a, b, ha, hb, hf', hk'⟩ := Axes.of_drives hf hk he ho
  obtain ⟨hx, hy⟩ := U.eigenvalues ha.ne' hb hf' hk' h₁ h₂
  rw [← hx, ← hy]
  exact hall_of_frame U hU hp hα hh hQ hg ha.ne' hb hf' hk' hv hw


/-- The neutral response in laboratory and principal coordinates. The exact
off-axis test involves the drive components, not the periods of a cell. -/
structure NeutralLaw (D : Tensor) (α : ℝ) (f v : Plane) : Prop where
  inverse : v = (α * D.det)⁻¹ • D.adj.act f
  forward : f ≠ 0 → 0 < dot f v
  tangent : f ≠ 0 → Real.tan (angle f v) = -cross f (D.act f) / D.adj.quad f
  zero_iff : f ≠ 0 → (angle f v = 0 ↔ cross f (D.act f) = 0)
  axis : f ≠ 0 → ∀ d : ℝ, D.act f = d • f → angle f v = 0
  components : ∀ U : Axes, U.Principal D →
    U.coords v = ((U.coords f).1 / (α * (U.tensor D).xx),
      (U.coords f).2 / (α * (U.tensor D).yy)) ∧
    (cross f v ≠ 0 ↔ (U.tensor D).xx ≠ (U.tensor D).yy ∧
      (U.coords f).1 ≠ 0 ∧ (U.coords f).2 ≠ 0)

theorem neutral {D : Tensor} {α : ℝ} {f v : Plane}
    (hD : D.Pos) (hα : 0 < α) (hv : Force D α 0 v f) : NeutralLaw D α f v := by
  have hn : α * D.det ≠ 0 := (mul_pos hα hD.2).ne'
  have hi : v = (α * D.det)⁻¹ • D.adj.act f := by
    have he : D.adj.act f = (α * D.det) • v := by
      rw [← hv, zero_smul, sub_zero]
      ext <;> simp [Tensor.adj, Tensor.act, Tensor.det, smul_eq_mul] <;> ring
    rw [he, inv_smul_smul₀ hn]
  have hc : cross f v = (α * D.det)⁻¹ * (-cross f (D.act f)) := by
    rw [hi]
    simp only [cross, Tensor.adj, Tensor.act, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hd : dot f v = (α * D.det)⁻¹ * D.adj.quad f := by
    rw [hi]
    simp only [dot, Tensor.quad, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have ht : Real.tan (angle f v) = -cross f (D.act f) / D.adj.quad f := by
    rw [angle, Real.tan_arctan, hc, hd, mul_div_mul_left _ _ (inv_ne_zero hn)]
  have hz : angle f v = 0 ↔ cross f (D.act f) = 0 := by
    constructor
    · intro h
      by_cases hf : f = 0
      · simp [hf, cross]
      rw [h, Real.tan_zero] at ht
      have he := (div_eq_iff (hD.adj.quad_pos hf).ne').mp ht.symm
      simpa using he
    · intro h
      simp [angle, hc, h]
  refine ⟨hi, fun hf => longitudinal_pos hD hα hf hv, fun _ => ht, fun _ => hz, ?_, ?_⟩
  · intro _ d he
    rw [hz, he]
    simp [cross, smul_eq_mul]
    ring
  · intro U hU
    have e := Skyrmion.neutral_drift (U.pos hD) hU hα (U.force_iff.mp hv)
    rw [U.coords_cross] at e
    exact e

/-- A nonzero determinant suffices for a Gram tensor. -/
theorem pos_of_nonsingular {A : Gram} (hp : A.PSD) (hd : A.D.det ≠ 0) : A.D.Pos := by
  have he := lt_of_le_of_ne ((sq_nonneg _).trans hp.bp) (Ne.symm hd)
  refine ⟨lt_of_le_of_ne hp.xx ?_, he⟩
  intro h
  unfold Tensor.det at he
  rw [← h] at he
  linarith [sq_nonneg A.D.xy]

end MicromagneticDynamicsLaw.RotateHall
