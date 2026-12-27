-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionTangent

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

/-! Range and sharp Schur bounds in paired real coordinates.
No continuity of the solution map at a singular matrix is required. -/

namespace Tensor

/-- In dimension two, annihilating the kernel suffices for membership in the range.
The zero tensor is included. -/
theorem range_of_perp {D : Tensor} {v : Plane}
    (hp : ∀ z, D.act z = 0 → dot z v = 0) : ∃ x, D.act x = v := by
  by_cases hd : D.det = 0
  · unfold det at hd
    by_cases hx : D.xx = 0
    · have hxy : D.xy = 0 := by rw [hx] at hd; nlinarith
      have hv := hp (1, 0) (by simp [act, hx, hxy])
      simp [dot] at hv
      by_cases hy : D.yy = 0
      · have hw := hp (0, 1) (by simp [act, hy, hxy])
        simp [dot] at hw
        exact ⟨0, by ext <;> simp [act, hv, hw]⟩
      · exact ⟨(0, v.2 / D.yy), by ext <;> simp [act, hxy, hv, mul_div_cancel₀ _ hy]⟩
    · have hv := hp (-D.xy, D.xx) (by
        ext <;> simp [act] <;> linarith)
      refine ⟨(v.1 / D.xx, 0), ?_⟩
      unfold dot at hv
      ext <;> simp [act] <;> field_simp
      linarith
  · refine ⟨D.det⁻¹ • D.adj.act v, ?_⟩
    ext <;> simp [act, adj, smul_eq_mul] <;> field_simp <;> unfold det <;> ring

end Tensor

namespace Gram

variable {A : Gram} {x y : Plane}

/-- Real and imaginary parts of G(x+i y) = C-i P. -/
def Solves (A : Gram) (x y : Plane) : Prop :=
  A.D.act x - A.g • eps y = A.C ∧ A.D.act y + A.g • eps x = -A.P

def value (A : Gram) (x y : Plane) : ℝ := dot x A.C - dot y A.P

theorem Solves.remainder (hs : A.Solves x y) :
    A.form (-x) (-y) 1 0 = A.Dt - A.value x y := by
  have he := congrArg Neg.neg hs.2
  rw [neg_neg] at he
  unfold form value
  rw [← hs.1, ← he]
  simp [Tensor.quad, dot, Tensor.act, eps, cross, smul_eq_mul]
  ring

/-- The floor holds for every preimage of the last column, hence in particular
for the one selected by a generalized inverse on the range. -/
theorem PSD.schur (h : A.PSD) (hs : A.Solves x y) : A.value x y ≤ A.Dt :=
  sub_nonneg.mp (hs.remainder ▸ h (-x) (-y) 1 0)

private theorem affine_zero {m d : ℝ} (h : ∀ k : ℝ, 0 ≤ k * m + d) : m = 0 := by
  by_contra hn
  have hh := h ((-d - 1) / m)
  rw [div_mul_cancel₀ _ hn] at hh
  linarith

theorem PSD.orthogonal (h : A.PSD) {z : Plane} (hz : A.D.act z = 0) :
    dot z A.C = 0 ∧ dot z A.P = 0 := by
  have hz' : A.D.quad z = 0 := by simp [Tensor.quad, hz, dot]
  have hq (k : ℝ) : A.D.quad (k • z) = 0 := by
    rw [show A.D.quad (k • z) = k^2 * A.D.quad z by
      simp [Tensor.quad, dot, Tensor.act, smul_eq_mul]; ring, hz', mul_zero]
  constructor
  · apply affine_zero (d := A.Dt)
    intro k
    have he := h ((k / 2) • z) 0 1 0
    rw [form, hq] at he
    convert he using 1
    simp [dot, cross, smul_eq_mul]
    ring
  · apply affine_zero (d := A.Dt)
    intro k
    have he := h 0 ((-k / 2) • z) 1 0
    rw [form, hq] at he
    convert he using 1
    simp [dot, cross, smul_eq_mul]
    ring

theorem PSD.real_range (h : A.PSD) :
    (∃ x, A.D.act x = A.C) ∧ (∃ y, A.D.act y = A.P) :=
  ⟨Tensor.range_of_perp fun _ hz ↦ (h.orthogonal hz).1,
   Tensor.range_of_perp fun _ hz ↦ (h.orthogonal hz).2⟩

theorem PSD.neutral (h : A.PSD) (hg : A.g = 0)
    (hc : A.D.act x = A.C) (hp : A.D.act y = A.P) :
    dot A.C x + dot A.P y ≤ A.Dt := by
  have hs : A.Solves x (-y) := by
    unfold Solves
    rw [hg, zero_smul, zero_smul, sub_zero, add_zero, hc, ← hp]
    exact ⟨rfl, by ext <;> simp [Tensor.act] <;> ring⟩
  convert h.schur hs using 1
  simp [value, dot]
  ring

/-- Neutral Schur split for any inverse on the range of the real tensor,
including when its rank is one or zero. -/
theorem PSD.neutral_inverse (h : A.PSD) (hg : A.g = 0)
    (B : Plane → Plane) (hb : ∀ z, A.D.act (B (A.D.act z)) = A.D.act z) :
    dot A.C (B A.C) + dot A.P (B A.P) ≤ A.Dt := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h.real_range
  exact h.neutral hg (by rw [← hx, hb]) (by rw [← hy, hb])

theorem PSD.neutral_full (h : A.PSD) (hg : A.g = 0) (hd : 0 < A.D.det) :
    A.D.adj.quad A.C / A.D.det + A.D.adj.quad A.P / A.D.det ≤ A.Dt := by
  have he := h.cleared
  simp only [numerator, Gram.gap, hg, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_mul, sub_zero] at he
  rw [← add_div, div_le_iff₀ hd, mul_comm A.Dt]
  exact he

theorem full_solution (A : Gram) (hd : A.gap ≠ 0) :
    A.Solves (A.gap⁻¹ • (A.D.adj.act A.C - A.g • eps A.P))
      (-A.gap⁻¹ • (A.D.adj.act A.P + A.g • eps A.C)) := by
  constructor <;> ext <;> simp [Tensor.act, Tensor.adj, eps, smul_eq_mul] <;>
    field_simp <;> unfold gap Tensor.det <;> ring

/-- Range membership for the complex spatial Gram block at every rank. -/
theorem PSD.range (h : A.PSD) : ∃ x y, A.Solves x y := by
  by_cases hd : A.gap = 0
  · by_cases hg : A.g = 0
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h.real_range
      refine ⟨x, -y, ?_⟩
      unfold Solves
      rw [hg, zero_smul, zero_smul, sub_zero, add_zero, hx, ← hy]
      exact ⟨rfl, by ext <;> simp [Tensor.act] <;> ring⟩
    · have hf := A.flux_velocity hg
      have hr := h.rank_drop hg hf (sub_eq_zero.mp hd)
      refine ⟨A.velocity, 0, ?_⟩
      unfold Solves
      rw [← hr, show A.P = _ from hf]
      simp [Tensor.act, eps]
  · exact ⟨_, _, A.full_solution hd⟩

end Gram

namespace Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact Schur error in the Hilbert space, for every solution of the Gram equations. -/
theorem schur_residual (F : Frame H) (T : H) {x y : Plane} (hs : (F.gram T).Solves x y) :
    (F.gram T).Dt - (F.gram T).value x y = ‖F.combination x y + T‖^2 := by
  rw [← hs.remainder, F.form_real, one_smul]
  have he : F.combination (-x) (-y) - T = -(F.combination x y + T) := by
    simp [combination]
    abel
  rw [he, norm_neg]

theorem schur_eq_iff (F : Frame H) (T : H) {x y : Plane} (hs : (F.gram T).Solves x y) :
    (F.gram T).value x y = (F.gram T).Dt ↔ F.combination x y = -T := by
  rw [eq_comm, ← sub_eq_zero, F.schur_residual T hs, sq_eq_zero_iff, norm_eq_zero,
    add_eq_zero_iff_eq_neg]

end Frame


namespace Gram

theorem Solves.same_value {A : Gram} {x y p q : Plane}
    (h : A.Solves x y) (k : A.Solves p q) : A.value x y = A.value p q := by
  calc
    A.value x y = dot x (A.D.act p - A.g • eps q) + dot y (A.D.act q + A.g • eps p) := by
      rw [k.1, k.2]
      simp [value, dot]
      ring
    _ = dot p (A.D.act x - A.g • eps y) + dot q (A.D.act y + A.g • eps x) := by
      simp [dot, Tensor.act, eps, smul_eq_mul]
      ring
    _ = A.value p q := by rw [h.1, h.2]; simp [value, dot]; ring

end Gram

namespace Frame

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem solves_of_combination (F : Frame H) {T : H} {x y : Plane}
    (he : F.combination x y = -T) : (F.gram T).Solves x y := by
  have he' : T = -F.combination x y := by rw [he, neg_neg]
  rw [he']
  constructor <;> ext <;>
    simp only [gram, D, g, Tensor.act, eps, smul_eq_mul, combination,
      inner_neg_right, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
      inner_add_right, real_inner_smul_right, ← real_inner_comm F.Y F.X,
      ← real_inner_comm F.X F.JX, ← real_inner_comm F.Y F.JY, ← real_inner_comm F.JY F.X,
      ← real_inner_comm F.Y F.JX, ← real_inner_comm F.JY F.JX, F.isoXX, F.isoXY, F.isoYY,
      F.skewX, F.skewY, F.skewXY] <;> ring

/-- Equality is equivalent to membership of the negative time derivative
in the real span of the spatial derivatives and their quarter turns. -/
theorem equality_iff_span (F : Frame H) (T : H) {x y : Plane} (hs : (F.gram T).Solves x y) :
    (F.gram T).value x y = (F.gram T).Dt ↔ ∃ p q, F.combination p q = -T := by
  refine ⟨fun h ↦ ⟨x, y, (F.schur_eq_iff T hs).mp h⟩, ?_⟩
  rintro ⟨p, q, he⟩
  have hk := F.solves_of_combination he
  exact (hs.same_value hk).trans ((F.schur_eq_iff T hk).mpr he)

end Frame

end MicromagneticDynamicsLaw.Skyrmion
