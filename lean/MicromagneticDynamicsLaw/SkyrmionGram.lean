-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

/-! Real coordinates for the Hermitian Gram form in Theorem 1.3(b).
The sign convention is ε(x,y) = (y,-x), w = C - i P. -/

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) : ℝ := u.1 * v.1 + u.2 * v.2

def cross (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def eps (v : Plane) : Plane := (v.2, -v.1)

/-- The symmetric planar dissipation tensor, in the order xx, xy, yy. -/
structure Tensor where
  xx : ℝ
  xy : ℝ
  yy : ℝ

namespace Tensor

def det (D : Tensor) : ℝ := D.xx * D.yy - D.xy ^ 2

def act (D : Tensor) (v : Plane) : Plane :=
  (D.xx * v.1 + D.xy * v.2, D.xy * v.1 + D.yy * v.2)

def quad (D : Tensor) (v : Plane) : ℝ := dot v (D.act v)

def adj (D : Tensor) : Tensor := ⟨D.yy, -D.xy, D.xx⟩

def Pos (D : Tensor) : Prop := 0 < D.xx ∧ 0 < D.det

theorem Pos.yy {D : Tensor} (h : D.Pos) : 0 < D.yy := by
  have hprod : 0 < D.xx * D.yy := by
    have hd := h.2
    unfold det at hd
    linarith [sq_nonneg D.xy]
  exact pos_of_mul_pos_right hprod h.1.le

theorem Pos.adj {D : Tensor} (h : D.Pos) : D.adj.Pos := by
  refine ⟨h.yy, ?_⟩
  convert h.2 using 1
  simp only [Tensor.adj, det]
  ring

theorem Pos.quad_pos {D : Tensor} (h : D.Pos) {v : Plane} (hv : v ≠ 0) :
    0 < D.quad v := by
  have hsq : D.xx * D.quad v = (D.xx * v.1 + D.xy * v.2)^2 + D.det * v.2^2 := by
    unfold quad dot act det
    ring
  apply pos_of_mul_pos_right _ h.1.le
  rw [hsq]
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun e ↦ hv (Prod.ext e hy)
    simpa [hy] using sq_pos_of_ne_zero (mul_ne_zero h.1.ne' hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.2 (sq_pos_of_ne_zero hy))

@[simp] theorem quad_zero (D : Tensor) : D.quad 0 = 0 := by simp [quad, dot]

theorem Pos.quad_nonneg {D : Tensor} (h : D.Pos) (v : Plane) : 0 ≤ D.quad v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (h.quad_pos hv).le

theorem Pos.eq_zero {D : Tensor} (h : D.Pos) {v : Plane} (hv : D.quad v ≤ 0) : v = 0 :=
  by_contradiction fun hn ↦ (h.quad_pos hn).not_ge hv

end Tensor

/-- The coefficients of the Hermitian Gram matrix with spatial block D + i g ε,
last column (C - i P, Dt), and last row its conjugate transpose. -/
structure Gram where
  D : Tensor
  g : ℝ
  C : Plane
  P : Plane
  Dt : ℝ

namespace Gram

def gap (A : Gram) : ℝ := A.D.det - A.g^2

/-- Real quadratic form on the complex coefficients (a + i b, t + i s). -/
def form (A : Gram) (a b : Plane) (t s : ℝ) : ℝ :=
  A.D.quad a + A.D.quad b - 2 * A.g * cross a b +
    2 * (t * (dot a A.C - dot b A.P) + s * (dot a A.P + dot b A.C)) +
    (t^2 + s^2) * A.Dt

def PSD (A : Gram) : Prop := ∀ a b t s, 0 ≤ A.form a b t s

variable {A : Gram}

theorem PSD.xx (h : A.PSD) : 0 ≤ A.D.xx := by
  simpa [form, Tensor.quad, dot, Tensor.act, cross] using h (1, 0) 0 0 0

theorem PSD.yy (h : A.PSD) : 0 ≤ A.D.yy := by
  simpa [form, Tensor.quad, dot, Tensor.act, cross] using h (0, 1) 0 0 0

theorem PSD.dt (h : A.PSD) : 0 ≤ A.Dt := by
  simpa [form, cross, dot] using h 0 0 1 0

/-- A quadratic test that also works when the leading coefficient vanishes. -/
private theorem quadratic_test {d n r : ℝ}
    (hd : 0 ≤ d) (h : ∀ k : ℝ, 0 ≤ d * n * k^2 - 2 * n * k + r) : n ≤ d * r := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    rw [zero_mul]
    by_contra! hn
    have hh := h ((r + 1) / (2 * n))
    rw [mul_div_cancel₀ _ (by positivity : 2 * n ≠ 0)] at hh
    linarith
  · have hh := mul_nonneg (sq_nonneg d) (h (1 / d))
    have he : d^2 * (d * n * (1 / d)^2 - 2 * n * (1 / d) + r) =
        d * (d * r - n) := by field_simp; ring
    rw [he] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hd)

theorem PSD.bp (h : A.PSD) : A.g^2 ≤ A.D.det := by
  have hh : A.D.xy^2 + A.g^2 ≤ A.D.xx * A.D.yy := by
    apply quadratic_test h.xx
    intro k
    convert h (-k * A.D.xy, 1) (-k * A.g, 0) 0 0 using 1
    simp only [form, Tensor.quad, dot, Tensor.act, cross]
    ring
  unfold Tensor.det
  linarith

theorem PSD.gap (h : A.PSD) : 0 ≤ A.gap := sub_nonneg.mpr h.bp

theorem PSD.pos (h : A.PSD) (hg : A.g ≠ 0) : A.D.Pos := by
  have hd := (sq_pos_of_ne_zero hg).trans_le h.bp
  refine ⟨h.xx.lt_of_ne ?_, hd⟩
  intro he
  unfold Tensor.det at hd
  rw [← he] at hd
  linarith [sq_nonneg A.D.xy]

theorem PSD.bp_sqrt (h : A.PSD) : |A.g| ≤ Real.sqrt A.D.det := by
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h.bp

end Gram


namespace Gram

variable {A : Gram} {v : Plane}

/-- The numerator of w* G⁻¹ w before division by det G. -/
def numerator (A : Gram) : ℝ :=
  A.D.adj.quad A.C + A.D.adj.quad A.P - 2 * A.g * cross A.C A.P

/-- Test the Gram form along the adjugate applied to the actual last column.
This works for positive and zero Gram determinant. -/
theorem PSD.cleared (h : A.PSD) : A.numerator ≤ A.gap * A.Dt := by
  apply quadratic_test h.gap
  intro k
  let a := k • (A.g • eps A.P - A.D.adj.act A.C)
  let b := k • (A.D.adj.act A.P + A.g • eps A.C)
  convert h a b 1 0 using 1
  simp [a, b, form, Gram.gap, numerator, Tensor.quad, Tensor.act, Tensor.adj, Tensor.det,
    dot, cross, eps, smul_eq_mul]
  ring

def Flux (A : Gram) (v : Plane) : Prop := A.P = -A.g • eps v

/-- Unfolded velocity in terms of the two topological pairings. -/
def velocity (A : Gram) : Plane := (A.P.2 / A.g, -A.P.1 / A.g)

theorem flux_velocity (hg : A.g ≠ 0) : A.Flux A.velocity := by
  unfold Flux velocity eps
  ext <;> simp [smul_eq_mul] <;> field_simp

theorem Flux.velocity_eq (h : A.Flux v) (hg : A.g ≠ 0) : A.velocity = v := by
  unfold Flux at h
  unfold velocity
  rw [h]
  ext <;> simp [eps, smul_eq_mul] <;> field_simp

/-- The deformation correlation δC. -/
def delta (A : Gram) (v : Plane) : Plane := A.C - A.D.act v

theorem Flux.split (hv : A.Flux v) :
    A.numerator = A.gap * (A.D.quad v + 2 * dot v (A.delta v)) +
      A.D.adj.quad (A.delta v) := by
  unfold Flux at hv
  unfold numerator
  rw [hv]
  simp [delta, gap, Tensor.det, Tensor.act, Tensor.adj, Tensor.quad, dot, cross, eps,
    smul_eq_mul]
  ring

/-- The full nonrigid floor. The final term is det D times the inverse tensor
quadratic form on δC divided by det G. -/
theorem PSD.decomposition (h : A.PSD) (hv : A.Flux v) (hd : A.g^2 < A.D.det) :
    A.D.quad v + 2 * dot v (A.delta v) + A.D.adj.quad (A.delta v) / A.gap ≤ A.Dt := by
  have hp : 0 < A.gap := sub_pos.mpr hd
  have hc := h.cleared
  rw [hv.split] at hc
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  linarith

/-- No range or pseudoinverse assumption is needed at rank drop. -/
theorem PSD.rank_drop (h : A.PSD) (hg : A.g ≠ 0) (hv : A.Flux v) (hd : A.D.det = A.g^2) :
    A.C = A.D.act v := by
  have hc := h.cleared
  rw [hv.split, show A.gap = 0 from sub_eq_zero.mpr hd, zero_mul, zero_mul, zero_add] at hc
  exact sub_eq_zero.mp ((h.pos hg).adj.eq_zero hc : A.delta v = 0)

/-- The unweighted real translation residual is nonnegative at every rank. -/
theorem PSD.residual (h : A.PSD) (v : Plane) :
    0 ≤ A.Dt - 2 * dot v A.C + A.D.quad v := by
  convert h (-v) 0 1 0 using 1
  simp [form, Tensor.quad, Tensor.act, dot, cross]
  ring

theorem PSD.rigid_floor (h : A.PSD) (hc : A.C = A.D.act v) : A.D.quad v ≤ A.Dt := by
  have hr := h.residual v
  rw [hc, ← Tensor.quad] at hr
  linarith

end Gram

end MicromagneticDynamicsLaw.Skyrmion
