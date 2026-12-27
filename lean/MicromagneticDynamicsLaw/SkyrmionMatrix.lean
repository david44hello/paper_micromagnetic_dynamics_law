-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionRange

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

open Matrix
open scoped ComplexOrder

namespace Gram

/-- The complex spatial Gram matrix. -/
def G (A : Gram) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A.D.xx, (A.D.xy : ℂ) + A.g * Complex.I;
     (A.D.xy : ℂ) - A.g * Complex.I, A.D.yy]

def w (A : Gram) : Fin 2 → ℂ :=
  ![(A.C.1 : ℂ) - A.P.1 * Complex.I, (A.C.2 : ℂ) - A.P.2 * Complex.I]

/-- Full Hermitian matrix with last column (w, Dt). -/
def matrix (A : Gram) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![A.D.xx, (A.D.xy : ℂ) + A.g * Complex.I, A.w 0;
     (A.D.xy : ℂ) - A.g * Complex.I, A.D.yy, A.w 1;
     star (A.w 0), star (A.w 1), A.Dt]

variable {A : Gram}

theorem form_complex (A : Gram) (z : Fin 3 → ℂ) :
    star z ⬝ᵥ (A.matrix *ᵥ z) =
    (A.form ((z 0).re, (z 1).re) ((z 0).im, (z 1).im) (z 2).re (z 2).im : ℂ) := by
  apply Complex.ext <;>
    simp [matrix, w, mulVec, dotProduct, Fin.sum_univ_succ, pow_two, form,
      Tensor.quad, Tensor.act, dot, cross] <;> ring

theorem PSD.matrix_pos (h : A.PSD) : A.matrix.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec_of_complex.mpr
  intro z
  rw [form_complex]
  exact Complex.nonneg_iff.mpr ⟨h _ _ _ _, rfl⟩

theorem PSD.spatial_pos (h : A.PSD) : A.G.PosSemidef := by
  have he : A.G = A.matrix.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  exact h.matrix_pos.submatrix _

def combine (x y : Plane) : Fin 2 → ℂ :=
  ![(x.1 : ℂ) + y.1 * Complex.I, (x.2 : ℂ) + y.2 * Complex.I]

theorem Solves.complex {x y : Plane} (h : A.Solves x y) :
    A.G *ᵥ combine x y = A.w := by
  have he := congrArg Neg.neg h.2
  rw [neg_neg] at he
  unfold w
  rw [← h.1, ← he]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [G, combine, mulVec, dotProduct, Fin.sum_univ_succ, Tensor.act, eps, smul_eq_mul] <;>
    ring

theorem PSD.w_mem_range (h : A.PSD) : A.w ∈ LinearMap.range A.G.mulVecLin := by
  obtain ⟨x, y, hs⟩ := h.range
  exact ⟨combine x y, hs.complex⟩

def re (z : Fin 2 → ℂ) : Plane := ((z 0).re, (z 1).re)
def im (z : Fin 2 → ℂ) : Plane := ((z 0).im, (z 1).im)

theorem solves_of_mulVec {z : Fin 2 → ℂ} (hz : A.G *ᵥ z = A.w) :
    A.Solves (re z) (im z) := by
  have hx := congrFun hz 0
  have hy := congrFun hz 1
  rw [Complex.ext_iff] at hx hy
  simp [G, w, mulVec, dotProduct, Fin.sum_univ_succ] at hx hy
  constructor <;> ext <;> simp [re, im, Tensor.act, eps, smul_eq_mul] <;> linarith

theorem real_value (A : Gram) (z : Fin 2 → ℂ) :
    (star A.w ⬝ᵥ z).re = A.value (re z) (im z) := by
  simp [value, dot, re, im, w, dotProduct, Fin.sum_univ_succ]
  ring

/-- Only the generalized inverse identity G B G = G is used. -/
theorem PSD.preimage (h : A.PSD) {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : A.G * B * A.G = A.G) :
    A.G *ᵥ (B *ᵥ A.w) = A.w := by
  obtain ⟨z, hz⟩ := h.w_mem_range
  rw [mulVecLin_apply] at hz
  rw [← hz, mulVec_mulVec, mulVec_mulVec, hB]

theorem PSD.matrix_floor (h : A.PSD) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : A.G * B * A.G = A.G) : (star A.w ⬝ᵥ (B *ᵥ A.w)).re ≤ A.Dt := by
  rw [real_value]
  exact h.schur (solves_of_mulVec (h.preimage hB))

end Gram


namespace Gram

/-- The Schur scalar is real and bounded above also in the complex order. -/
theorem PSD.matrix_schur {A : Gram} (h : A.PSD) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : A.G * B * A.G = A.G) : star A.w ⬝ᵥ (B *ᵥ A.w) ≤ (A.Dt : ℂ) := by
  let z := B *ᵥ A.w
  have he : A.G *ᵥ z = A.w := h.preimage hB
  have hi := (Complex.nonneg_iff.mp (h.spatial_pos.dotProduct_mulVec_nonneg z)).2
  rw [he] at hi
  refine Complex.le_def.mpr ⟨h.matrix_floor hB, ?_⟩
  change (star A.w ⬝ᵥ z).im = 0
  have hconj : (star A.w ⬝ᵥ z).im = -(star z ⬝ᵥ A.w).im := by
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  rw [hconj, ← hi, neg_zero]

end Gram

end MicromagneticDynamicsLaw.Skyrmion
