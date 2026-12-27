-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsSlab

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix
namespace MicromagneticDynamicsLaw.Degree
open MicromagneticDynamicsLaw.Dynamics Complex

namespace Hopf

abbrev V := MicromagneticDynamicsLaw.Dynamics.Spin
abbrev S := EuclideanSpace ℂ (Fin 2)

/-! ## Pauli matrices acting on a two-component complex vector -/

def act (a : V) (s : S) : S := WithLp.toLp 2
  ![(a 2 : ℂ) * s 0 + (a 0 - I * a 1) * s 1,
    (a 0 + I * a 1) * s 0 - a 2 * s 1]

def σ : V →L[ℝ] S →L[ℝ] S :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ act
      (by intro a b s; ext i; fin_cases i <;> simp [act] <;> ring)
      (by intro r a s; ext i; fin_cases i <;> simp [act, Complex.real_smul] <;> ring)
      (by intro a s u; ext i; fin_cases i <;> simp [act] <;> ring)
      (by intro r a s; ext i; fin_cases i <;> simp [act, Complex.real_smul] <;> ring)
      )).toContinuousLinearMap

theorem σ_apply (a : V) (s : S) : σ a s = act a s := rfl

theorem σ_smul (a : V) (c : ℂ) (s : S) : σ a (c • s) = c • σ a s := by
  ext i
  fin_cases i <;> simp [σ_apply, act] <;> ring

theorem pairing (s u : S) : ⟪s,u⟫_ℂ = conj (s 0) * u 0 + conj (s 1) * u 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

theorem hermitian (a : V) (s u : S) : ⟪σ a s,u⟫_ℂ = ⟪s,σ a u⟫_ℂ := by
  simp [pairing, σ_apply, act]
  ring

/-- The orientation is fixed by the positive imaginary multiple of the cross product. -/
theorem product (a b : V) (s : S) :
    σ a (σ b s) = (⟪a,b⟫_ℝ : ℂ) • s + I • σ (spinCross a b) s := by
  have hcross : spinCross a b = WithLp.toLp 2 (WithLp.ofLp a ⨯₃ WithLp.ofLp b) := rfl
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [σ_apply, act, hcross, spin_dot, dotProduct, Fin.sum_univ_succ, crossProduct] <;>
    ring

theorem square (a : V) (s : S) : σ a (σ a s) = ((‖a‖ ^ 2 : ℝ) : ℂ) • s := by
  have he : spinCross a a = 0 := by
    apply WithLp.ofLp_injective
    rw [spinCross_apply, cross_self]
    rfl
  rw [product, real_inner_self_eq_norm_sq, he, map_zero]
  simp

theorem norm_act (a : V) (s : S) : ‖σ a s‖ = ‖a‖ * ‖s‖ := by
  have h := hermitian a s (σ a s)
  rw [square, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' := congrArg Complex.re h
  simp [sq] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [mul_pow]; simpa only [sq] using h')

def orth (s : S) : S := WithLp.toLp 2 ![-conj (s 1), conj (s 0)]

theorem orth_act (a : V) (s : S) : σ a (orth s) = -orth (σ a s) := by
  ext i
  fin_cases i <;> simp [σ_apply, act, orth] <;> ring

theorem split (s u : S) (hs : ‖s‖ = 1) :
    ⟪s,u⟫_ℂ • s + ⟪orth s,u⟫_ℂ • orth s = u := by
  have h : ⟪s,u⟫_ℂ • s + ⟪orth s,u⟫_ℂ • orth s = ⟪s,s⟫_ℂ • u := by
    rw [pairing s s]
    ext i
    fin_cases i <;> simp [pairing, orth] <;> ring
  rw [h, inner_self_eq_norm_sq_to_K, hs]
  simp

/-- Twice the orthogonal projection onto the positive eigenline. -/
theorem projection {a : V} {s : S} (hs : ‖s‖ = 1) (he : σ a s = s) (u : S) :
    u + σ a u = (2 * ⟪s,u⟫_ℂ) • s := by
  have h : σ a (orth s) = -orth s := by rw [orth_act, he]
  conv_lhs => rw [← split s u hs]
  rw [map_add, σ_smul, σ_smul, he, h, smul_neg, two_mul, add_smul]
  abel

/-- Expectation of the Pauli operator in a unit positive eigenvector. -/
theorem expectation {a : V} {s : S} (hs : ‖s‖ = 1) (he : σ a s = s) (b : V) :
    ⟪s,σ b s⟫_ℂ = (⟪a,b⟫_ℝ : ℂ) := by
  have hx : spinCross b a = -spinCross a b := by
    apply WithLp.ofLp_injective
    rw [spinCross_apply, ← cross_anticomm]
    rfl
  have h : σ a (σ b s) + σ b (σ a s) = (⟪a,b⟫_ℝ : ℂ) • s + (⟪a,b⟫_ℝ : ℂ) • s := by
    rw [product, product, hx, map_neg, show (-σ (spinCross a b)) s = -σ (spinCross a b) s from rfl, smul_neg,
      real_inner_comm b a]
    abel
  have h' := congrArg (fun w => ⟪s,w⟫_ℂ) h
  rw [inner_add_right, ← hermitian, he, inner_add_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hs] at h'
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  simpa [two_mul] using h'

theorem curvature {a : V} {s : S} (hs : ‖s‖ = 1) (he : σ a s = s) (b c : V) :
    (⟪σ b s,σ c s⟫_ℂ).im = triple a b c := by
  rw [hermitian, product, inner_add_right, inner_smul_right, inner_smul_right,
    expectation hs he, inner_self_eq_norm_sq_to_K, hs]
  simp [triple]

theorem fixed {a : V} (ha : ‖a‖ = 1) (s : S) :
    σ a (s + σ a s) = s + σ a s := by
  rw [map_add, square, ha]
  simp [add_comm]

theorem initial {a : V} (ha : ‖a‖ = 1) : ∃ s : S, ‖s‖ = 1 ∧ σ a s = s := by
  have hex : ∃ s : S, s + σ a s ≠ 0 := by
    by_contra! h
    have h₀ := congrArg (fun s : S => (s 0).re) (h (WithLp.toLp 2 ![1,0]))
    have h₁ := congrArg (fun s : S => (s 1).re) (h (WithLp.toLp 2 ![0,1]))
    simp [σ_apply,act] at h₀ h₁
    linarith
  obtain ⟨s,hs⟩ := hex
  refine ⟨‖s + σ a s‖⁻¹ • (s + σ a s), ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)
  · rw [map_smul, fixed ha]

theorem step_ne {a b : V} {s : S} (hs : ‖s‖ = 1) (he : σ a s = s)
    (hab : ‖a-b‖ < 2) : s + σ b s ≠ 0 := by
  intro hz
  have h := norm_act (a-b) s
  rw [map_sub, show ((σ a - σ b) s) = σ a s - σ b s from rfl, he,
    eq_neg_of_add_eq_zero_right hz, sub_neg_eq_add, ← two_smul ℝ,
    norm_smul, hs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

end Hopf

end MicromagneticDynamicsLaw.Degree
