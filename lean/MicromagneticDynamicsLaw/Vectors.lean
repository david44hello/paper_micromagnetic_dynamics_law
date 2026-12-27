-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

/-- Physical space with its Euclidean metric. -/
abbrev Vec := EuclideanSpace ℝ (Fin 3)

open WithLp
open scoped Matrix

/-- Cross product with the magnetization in the left slot. -/
def J (m : Vec) : Vec →ₗ[ℝ] Vec :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    ((crossProduct (ofLp m)).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap)

theorem J_apply (m u : Vec) : ofLp (J m u) = ofLp m ⨯₃ ofLp u := rfl

theorem dot_eq (u v : Vec) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem J_cycle (m u v : Vec) : ⟪J m u, v⟫ = ⟪J u v, m⟫ := by
  rw [real_inner_comm, real_inner_comm m (J u v), dot_eq, dot_eq, J_apply, J_apply,
    triple_product_permutation]

theorem J_skew (m u v : Vec) : ⟪J m u, v⟫ = -⟪J m v, u⟫ := by
  rw [J_cycle, J_cycle m v u, dot_eq, dot_eq, J_apply, J_apply, ← cross_anticomm, neg_dotProduct]

@[simp] theorem J_orth (m u : Vec) : ⟪J m u, u⟫ = 0 := by
  rw [real_inner_comm, dot_eq, J_apply, dot_cross_self]

@[simp] theorem J_orth_left (m u : Vec) : ⟪J m u, m⟫ = 0 := by
  rw [real_inner_comm, dot_eq, J_apply, dot_self_cross]

theorem J_inner (m u v : Vec) (hm : ‖m‖ = 1) :
    ⟪J m u, J m v⟫ = ⟪u, v⟫ - ⟪m, v⟫ * ⟪u, m⟫ := by
  rw [dot_eq, J_apply, J_apply, cross_dot_cross, ← dot_eq, ← dot_eq, ← dot_eq, ← dot_eq,
    real_inner_self_eq_norm_sq, hm, one_pow, one_mul]

def tangent (m h : Vec) : Vec := h - ⟪m, h⟫ • m

theorem J_sq (m h : Vec) (hm : ‖m‖ = 1) : J m (J m h) = -tangent m h := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  change ofLp (J m (J m h)) = ofLp (-tangent m h)
  rw [J_apply, J_apply, cross_cross_eq_smul_sub_smul', ← dot_eq, ← dot_eq,
    real_inner_self_eq_norm_sq, hm, one_pow, one_smul]
  unfold tangent
  rw [neg_sub]
  rfl

theorem J_sq_tangent (m v : Vec) (hm : ‖m‖ = 1) (hv : ⟪m, v⟫ = 0) :
    J m (J m v) = -v := by simp [J_sq m v hm, tangent, hv]

theorem norm_J_sq (m v : Vec) (hm : ‖m‖ = 1) (hv : ⟪m, v⟫ = 0) :
    ‖J m v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, J_inner m v v hm, hv, zero_mul, sub_zero,
    real_inner_self_eq_norm_sq]

theorem tangent_pair (m h u : Vec) (hu : ⟪m, u⟫ = 0) :
    ⟪tangent m h, u⟫ = ⟪h, u⟫ := by
  simp [tangent, inner_sub_left, real_inner_smul_left, hu]

/-- The Gilbert equation at a point. The argument a is the advective derivative. -/
def Gilbert (m p a H pol : Vec) (α β γ d : ℝ) : Prop :=
  p + a = (-γ) • J m H + α • J m p + β • J m a + (γ*d) • J m (J m pol)

/-- Lemma 2.1, with the force measured in units of spin density. -/
theorem force_form (m p a H pol : Vec) (α β γ d : ℝ)
    (hm : ‖m‖ = 1) (hp : ⟪m, p⟫ = 0) (ha : ⟪m, a⟫ = 0)
    (h : Gilbert m p a H pol α β γ d) :
    J m p + α • p + (J m a + β • a) =
      γ • tangent m H - (γ*d) • J m pol := by
  have h' := congrArg (J m) h
  simp only [map_add, map_smul, J_sq_tangent m p hm hp, J_sq_tangent m a hm ha,
    J_sq_tangent m (J m pol) hm (by rw [real_inner_comm, J_orth_left]), J_sq m H hm] at h'
  calc
    _ = (J m p + J m a) + α • p + β • a := by abel
    _ = _ := by rw [h']; module

theorem field_response (m p H : Vec) (α γ : ℝ)
    (hm : ‖m‖ = 1) (hp : ⟪m, p⟫ = 0)
    (h : p = (-γ) • J m H + α • J m p) :
    (1 + α ^ 2) • p = (-γ) • J m H + (α * γ) • tangent m H ∧
    (1 + α ^ 2) * ‖p‖ ^ 2 = γ ^ 2 * ‖tangent m H‖ ^ 2 := by
  have hf : J m p + α • p = γ • tangent m H := by
    simpa [Gilbert] using force_form m p 0 H 0 α 0 γ 0 hm hp (by simp)
      (by simpa [Gilbert] using h)
  constructor
  · calc
      _ = p + α • (α • p) := by module
      _ = (-γ) • J m H + α • (J m p + α • p) := by rw [smul_add, ← add_assoc, ← h]
      _ = _ := by rw [hf, mul_smul]
  · have hn := congrArg (fun v : Vec => ⟪v, v⟫) hf
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      J_orth, show ⟪p, J m p⟫ = 0 by rw [real_inner_comm, J_orth], real_inner_self_eq_norm_sq,
      norm_J_sq m p hm hp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hn
    linarith

end MicromagneticDynamicsLaw
