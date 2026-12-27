-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriLimits

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 3)
def axis : V := WithLp.toLp 2 ![0, 0, (1 : ℝ)]
def cross (u v : V) : V := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
def tangent (m u : V) : V := u - ⟪m,u⟫ • m

theorem inner_cross (u v w : V) : ⟪u,cross v w⟫ = ⟪v,cross w u⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, cross,
    star_trivial]
  rw [dotProduct_comm, dotProduct_comm _ v.ofLp, triple_product_permutation]

theorem cross_self_inner (u v : V) : ⟪u,cross v u⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, cross, star_trivial]
  rw [dotProduct_comm, dot_cross_self]

theorem inner_cross_cross (u v w x : V) :
    ⟪cross u v,cross w x⟫ = ⟪u,w⟫*⟪v,x⟫ - ⟪u,x⟫*⟪v,w⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, cross, star_trivial]
  rw [cross_dot_cross, mul_comm (w.ofLp ⬝ᵥ v.ofLp)]

theorem neg_cross_swap (u v : V) : -cross u v = cross v u := by
  exact congrArg (WithLp.toLp 2) (cross_anticomm u.ofLp v.ofLp)

theorem inner_tangent {m u : V} (v : V) (hu : ⟪m,u⟫ = 0) :
    ⟪tangent m v,u⟫ = ⟪v,u⟫ := by
  simp [tangent, inner_sub_left, real_inner_smul_left, hu]

/-- Infinitesimal simultaneous rotation preserves the intersublattice
exchange density, even for a noncollinear pair. -/
theorem exchange_torque (m n : V) (J : ℝ) :
    ⟪J • tangent m n, cross axis m⟫ + ⟪J • tangent n m, cross axis n⟫ = 0 := by
  rw [real_inner_smul_left, real_inner_smul_left,
    inner_tangent n (cross_self_inner _ _), inner_tangent m (cross_self_inner _ _),
    inner_cross n, inner_cross m, ← neg_cross_swap m n, inner_neg_right]
  ring

namespace Slice
/-- Pointwise data for a unit magnetization with tangent derivatives. -/
structure Realizes (q : Slice V) (m : V) : Prop where
  unit : ⟪m,m⟫ = 1
  tx : ⟪m,q.x⟫ = 0
  tp : ⟪m,q.p⟫ = 0
  rotX : q.jx = cross m q.x
  rotP : q.jp = cross m q.p
  proj : q.z = tangent m axis
  gen : q.r = cross axis m

theorem Realizes.geometry {q : Slice V} {m : V} (h : q.Realizes m) : q.Geometry := by
  constructor
  · rw [h.rotX, cross_self_inner]
  · rw [h.rotX, inner_cross_cross, h.unit, h.tx, zero_mul, sub_zero, one_mul]; rfl
  · unfold P
    rw [h.rotX, h.rotP, real_inner_comm q.x, real_inner_comm q.p,
      inner_cross q.x, inner_cross q.p, ← neg_cross_swap q.x q.p, inner_neg_right]
  · rw [h.rotP, real_inner_comm q.p, cross_self_inner]
  · unfold flux
    rw [h.rotP, h.gen, h.proj, inner_tangent _ h.tp, inner_cross_cross, h.unit,
      real_inner_comm m q.p, h.tp, mul_zero, zero_sub, one_mul, real_inner_comm axis]
  · rw [h.proj, h.gen, inner_tangent _ (cross_self_inner _ _),
      ← neg_cross_swap m axis, inner_neg_right, cross_self_inner, neg_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
abbrev Space (μ : Measure Ω) := Lp V 2 μ

def eval (q : Slice (Space μ)) (y : Ω) : Slice V :=
  ⟨q.x y, q.p y, q.jx y, q.jp y, q.z y, q.r y, q.g y⟩

/-- The magnetization itself need not be square integrable. -/
def Represents (q : Slice (Space μ)) (m : Ω → V) : Prop :=
  ∀ᵐ y ∂μ, (q.eval y).Realizes (m y)

variable {q : Slice (Space μ)} {m : Ω → V}

theorem Represents.geometry (h : q.Represents m) : q.Geometry := by
  have hg : ∀ᵐ y ∂μ, (q.eval y).Geometry := h.mono fun _ ht => ht.geometry
  constructor
  · rw [L2.inner_def]
    exact integral_eq_zero_of_ae (hg.mono fun _ ht => ht.orth)
  · unfold Dx
    rw [L2.inner_def, L2.inner_def]
    exact integral_congr_ae (hg.mono fun _ ht => ht.iso)
  · unfold P
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    exact integral_congr_ae (hg.mono fun _ ht => ht.skew)
  · rw [L2.inner_def]
    exact integral_eq_zero_of_ae (hg.mono fun _ ht => ht.power)
  · unfold flux
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    exact integral_congr_ae (hg.mono fun _ ht => ht.axial)
  · rw [L2.inner_def]
    exact integral_eq_zero_of_ae (hg.mono fun _ ht => ht.perp)

theorem Represents.gyro (h : q.Represents m) :
    q.P = ∫ y, ⟪m y, cross (q.x y) (q.p y)⟫ ∂μ := by
  rw [P, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  change ⟪(q.eval y).jx, (q.eval y).p⟫ = _
  rw [hy.rotX, real_inner_comm (q.eval y).p, inner_cross]
  rfl

theorem Represents.flux (h : q.Represents m) :
    q.flux = ∫ y, ⟪axis,q.p y⟫ ∂μ := by
  rw [Slice.flux, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  change ⟪(q.eval y).z, (q.eval y).p⟫ = _
  rw [hy.proj, inner_tangent _ hy.tp]
  rfl

theorem Represents.llg {a : Material} {B : ℝ} (h : q.Represents m)
    (he : ∀ᵐ y ∂μ, a.s • (cross (m y) (q.p y) + a.α • q.p y) =
      -q.g y + (B*a.M) • tangent (m y) axis) : q.LLG a B := by
  apply Lp.ext
  filter_upwards [h, he, Lp.coeFn_smul a.s (q.jp + a.α • q.p),
    Lp.coeFn_add q.jp (a.α • q.p), Lp.coeFn_smul a.α q.p,
    Lp.coeFn_add (-q.g) ((B*a.M) • q.z), Lp.coeFn_neg q.g, Lp.coeFn_smul (B*a.M) q.z]
      with y hy eq h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, show q.jp y = _ from hy.rotP, show q.z y = _ from hy.proj]
  exact eq

end Slice

end MicromagneticDynamicsLaw.Ferri
