-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Fields

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace Spin
variable (q : Spin μ)

/-- Force per volume, written as an equality of square-integrable fields.
The internal and pinning variations and applied field are their tangent
components. The spin-orbit term includes its coefficient. -/
def Force (p a g pin applied sot : Field μ) (α β s : ℝ) : Prop :=
  s • (q.turn p + α • p + (q.turn a + β • a)) = -g - pin + applied - sot

/-- Lift the pointwise Gilbert equation with the indicated field decomposition.
Here γ is γ₀ and d is the local amplitude of the damping-like torque. -/
theorem force_of_gilbert (p a g pin applied sot : Field μ) (H : X → Vec)
    (pol : Vec) (d : X → ℝ) (α β s γ : ℝ)
    (hp : q.Tangent p) (ha : q.Tangent a)
    (heff : ∀ᵐ r ∂μ, (s * γ) • tangent (q.m r) (H r) = -g r - pin r + applied r)
    (hsot : ∀ᵐ r ∂μ, sot r = (s * (γ * d r)) • J (q.m r) pol)
    (heq : ∀ᵐ r ∂μ, Gilbert (q.m r) (p r) (a r) (H r) pol α β γ (d r)) :
    q.Force p a g pin applied sot α β s := by
  apply Lp.ext
  filter_upwards [q.unit, hp, ha, heff, hsot, heq, q.turn_ae p, q.turn_ae a,
      Lp.coeFn_smul s (q.turn p + α • p + (q.turn a + β • a)),
      Lp.coeFn_add (q.turn p + α • p) (q.turn a + β • a),
      Lp.coeFn_add (q.turn p) (α • p), Lp.coeFn_add (q.turn a) (β • a),
      Lp.coeFn_smul α p, Lp.coeFn_smul β a,
      Lp.coeFn_sub (-g - pin + applied) sot, Lp.coeFn_add (-g - pin) applied,
      Lp.coeFn_sub (-g) pin, Lp.coeFn_neg g] with r hm hpr har hH hs h hjp hja
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, hjp, hja]
  rw [force_form _ _ _ _ _ _ _ _ _ hm hpr har h, smul_sub, ← mul_smul, ← mul_smul, hH, hs]

lemma turn_smul (x : Field μ) (t : ℝ) : q.turn (t • x) = t • q.turn x := by
  apply Lp.ext
  filter_upwards [q.turn_ae (t • x), Lp.coeFn_smul t x, Lp.coeFn_smul t (q.turn x),
    q.turn_ae x] with r h1 h2 h3 h4
  simp only [h1, h2, h3, h4, Pi.smul_apply, map_smul]

lemma turn_add (x y : Field μ) : q.turn (x + y) = q.turn x + q.turn y := by
  apply Lp.ext
  filter_upwards [q.turn_ae (x + y), Lp.coeFn_add x y, Lp.coeFn_add (q.turn x) (q.turn y),
    q.turn_ae x, q.turn_ae y] with r h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.add_apply, map_add]

@[simp] lemma turn_zero : q.turn 0 = 0 := by simpa using q.turn_smul 0 0

/-- Test the equation against any square-integrable field. -/
theorem test (p a g pin applied sot w : Field μ) (α β s : ℝ)
    (h : q.Force p a g pin applied sot α β s) :
    s * (⟪q.turn p, w⟫ + α * ⟪p, w⟫ + (⟪q.turn a, w⟫ + β * ⟪a, w⟫)) =
      -⟪g, w⟫ - ⟪pin, w⟫ + ⟪applied, w⟫ - ⟪sot, w⟫ := by
  have hh := congrArg (fun v => ⟪v, w⟫) h
  simpa only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left] using hh

/-- The first two equations of Theorem 1.1(a) before using the end-state jump
and the energy chain rule. The field x is the longitudinal derivative. -/
theorem wall_tests (x p g pin applied sot : Field μ) (α β s u : ℝ)
    (h : q.Force p (u • x) g pin applied sot α β s) (htrans : ⟪g, x⟫ = 0) :
    s * ⟪q.turn x, p⟫ + α * s * (-⟪x, p⟫) =
      -⟪applied, x⟫ + β * s * u * ‖x‖ ^ 2 + ⟪sot, x⟫ + ⟪pin, x⟫ ∧
    ⟪g, p⟫ + ⟪pin, p⟫ + α * s * ‖p‖ ^ 2 + s * u * ⟪q.turn x, p⟫ -
      β * s * u * (-⟪x, p⟫) = ⟪applied, p⟫ - ⟪sot, p⟫ := by
  have ht := q.test p (u • x) g pin applied sot x α β s h
  have hp := q.test p (u • x) g pin applied sot p α β s h
  rw [q.skew p x, real_inner_comm x p, q.turn_smul, real_inner_smul_left,
    real_inner_comm x (q.turn x), q.orth, real_inner_smul_left, real_inner_self_eq_norm_sq,
    htrans] at ht
  rw [real_inner_comm p (q.turn p), q.orth, real_inner_self_eq_norm_sq,
    q.turn_smul, real_inner_smul_left, real_inner_smul_left] at hp
  constructor <;> linarith only [ht, hp]

/-- Theorem 1.3(c), the spatial equation for one of the two planar directions.
Use (x,y,u,v) and (y,x,v,u) to obtain the two components. -/
theorem planar_tests (x y p g pin applied sot : Field μ) (α β s u v : ℝ)
    (h : q.Force p (u • x + v • y) g pin applied sot α β s)
    (htrans : ⟪g, x⟫ = 0) (hfield : ⟪applied, x⟫ = 0) :
    s * ⟪q.turn x, p⟫ + s * ⟪q.turn x, y⟫ * v + α * s * (-⟪x, p⟫) =
      β * s * (u * ‖x‖ ^ 2 + v * ⟪x, y⟫) + ⟪sot, x⟫ + ⟪pin, x⟫ ∧
    ⟪g, p⟫ + ⟪pin, p⟫ + α * s * ‖p‖ ^ 2 +
      s * (u * ⟪q.turn x, p⟫ + v * ⟪q.turn y, p⟫) -
      β * s * (u * (-⟪x, p⟫) + v * (-⟪y, p⟫)) =
      -⟪sot, p⟫ + ⟪applied, p⟫ := by
  have ht := q.test p _ g pin applied sot x α β s h
  have hp := q.test p _ g pin applied sot p α β s h
  simp only [turn_add, turn_smul, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, htrans, hfield] at ht hp
  rw [q.skew p x, real_inner_comm x p, real_inner_comm x (q.turn x), q.orth, q.skew y x,
    real_inner_comm x y] at ht
  rw [real_inner_comm p (q.turn p), q.orth] at hp
  constructor <;> linarith only [ht, hp]

end Spin

end MicromagneticDynamicsLaw
