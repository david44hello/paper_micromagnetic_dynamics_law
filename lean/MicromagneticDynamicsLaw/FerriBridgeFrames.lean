-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeOperator
public import MicromagneticDynamicsLaw.FerriBridgeResults

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- The force uniquely prescribed by the Gilbert equation, in physical
coordinates. Substitution into the weak Robin pairing gives a weak LLG
equation with no free internal force. -/
def frame (A : Ferri.Material) (B : ℝ) (x p jx jp z r : Space ν) : Slice (Space ν) :=
  ⟨x,p,jx,jp,z,r,(B*A.M) • z - A.s • (jp + A.α • p)⟩

theorem frame_llg (A : Ferri.Material) (B : ℝ) (x p jx jp z r : Space ν) :
    (frame A B x p jx jp z r).LLG A B := by
  unfold Slice.LLG frame
  dsimp only
  abel

theorem frame_regular (A : Ferri.Material) (B : ℝ) {x p jx jp z r : ℝ → Space ν} {b : ℝ}
    (hx : MemLp x 2 (window b)) (hp : MemLp p 2 (window b))
    (hj : MemLp jx 2 (window b)) (hk : MemLp jp 2 (window b))
    (hz : MemLp z 2 (window b)) (hr : MemLp r 2 (window b)) :
    Regular (fun t => frame A B (x t) (p t) (jx t) (jp t) (z t) (r t)) b :=
  ⟨hx, hp, hj, hz, hr,
    (hz.const_smul (B*A.M)).sub ((hk.add (hp.const_smul A.α)).const_smul A.s)⟩

theorem gilbert_of_llg {m : ℝ × S → V} {q : Slice (Space ν)} {x p : Space ν}
    {A : Ferri.Material} {B : ℝ} (h : Encoding q m x p) (he : q.LLG A B) :
    Gilbert q m A B := by
  filter_upwards [h.jp, h.z, Lp.coeFn_smul A.s (q.jp+A.α • q.p),
    Lp.coeFn_add q.jp (A.α • q.p), Lp.coeFn_smul A.α q.p,
    Lp.coeFn_add (-q.g) ((B*A.M) • q.z), Lp.coeFn_neg q.g, Lp.coeFn_smul (B*A.M) q.z]
    with y hj hz h₁ h₂ h₃ h₄ h₅ h₆
  have eq := congrArg (fun w : Space ν => w y) he
  simpa only [h₁,h₂,h₃,h₄,h₅,h₆,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,hz,hj] using eq

variable {R : Reference ν}

def projected (T : Tails R) (u : Space ν) := act T u (az T u)

theorem projected_ae (T : Tails R) {u : Space ν} (h : OnSphere R u) :
    ∀ᵐ p ∂cyl ν, projected T u p = tangent (R.wall u p) axis := by
  filter_upwards [act_unit T h (az T u), az_ae T u, h] with p ha hr hu
  rw [projected, ha, hr, ← neg_cross_swap (R.wall u p)]
  change J (R.wall u p) (-J (R.wall u p) axis) = _
  rw [map_neg, J_sq _ _ hu, neg_neg]
  rfl

def first (T : Tails R) (A : Ferri.Material) (B : ℝ) (a : Path ν) (t : ℝ) :=
  frame A B (a.g t 0) (a.p t) (act T (a.u t) (a.g t 0)) (act T (a.u t) (a.p t))
    (projected T (a.u t)) (az T (a.u t))

def second (T : Tails R) (A : Ferri.Material) (B : ℝ) (a : Path ν) (t : ℝ) :=
  frame A B (-(a.g t 0)) (-(a.p t)) (act T (a.u t) (a.g t 0)) (act T (a.u t) (a.p t))
    (projected T (a.u t)) (-az T (a.u t))

theorem first_rep (T : Tails R) (A : Ferri.Material) (B : ℝ) (a : Path ν) (t : ℝ)
    (h : OnSphere R (a.u t)) :
    Encoding (first T A B a t) (R.wall (a.u t)) (a.g t 0) (a.p t) :=
  ⟨rfl, rfl, act_unit T h _, act_unit T h _, projected_ae T h, az_ae T _⟩

theorem second_rep (T : Tails R) (A : Ferri.Material) (B : ℝ) (a : Path ν) (t : ℝ)
    (h : OnSphere R (a.u t)) :
    Encoding (second T A B a t) (-R.wall (a.u t)) (-(a.g t 0)) (-(a.p t)) := by
  unfold second frame
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · filter_upwards [act_unit T h (a.g t 0), Lp.coeFn_neg (a.g t 0)] with p ha hp
    simp only [ha, hp, Pi.neg_apply, cross_neg_neg]
  · filter_upwards [act_unit T h (a.p t), Lp.coeFn_neg (a.p t)] with p ha hp
    simp only [ha, hp, Pi.neg_apply, cross_neg_neg]
  · filter_upwards [projected_ae T h] with p hp
    simp only [hp, Pi.neg_apply, tangent_neg]
  · filter_upwards [az_ae T (a.u t), Lp.coeFn_neg (az T (a.u t))] with p ha hp
    simp only [ha, hp, Pi.neg_apply, cross_neg]

theorem both_regular (T : Tails R) (A : Ferri.Material) (B : ℝ) {a : Path ν} {b : ℝ}
    (ha : a.AC b) (hp : MemLp a.p 2 (window b)) :
    Regular (first T A B a) b ∧ Regular (second T A B a) b := by
  have hu := ac_mem ha.value
  have hx := ac_mem (ha.gradient 0)
  have hc : AbsolutelyContinuousOnInterval (fun t => T.core+a.u t) 0 b :=
    (isometry_add_left T.core).lipschitzWith.comp_absolutelyContinuousOnInterval ha.value
  have hr : MemLp (fun t => az T (a.u t)) 2 (window b) :=
    ac_mem ((spinZ ν).lipschitzWith.comp_absolutelyContinuousOnInterval hc)
  have hj := act_mem T hu hx
  have hk := act_mem T hu hp
  have hz := act_mem T hu hr
  exact ⟨frame_regular A B hx hp hj hk hz hr,
    frame_regular A B hx.neg hp.neg hj hk hz hr.neg⟩

end Bridge

end MicromagneticDynamicsLaw.Ferri
