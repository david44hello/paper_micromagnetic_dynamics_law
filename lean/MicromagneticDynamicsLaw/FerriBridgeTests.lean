-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeEnds
public import MicromagneticDynamicsLaw.FerriBridgeRotation

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- L² representatives for the two derivatives and the three pointwise
operations needed in the test identities. The wall itself is not in L². -/
structure Encoding (q : Slice (Space ν)) (m : ℝ × S → V) (x p : Space ν) : Prop where
  dx : q.x = x
  dt : q.p = p
  jx : ∀ᵐ y ∂cyl ν, q.jx y = cross (m y) (q.x y)
  jp : ∀ᵐ y ∂cyl ν, q.jp y = cross (m y) (q.p y)
  z : ∀ᵐ y ∂cyl ν, q.z y = tangent (m y) axis
  r : ∀ᵐ y ∂cyl ν, q.r y = cross axis (m y)

def Gilbert (q : Slice (Space ν)) (m : ℝ × S → V) (a : Ferri.Material) (B : ℝ) :=
  ∀ᵐ y ∂cyl ν, a.s • (cross (m y) (q.p y) + a.α • q.p y) =
    -q.g y + (B*a.M) • tangent (m y) axis

theorem Encoding.realizes {q : Slice (Space ν)} {m : ℝ × S → V} {x p : Space ν}
    (h : Encoding q m x p) (hu : ∀ᵐ y ∂cyl ν, ‖m y‖ = 1)
    (hx : ∀ᵐ y ∂cyl ν, ⟪m y, x y⟫ = 0)
    (hp : ∀ᵐ y ∂cyl ν, ⟪m y, p y⟫ = 0) : q.Represents m := by
  rw [← h.dx] at hx
  rw [← h.dt] at hp
  filter_upwards [hu, hx, hp, h.jx, h.jp, h.z, h.r] with y hy he hf hj hk hz hr
  exact ⟨by rw [real_inner_self_eq_norm_sq, hy, one_pow], he, hf, hj, hk, hz, hr⟩

theorem tangent_neg (m u : V) : tangent (-m) u = tangent m u := by
  simp [tangent, inner_neg_left]

variable [SigmaFinite ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Sobolev hypotheses on one layer at a test time. -/
structure Layer (J : TestSpace ν) (R : Reference ν) (a : Path ν) (t : ℝ) : Prop where
  int : Integrable (a.u t) (cyl ν)
  sphere : ∀ᶠ s in 𝓝 t, OnSphere R (a.u s)
  weak : ∀ᶠ s in 𝓝 t, J.WeakGradient (R.wall (a.u s)) (a.g s)
  space : ∃ k, H1 J.jets (a.g t 0) k
  time : ∃ k, StrongDerivative a.u a.g (a.p t) k t

variable {J : TestSpace ν} {C : Coupled ν K} {a b : Path ν} {t : ℝ}
    {q l : Slice (Space ν)}

/-- A coupled physical pair at time t. The chart fields are u,w and
physical fields are m₁ = r+u and m₂ = −(r+w). -/
structure AtTime (C : Coupled ν K) (J : TestSpace ν) (a b : Path ν)
    (q l : Slice (Space ν)) (t : ℝ) : Prop where
  first : Layer J C.R a t
  second : Layer J C.R b t
  one : Encoding q (C.R.wall (a.u t)) (a.g t 0) (a.p t)
  two : Encoding l (-C.R.wall (b.u t)) (-(b.g t 0)) (-(b.p t))
  robin : C.WeakRobin J.jets (a.u t) (b.u t) (a.g t) (b.g t) q.g l.g

def energyAngle (C : Coupled ν K) (a b : Path ν) (t : ℝ) :=
  orbitEnergy C (a.u t) (b.u t) (a.g t) (b.g t)

def torque (C : Coupled ν K) (a b : Path ν) (t : ℝ) :=
  deriv (energyAngle C a b t) 0

omit [SigmaFinite ν] in
theorem second_inner (v z : Space ν) :
    (∫ p, ⟪v p, -z p⟫ ∂cyl ν) = ⟪v,-z⟫ := by
  rw [inner_neg_right, L2.inner_def, ← integral_neg]
  simp only [inner_neg_right]

namespace AtTime
variable (h : AtTime C J a b q l t)
include h

omit [CompleteSpace K] in
theorem power :
    HasDerivAt (internal C a b) (⟪q.g,q.p⟫ + ⟪l.g,l.p⟫) t := by
  obtain ⟨k,hd⟩ := h.first.time
  obtain ⟨j,he⟩ := h.second.time
  have hm := h.robin _ _ _ _ (time_H1 J hd h.first.weak) (time_H1 J he h.second.weak)
    (tangent_of_deriv hd.value h.first.sphere) (tangent_of_deriv he.value h.second.sphere)
  rw [h.one.dt, h.two.dt, ← second_inner, L2.inner_def, ← hm.2.2]
  exact C.deriv hd he h.first.sphere h.second.sphere

omit [CompleteSpace K] in
theorem angle :
    HasDerivAt (energyAngle C a b t) (q.torque+l.torque) 0 := by
  have hq : q.r = az C.T (a.u t) := by
    apply Lp.ext
    filter_upwards [h.one.r, az_ae C.T (a.u t)] with p hu hv
    exact hu.trans hv.symm
  have hl : l.r = -az C.T (b.u t) := by
    apply Lp.ext
    filter_upwards [h.two.r, az_ae C.T (b.u t), Lp.coeFn_neg (az C.T (b.u t))] with p hu hv hz
    simp only [hu, hz, Pi.neg_apply, hv]
    exact map_neg (MicromagneticDynamicsLaw.J axis) _
  rw [Slice.torque, Slice.torque, hq, hl, ← second_inner, L2.inner_def]
  exact rotation_test C h.first.sphere.self_of_nhds h.second.sphere.self_of_nhds
    h.first.weak.self_of_nhds h.second.weak.self_of_nhds h.robin

theorem translation (hc : C.D.Covariant C.R 1)
    (hcont : ∀ w : Space ν, Continuous (fun x => Noether.translate ν x w)) :
    ⟪q.g,q.x⟫ + ⟪l.g,l.x⟫ = 0 := by
  obtain ⟨k,hk⟩ := h.first.space
  obtain ⟨j,hj⟩ := h.second.space
  rw [h.one.dx, h.two.dx, ← second_inner, L2.inner_def]
  exact (C.noether J hc hcont h.first.int h.second.int h.first.sphere.self_of_nhds
    h.second.sphere.self_of_nhds h.first.weak.self_of_nhds h.second.weak.self_of_nhds
    hk hj h.robin).2

omit [CompleteSpace K] in
theorem first_rep (hcont : ∀ w : Space ν, Continuous (fun x => Noether.translate ν x w)) :
    q.Represents (C.R.wall (a.u t)) := by
  obtain ⟨k,hk⟩ := h.first.space
  obtain ⟨j,hj⟩ := h.first.time
  have hs := h.first.sphere.self_of_nhds
  have hw := J.strong_wall C.T hcont hs h.first.weak.self_of_nhds hk
  apply h.one.realizes hs _ (tangent_of_deriv hj.value h.first.sphere)
  have ht : Tangent C.R (a.u t) (a.g t 0) := by
    simpa using tangent_of_deriv hw.value (.of_forall fun x => hs.move x)
  exact ht

omit [CompleteSpace K] in
theorem second_rep (hcont : ∀ w : Space ν, Continuous (fun x => Noether.translate ν x w)) :
    l.Represents (-C.R.wall (b.u t)) := by
  obtain ⟨k,hk⟩ := h.second.space
  obtain ⟨j,hj⟩ := h.second.time
  have hs := h.second.sphere.self_of_nhds
  have hw := J.strong_wall C.T hcont hs h.second.weak.self_of_nhds hk
  have ht : Tangent C.R (b.u t) (b.g t 0) := by
    simpa using tangent_of_deriv hw.value (.of_forall fun x => hs.move x)
  have hp := tangent_of_deriv hj.value h.second.sphere
  refine h.two.realizes ?_ ?_ ?_
  · filter_upwards [hs] with y hy
    rw [Pi.neg_apply, norm_neg, hy]
  · filter_upwards [ht, Lp.coeFn_neg (b.g t 0)] with y hy he
    rw [he, Pi.neg_apply, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg, hy]
  · filter_upwards [hp, Lp.coeFn_neg (b.p t)] with y hy he
    rw [he, Pi.neg_apply, Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg, hy]

omit [CompleteSpace K] in
theorem ends [IsFiniteMeasure ν] (ho : Oriented C.T)
    (hcont : ∀ w : Space ν, Continuous (fun x => Noether.translate ν x w)) :
    ⟪q.z,q.x⟫ = -(2*ν.real Set.univ) ∧ ⟪l.z,l.x⟫ = 2*ν.real Set.univ := by
  obtain ⟨k,hk⟩ := h.first.space
  obtain ⟨j,hj⟩ := h.second.space
  have hu := h.first.sphere.self_of_nhds
  have hw := h.second.sphere.self_of_nhds
  have hz : ∀ᵐ p ∂cyl ν, l.z p = tangent (C.R.wall (b.u t) p) axis := by
    filter_upwards [h.two.z] with p hp
    rw [hp, Pi.neg_apply, tangent_neg]
  rw [h.one.dx, h.two.dx, inner_neg_right,
    endpoint ho hu h.one.z (J.strong_wall C.T hcont hu h.first.weak.self_of_nhds hk).value,
    endpoint ho hw hz (J.strong_wall C.T hcont hw h.second.weak.self_of_nhds hj).value,
    neg_neg]
  exact ⟨rfl,rfl⟩

end AtTime

end Bridge

end MicromagneticDynamicsLaw.Ferri
