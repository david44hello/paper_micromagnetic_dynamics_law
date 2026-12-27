-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeCanting

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- Signed wall velocity. The orientation sign in v₂ cancels the sign of
the second physical time derivative in the common chart. -/
def speed (a : Path ν) (t : ℝ) :=
  (∫ p, ⟪axis,a.p t p⟫ ∂cyl ν)/(2*ν.real Set.univ)

def dx (a : Path ν) (t : ℝ) := ‖a.g t 0‖^2
def dt (a : Path ν) (t : ℝ) := ‖a.p t‖^2

/-- The unweighted signed triple product on a chart field. Its sign
changes for the second physical sublattice. -/
def phase (R : Reference ν) (a : Path ν) (t : ℝ) :=
  ∫ p, ⟪R.wall (a.u t) p, cross (a.g t 0 p) (a.p t p)⟫ ∂cyl ν

def angular (R : Reference ν) (a : Path ν) (t : ℝ) :=
  ∫ p, ⟪cross axis (R.wall (a.u t) p), a.p t p⟫ ∂cyl ν

def drag (R : Reference ν) (A B : Ferri.Material) (a b : Path ν) (t : ℝ) :=
  Dα A B (angular R a t) (angular R b t)

theorem cross_neg_neg (x y : V) : cross (-x) (-y) = cross x y := by
  change J (-x) (-y) = J x y
  rw [Canting.J_neg, map_neg, neg_neg]

theorem cross_neg (x y : V) : cross x (-y) = -cross x y := map_neg (J x) _

variable [IsFiniteMeasure ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

variable {C : Coupled ν K} {J : TestSpace ν} {a b : Path ν} {f : Flow (Space ν)}
    {t T : ℝ}

theorem AtTime.read (h : AtTime C J a b (f.q t) (f.l t) t) (hm : Model C f a b) :
    f.v₁ t = speed a t ∧ f.v₂ t = speed b t ∧
    f.x t = dx a t ∧ f.y t = dx b t ∧
    f.p₁ t = phase C.R a t ∧ f.p₂ t = -phase C.R b t ∧
    f.W t = Dα f.a f.b (dt a t) (dt b t) ∧
    f.drag t = drag C.R f.a f.b a b t := by
  have hq := h.first_rep hm.translations
  have hl := h.second_rep hm.translations
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Flow.v₁, hq.flux, hm.area, h.one.dt]; rfl
  · rw [Flow.v₂, hl.flux, hm.area, h.two.dt, speed]
    congr 1
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (b.p t)] with p hp
    rw [hp, Pi.neg_apply, inner_neg_right, neg_neg]
  · rw [Flow.x, Slice.Dx, real_inner_self_eq_norm_sq, h.one.dx]; rfl
  · rw [Flow.y, Slice.Dx, real_inner_self_eq_norm_sq, h.two.dx, norm_neg]; rfl
  · rw [Flow.p₁, hq.gyro, h.one.dx, h.one.dt]; rfl
  · rw [Flow.p₂, hl.gyro, h.two.dx, h.two.dt, phase, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (b.g t 0), Lp.coeFn_neg (b.p t)] with p hx hp
    simp only [hx, hp, Pi.neg_apply, cross_neg_neg, inner_neg_left]
  · unfold Flow.W Slice.Dt dt
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h.one.dt, h.two.dt, norm_neg]
  · unfold Flow.drag drag
    congr 1
    · rw [Slice.az, h.one.dt, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [h.one.r] with p hp
      rw [hp]
    · rw [Slice.az, h.two.dt, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [h.two.r, Lp.coeFn_neg (b.p t)] with p hr hp
      simp only [hr, hp, Pi.neg_apply, cross_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Window averages of the physical integrals, including the sign reversal
of the second gyrotropy. -/
structure Readings (C : Coupled ν K) (f : Flow (Space ν)) (a b : Path ν) (T : ℝ) : Prop where
  first : avg T f.v₁ = avg T (speed a)
  second : avg T f.v₂ = avg T (speed b)
  x : avg T f.x = avg T (dx a)
  y : avg T f.y = avg T (dx b)
  p : avg T f.p₁ = avg T (phase C.R a)
  q : avg T f.p₂ = avg T (fun t => -phase C.R b t)
  power : avg T f.W = avg T (fun t => Dα f.a f.b (dt a t) (dt b t))
  drag : avg T f.drag = avg T (Bridge.drag C.R f.a f.b a b)
  torque : avg T f.τ = avg T (Bridge.torque C a b)

theorem Solution.readings (h : Solution C J f a b T) (hm : Model C f a b) :
    Readings C f a b T := by
  have he := h.pair.mono fun _ ht => ht.read hm
  exact ⟨avg_congr (he.mono fun _ hh => hh.1), avg_congr (he.mono fun _ hh => hh.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.1), avg_congr (he.mono fun _ hh => hh.2.2.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.2.2.1), avg_congr (he.mono fun _ hh => hh.2.2.2.2.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.2.2.2.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.2.2.2.2.2), avg_congr (h.window_laws hm).2⟩

end Bridge

end MicromagneticDynamicsLaw.Ferri
