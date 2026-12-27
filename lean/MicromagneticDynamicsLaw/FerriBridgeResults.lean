-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgePhysical

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

variable [IsFiniteMeasure ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

variable {C : Coupled ν K} {J : TestSpace ν} {a b : Path ν} {f : Flow (Space ν)}
    {t T v x y p q τ : ℝ}

/-- Exact finite-window floor expressed in the spatial fields. -/
theorem Solution.mobility (h : Solution C J f a b T) (hm : Model C f a b) (hF : 0 < f.F) :
    let D := Dα f.a f.b (avg T (dx a)) (avg T (dx b))
    let I := Dinv f.a f.b (avg T (dx a)) (avg T (dx b))
    let P := Pnet f.a f.b (avg T (phase C.R a)) (avg T (fun t => -phase C.R b t))
    0 < D ∧ 0 < I ∧ floorValue f.F D I P ≤
      (C.M*avg T (speed a)-C.N*avg T (speed b))/(C.M-C.N) -
        (internal C a b T-internal C a b 0)/(f.F*T) := by
  have r := h.readings hm
  have hw := (h.window_laws hm).1
  have ht := h.finite_floor hm hF
  rw [hw.meanD, hw.meanI, hw.meanP, r.x, r.y, r.p, r.q, r.first, r.second] at ht
  exact ht

theorem Solution.rotation_balance (h : Solution C J f a b T) (hm : Model C f a b) :
    2*f.S*(f.a.s*avg T (speed a) - f.b.s*avg T (speed b)) =
      avg T (torque C a b) + avg T (drag C.R f.a f.b a b) := by
  have r := h.readings hm
  rw [← r.first, ← r.second, ← r.drag]
  exact (h.balances hm).2.2

/-- The pure canting part of the gyrotropy on physical fields, with the
second phase negated because the common chart stores −m₂. -/
theorem Solution.canting (h : Solution C J f a b T) (hm : Model C f a b)
    {B : ℝ → ℝ} (hb : ∀ᵐ t ∂window T, 0 ≤ B t ∧ ∀ᵐ z ∂cyl ν, ‖cantField a b t z‖ ≤ B t) :
    ∀ᵐ t ∂window T,
      let P₁ := phase C.R a t
      let P₂ := -phase C.R b t
      Pnet f.a f.b P₁ P₂ = (f.a.s-f.b.s)/2*(P₁-P₂) +
        (f.a.s+f.b.s)/2*remainderIntegral C.R a b t ∧
      P₁+P₂ = remainderIntegral C.R a b t ∧
      |P₁+P₂| ≤ remainderBound a b t (B t) := by
  filter_upwards [h.pair, hb] with t ht hu
  have he := ht.canting_estimate hm hu.1 hu.2
  obtain ⟨_,_,_,_,hp,hq,_⟩ := ht.read hm
  rw [Flow.P, hp, hq] at he
  exact he

structure Global (C : Coupled ν K) (J : TestSpace ν) (f : Flow (Space ν))
    (a b : Path ν) : Prop where
  model : Model C f a b
  windows : ∀ T, 0 < T → Solution C J f a b T

namespace Global

theorem bound (h : Global C J f a b)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v) : f.Bound v :=
  ⟨fun T ht => ((h.windows T ht).window_laws h.model).1,
    ha.transfer fun T ht => ((h.windows T ht).readings h.model).first.symm,
    hb.transfer fun T ht => ((h.windows T ht).readings h.model).second.symm⟩

/-- Theorem 1.5(a) with the actual coupled energy and weak derivatives.
No energy derivative, stationarity, force, power or endpoint test is an input. -/
theorem mobility (h : Global C J f a b) (hF : 0 < f.F)
    (hE : Tendsto (fun T => (internal C a b T-internal C a b 0)/T) atTop (𝓝 0))
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (hx : Cesaro (dx a) x) (hy : Cesaro (dx b) y)
    (hp : Cesaro (phase C.R a) p) (hq : Cesaro (fun t => -phase C.R b t) q) :
    let D := Dα f.a f.b x y
    let I := Dinv f.a f.b x y
    let P := Pnet f.a f.b p q
    Cesaro (fun t => Dα f.a f.b (dt a t) (dt b t)) (f.F*v) ∧
    0 < D ∧ 0 < I ∧ 0 < v ∧ f.F/v ≤ D+I ∧
    (f.F-P)^2/D + P^2/I ≤ f.F*v ∧
    f.F/(D+I)+(D+I)/(f.F*D*I)*(P-I/(D+I)*f.F)^2 ≤ v := by
  have hs : Tendsto f.δ atTop (𝓝 0) := by
    unfold Flow.δ
    rw [h.model.energy]
    exact hE
  have r (T : ℝ) (ht : 0 < T) := (h.windows T ht).readings h.model
  have hbound := h.bound ha hb
  obtain ⟨hd,hi,he,hm⟩ := hbound.long_floor hF hs
    (hx.transfer fun T ht => (r T ht).x.symm) (hy.transfer fun T ht => (r T ht).y.symm)
    (hp.transfer fun T ht => (r T ht).p.symm) (hq.transfer fun T ht => (r T ht).q.symm)
  have hsum := add_pos hd hi
  unfold floorValue at hm
  have hl := le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hsum.le (mul_pos (mul_pos hF hd) hi).le) (sq_nonneg _))) hm
  have hv := lt_of_lt_of_le (div_pos hF hsum) hl
  exact ⟨(hbound.power hs).transfer fun T ht => (r T ht).power, hd, hi, hv,
    (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact (div_le_iff₀ hsum).mp hl), he, hm⟩

/-- Theorem 1.5(b), simultaneous rotation. The torque is the derivative
of Coupled.energy on the rotated wall-and-gradient pair. -/
theorem rotation_balance (h : Global C J f a b)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (ht : Cesaro (torque C a b) τ) :
    ∃ d, Cesaro (drag C.R f.a f.b a b) d ∧
      2*f.S*(f.a.s-f.b.s)*v = τ+d ∧ (f.a.s = f.b.s → d = -τ) := by
  have r (T : ℝ) (hT : 0 < T) := (h.windows T hT).readings h.model
  have he := (h.bound ha hb).drag_limit (ht.transfer fun T hT => (r T hT).torque.symm)
  refine ⟨_, he.transfer fun T hT => (r T hT).drag, by ring, ?_⟩
  intro hs
  rw [hs]
  ring

theorem ceiling (h : Global C J f a b)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (hs : f.a.s ≠ f.b.s) (hd : Cesaro (drag C.R f.a f.b a b) 0)
    (ht : Cesaro (torque C a b) τ) {k : ℝ}
    (hk : ∀ T, 0 < T → ∀ᵐ t ∂window T, |torque C a b t| ≤ k) :
    |v| ≤ k/(2*f.S*|f.a.s-f.b.s|) := by
  have r (T : ℝ) (hT : 0 < T) := (h.windows T hT).readings h.model
  refine (h.bound ha hb).ceiling hs (hd.transfer fun T hT => (r T hT).drag.symm)
    (ht.transfer fun T hT => (r T hT).torque.symm) ?_
  intro T hT
  filter_upwards [hk T hT, ((h.windows T hT).window_laws h.model).2] with t hl he
  rw [he]
  exact hl

end Global

end Bridge

end MicromagneticDynamicsLaw.Ferri
