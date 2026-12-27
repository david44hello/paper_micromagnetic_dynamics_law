-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriEnergy
public import MicromagneticDynamicsLaw.FerriContraction
public import MicromagneticDynamicsLaw.FerriModes
public import MicromagneticDynamicsLaw.FerriExample

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-! Theorem 1.5. The dissipative and conservative conclusions are independent.
The cylinder is written with the transverse pair first. -/

theorem Cesaro.transfer {f g : ℝ → ℝ} {x : ℝ} (h : Cesaro f x)
    (he : ∀ T, 0 < T → avg T f = avg T g) : Cesaro g x := by
  unfold Cesaro at *
  exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono he)

namespace Flow

variable {Y : Type*} [MeasurableSpace Y]

def velocity (ν : Measure Y) (σ S : ℝ) (m : Magnet Y) (t : ℝ) :=
  σ*(∫ y, deriv (fun r => ⟪axis,m r y⟫) t ∂cylinder ν)/(2*S)

def spatial (ν : Measure Y) (m : Magnet Y) (t : ℝ) :=
  ∫ y, ‖deriv (fun x => m t (y.1,x)) y.2‖^2 ∂cylinder ν

def gyrotropy (ν : Measure Y) (m : Magnet Y) (t : ℝ) :=
  ∫ y, ⟪m t y, cross (deriv (fun x => m t (y.1,x)) y.2)
    (deriv (fun r => m r y) t)⟫ ∂cylinder ν

variable {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Flow (Slice.Space (cylinder ν))} {m n : Magnet Y} {T v x y p q : ℝ}

/-- A global solution is specified window by window, including local time
regularity and the two analytic energy tests. -/
def Global (f : Flow (Slice.Space (cylinder ν))) (m n : Magnet Y) : Prop :=
  ∀ T, 0 < T → f.FieldWindow m n T

omit [IsFiniteMeasure ν] in
theorem FieldWindow.velocities (h : f.FieldWindow m n T) :
    avg T f.v₁ = avg T (velocity ν 1 f.S m) ∧
    avg T f.v₂ = avg T (velocity ν (-1) f.S n) := by
  constructor
  · apply avg_congr
    filter_upwards [h.first] with t ht
    rw [v₁, ht.flux, velocity, one_mul]
  · apply avg_congr
    filter_upwards [h.second] with t ht
    rw [v₂, ht.flux, velocity, neg_one_mul]

omit [IsFiniteMeasure ν] in
theorem FieldWindow.observables (h : f.FieldWindow m n T) :
    avg T f.x = avg T (spatial ν m) ∧ avg T f.y = avg T (spatial ν n) ∧
    avg T f.p₁ = avg T (gyrotropy ν m) ∧ avg T f.p₂ = avg T (gyrotropy ν n) :=
  ⟨avg_congr (h.first.mono fun _ ht => ht.spatial_cost),
    avg_congr (h.second.mono fun _ ht => ht.spatial_cost),
    avg_congr (h.first.mono fun _ ht => ht.topological),
    avg_congr (h.second.mono fun _ ht => ht.topological)⟩

theorem Global.bound (h : f.Global m n)
    (hv₁ : Cesaro (velocity ν 1 f.S m) v) (hv₂ : Cesaro (velocity ν (-1) f.S n) v) :
    f.Bound v :=
  bound_of_fields h
    (hv₁.transfer fun T ht => (h T ht).velocities.1.symm)
    (hv₂.transfer fun T ht => (h T ht).velocities.2.symm)

/-- Theorem 1.5(a) on a finite window. No binding of velocities is needed. -/
theorem FieldWindow.weighted_floor (h : f.FieldWindow m n T) (hf : 0 < f.F) :
    let D := Dα f.a f.b (avg T (spatial ν m)) (avg T (spatial ν n))
    let I := Dinv f.a f.b (avg T (spatial ν m)) (avg T (spatial ν n))
    let P := Pnet f.a f.b (avg T (gyrotropy ν m)) (avg T (gyrotropy ν n))
    let v₁ := avg T (velocity ν 1 f.S m)
    let v₂ := avg T (velocity ν (-1) f.S n)
    let V := (f.a.M*v₁ - f.b.M*v₂)/(f.a.M-f.b.M) - (f.E T-f.E 0)/(f.F*T)
    0 < D ∧ 0 < I ∧ f.F / (D+I) + (D+I)/(f.F*D*I)*(P-I/(D+I)*f.F)^2 ≤ V := by
  have hw := h.onWindow
  obtain ⟨hx,hy,hp,hq⟩ := h.observables
  have hm := hw.finite_floor hf
  rw [hw.meanD, hw.meanI, hw.meanP, hx, hy, hp, hq, corrected, hw.effective,
    h.velocities.1, h.velocities.2] at hm
  exact ⟨hm.1, hm.2.1, hm.2.2.2⟩

/-- Theorem 1.5(a) for a global bound pair. The scalar hypotheses are
Cesàro limits of the spatial integrals of the actual derivatives.
Both denominator signs, strict forward motion and a lower bound on the
total spatial cost are consequences. -/
theorem Global.weighted_floor (h : f.Global m n) (hf : 0 < f.F)
    (hE : Tendsto f.δ atTop (𝓝 0))
    (hv₁ : Cesaro (velocity ν 1 f.S m) v) (hv₂ : Cesaro (velocity ν (-1) f.S n) v)
    (hx : Cesaro (spatial ν m) x) (hy : Cesaro (spatial ν n) y)
    (hp : Cesaro (gyrotropy ν m) p) (hq : Cesaro (gyrotropy ν n) q) :
    let D := Dα f.a f.b x y
    let I := Dinv f.a f.b x y
    let P := Pnet f.a f.b p q
    0 < D ∧ 0 < I ∧ 0 < v ∧ f.F/v ≤ D+I ∧
      (f.F-P)^2/D + P^2/I ≤ f.F*v ∧
      f.F / (D+I) + (D+I)/(f.F*D*I)*(P-I/(D+I)*f.F)^2 ≤ v := by
  obtain ⟨hd,hi,hb,hm⟩ := (h.bound hv₁ hv₂).long_floor hf hE
    (hx.transfer fun T ht => (h T ht).observables.1.symm)
    (hy.transfer fun T ht => (h T ht).observables.2.1.symm)
    (hp.transfer fun T ht => (h T ht).observables.2.2.1.symm)
    (hq.transfer fun T ht => (h T ht).observables.2.2.2.symm)
  unfold floorValue at hm
  have hs := add_pos hd hi
  have hl := le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hs.le (mul_pos (mul_pos hf hd) hi).le) (sq_nonneg _))) hm
  have hv := lt_of_lt_of_le (div_pos hf hs) hl
  exact ⟨hd, hi, hv, (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact (div_le_iff₀ hs).mp hl),
    hb, hm⟩

/-- Theorem 1.5(b). The angular derivative hypothesis is supplied by
`torque_derivative` for a differentiable internal energy chart. Only the
torque limit, not the drag limit, is needed in addition to binding. -/
theorem Global.rotation_balance (h : f.Global m n)
    (hv₁ : Cesaro (velocity ν 1 f.S m) v) (hv₂ : Cesaro (velocity ν (-1) f.S n) v)
    {E : Energy (Y × ℝ)}
    (he : ∀ T, 0 < T → ∀ᵐ t ∂window T, HasDerivAt (orbit E (m t) (n t)) (f.τ t) 0)
    {τ : ℝ} (hτ : Cesaro (torqueOf E m n) τ) :
    ∃ d, Cesaro (dragOf f.a f.b ν m n) d ∧ 2*f.S*(f.a.s-f.b.s)*v = τ + d ∧
      (f.a.s = f.b.s → d = -τ) := by
  have ht : Cesaro f.τ τ := hτ.transfer fun T hp =>
    avg_congr ((he T hp).mono fun _ ha => ha.deriv)
  have hd := (h.bound hv₁ hv₂).drag_limit ht
  refine ⟨_, hd.transfer (fun T hp => (h T hp).drag), by ring, ?_⟩
  intro hs
  rw [hs]
  ring

/-- Off compensation the torque bound gives a ceiling only in the absence
of net mean azimuthal drag. -/
theorem Global.torque_ceiling (h : f.Global m n)
    (hv₁ : Cesaro (velocity ν 1 f.S m) v) (hv₂ : Cesaro (velocity ν (-1) f.S n) v)
    {E : Energy (Y × ℝ)}
    (he : ∀ T, 0 < T → ∀ᵐ t ∂window T, HasDerivAt (orbit E (m t) (n t)) (f.τ t) 0)
    {τ k : ℝ} (hτ : Cesaro (torqueOf E m n) τ)
    (hd : Cesaro (dragOf f.a f.b ν m n) 0) (hs : f.a.s ≠ f.b.s)
    (hk : ∀ T, 0 < T → ∀ᵐ t ∂window T, |torqueOf E m n t| ≤ k) :
    |v| ≤ k / (2*f.S*|f.a.s-f.b.s|) := by
  refine (h.bound hv₁ hv₂).ceiling hs (hd.transfer fun T ht => (h T ht).drag.symm)
    (hτ.transfer fun T ht => avg_congr ((he T ht).mono fun _ ha => ha.deriv)) ?_
  intro T ht
  filter_upwards [hk T ht, he T ht] with t hb ha
  rw [← ha.deriv]
  exact hb

omit [IsFiniteMeasure ν] in
/-- Assembly from a single internal energy functional, when differentiable
translation and evolution lifts are available. -/
theorem global_of_variational {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {i : K →L[ℝ] Slice.Space (cylinder ν)} {E : Energy (Y × ℝ)}
    (h : ∀ T, 0 < T → f.VariationalWindow m n i E T) :
    f.Global m n ∧
      ∀ T, 0 < T → ∀ᵐ t ∂window T, HasDerivAt (orbit E (m t) (n t)) (f.τ t) 0 :=
  ⟨fun T ht => (h T ht).tests.1, fun T ht => (h T ht).tests.2⟩

end Flow

namespace Waves.Medium

/-- The first-order amplitude condition on the original vector force
residual, using the spatial and temporal derivatives of both plane waves. -/
def FirstOrder (d : Medium) (σ k ω : ℝ) (a b : ℂ) : Prop :=
  ∀ x t, HasDerivAt
    (d.perturb σ (plane k ω a x t) (plane k ω b x t) (deriv (plane k ω a x) t)
      (deriv (deriv (fun z => plane k ω a z t)) x)
      (deriv (deriv (fun z => plane k ω b z t)) x)) 0 0

theorem firstOrder_iff (d : Medium) {σ : ℝ} (hσ : σ^2 = 1) (k ω : ℝ) (a b : ℂ) :
    d.FirstOrder σ k ω a b ↔ ∀ x t, d.mode σ k ω a b x t = 0 := by
  have hd (x t : ℝ) := d.linearization hσ (plane k ω a x t) (plane k ω b x t)
    (deriv (plane k ω a x) t) (deriv (deriv (fun z => plane k ω a z t)) x)
      (deriv (deriv (fun z => plane k ω b z t)) x)
  constructor
  · intro h x t
    apply xy_injective
    rw [map_zero]
    exact (hd x t).unique (h x t)
  · intro h x t
    have hz : xy (d.mode σ k ω a b x t) = 0 := by rw [h, map_zero]
    unfold mode at hz
    exact hz ▸ hd x t

/-- Theorem 1.5(c), nonnegative exchange-only branch, directly in terms
of the two linearized undamped force equations. -/
theorem force_dispersion {d : Medium} (h : d.Stable) (hz : d.K = 0)
    (k : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    (∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ d.FirstOrder 1 k ω a b ∧ d.FirstOrder (-1) k ω b a)
      ↔ ω = (Real.sqrt (2*d.eff*d.J)/d.s) * |k| * Real.sqrt (1+d.plus/(2*d.J)*k^2) := by
  simp_rw [firstOrder_iff d (by norm_num : (1:ℝ)^2 = 1),
    firstOrder_iff d (by norm_num : (-1:ℝ)^2 = 1)]
  exact h.dispersion hz k hω

end Waves.Medium

namespace Sigma

/-- Theorem 1.5(c), stationary conservative wall. The first variation
refers to the full three-dimensional action. The rescaled profile inherits
the a.e. longitudinal limits, and its integrated width uses the same area. -/
theorem stationary_wall {ν : Measure Plane} [IsFiniteMeasure ν]
    {n : Profile} (h : FiniteWall ν n) {S A K c v : ℝ}
    (hS : S = ν.real Set.univ) (hp : 0 < S)
    (hA : 0 < A) (hK : 0 < K) (hc : 0 < c)
    (hs : HasDerivAt (fun a => spatialAction ν A K c v (dilate a n)) 0 1) :
    let n₀ := dilate (factor c v) n
    A*(1-v^2/c^2)*total ν (long n) = A*total ν (trans n) + K*total ν (anis n) ∧
    0 < A*total ν (trans n) + K*total ν (anis n) ∧ |v| < c ∧
    FiniteWall ν n₀ ∧ 0 < width ν n ∧
    width ν n = width ν n₀ * factor c v ∧
    spatialAction ν A K c v n = -factor c v * energy ν A K n₀ ∧
    ((∀ y x, euler A K c v n y x = 0) → ∀ y x, euler A K c 0 n₀ y x = 0) := by
  have hν : ν Set.univ ≠ 0 := by
    intro hz
    rw [hS, Measure.real, hz, ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp
  have hd := h.variation hs
  obtain ⟨hr,_,hz,hv⟩ := h.ceiling hν hA hK hc hd
  exact ⟨pohozaev hd, hr, hv, h.dilate (Real.sqrt_pos.mpr hz),
    div_pos (h.positive hν) (mul_pos (by norm_num) (hS ▸ hp)), contraction ν n hz,
    (h.action_eq A K c v).symm.trans (lorentz_action ν A K n hz), static_euler hz⟩

end Sigma

end MicromagneticDynamicsLaw.Ferri
