-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeLaw

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

section Splitting
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def neel (x y : E) : E := (1/2:ℝ) • (x-y)
def cant (x y : E) : E := (1/2:ℝ) • (x+y)

theorem first_split (x y : E) : neel x y + cant x y = x := by
  unfold neel cant
  module

theorem second_split (x y : E) : -neel x y + cant x y = y := by
  unfold neel cant
  module

end Splitting

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem density_eq {q : Slice (Field μ)} {m : X → V} (h : q.Represents m) :
    q.P = ∫ r, Canting.density m q.x q.p r ∂μ := by
  rw [Slice.P, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with r hr
  change ⟪(q.eval r).jx,(q.eval r).p⟫ = _
  rw [hr.rotX]
  rfl

def cantBound (B : ℝ) (x y p v : Field μ) :=
  2 * (B * ‖x‖ * ‖p‖ + ‖y‖ * ‖p‖ + ‖x‖ * ‖v‖ + B * ‖y‖ * ‖v‖)

/-- The four terms in the residual have the physical half-difference and
half-sum fields and the corresponding L² derivatives as arguments. -/
def cantIntegral (n c : X → V) (x y p v : Field μ) :=
  2 * ∫ r, (Canting.density c x p r + Canting.density n y p r +
    Canting.density n x v r + Canting.density c y v r) ∂μ

/-- Transfer of the Sobolev estimate to the Hilbert-space gyrotropies. -/
theorem canting {q l : Slice (Field μ)} {m w : X → V}
    (hq : q.Represents m) (hl : l.Represents w)
    (hm : AEStronglyMeasurable m μ) (hw : AEStronglyMeasurable w μ)
    {B : ℝ} (hb : 0 ≤ B) (hc : ∀ᵐ r ∂μ, ‖cant m w r‖ ≤ B) :
    let n := neel m w
    let c := cant m w
    let x := neel q.x l.x
    let y := cant q.x l.x
    let p := neel q.p l.p
    let v := cant q.p l.p
    q.P+l.P = cantIntegral n c x y p v ∧ |q.P+l.P| ≤ cantBound B x y p v := by
  have hn : AEStronglyMeasurable (neel m w) μ := (hm.sub hw).const_smul (1/2:ℝ)
  have hd : AEStronglyMeasurable (cant m w) μ := (hm.add hw).const_smul (1/2:ℝ)
  have hu : ∀ᵐ r ∂μ, ‖neel m w r + cant m w r‖ = 1 := by
    filter_upwards [hq] with r hr
    rw [← Pi.add_apply, first_split]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, hr.unit, one_pow]
  have hv : ∀ᵐ r ∂μ, ‖-neel m w r + cant m w r‖ = 1 := by
    filter_upwards [hl] with r hr
    rw [← Pi.neg_apply, ← Pi.add_apply, second_split]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, hr.unit, one_pow]
  have he := Canting.canting_estimate (neel m w) (cant m w)
    (neel q.x l.x) (cant q.x l.x) (neel q.p l.p) (cant q.p l.p) hn hd hu hv B hb hc
  simp only [first_split, second_split] at he
  rw [density_eq hq, density_eq hl]
  exact he

theorem gyro_split (a b : Ferri.Material) (P Q : ℝ) :
    Pnet a b P Q = (a.s-b.s)/2*(P-Q) + (a.s+b.s)/2*(P+Q) := by
  unfold Pnet
  ring

variable [IsFiniteMeasure ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

variable {C : Coupled ν K} {J : TestSpace ν} {a b : Path ν} {f : Flow (Space ν)}
    {t T : ℝ}

/-- In the common chart the physical canting is half the difference of
the perturbations. The reference cancels even on an infinite cylinder. -/
def cantField (a b : Path ν) (t : ℝ) : Space ν := neel (a.u t) (b.u t)

omit [IsFiniteMeasure ν] in
theorem cant_ae (R : Reference ν) (a b : Path ν) (t : ℝ) :
    cant (R.wall (a.u t)) (-R.wall (b.u t)) =ᵐ[cyl ν] cantField a b t := by
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (a.u t-b.u t), Lp.coeFn_sub (a.u t) (b.u t)]
    with r hs hd
  unfold cantField neel cant
  simp only [hs, hd, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  unfold Reference.wall
  rw [← sub_eq_add_neg, add_sub_add_left_eq_sub]

def remainderBound (a b : Path ν) (t B : ℝ) :=
  cantBound B (cant (a.g t 0) (b.g t 0)) (neel (a.g t 0) (b.g t 0))
    (cant (a.p t) (b.p t)) (neel (a.p t) (b.p t))

def remainderIntegral (R : Reference ν) (a b : Path ν) (t : ℝ) :=
  cantIntegral (neel (R.wall (a.u t)) (-R.wall (b.u t)))
    (cant (R.wall (a.u t)) (-R.wall (b.u t))) (cant (a.g t 0) (b.g t 0))
    (neel (a.g t 0) (b.g t 0)) (cant (a.p t) (b.p t)) (neel (a.p t) (b.p t))

theorem AtTime.canting_estimate (h : AtTime C J a b (f.q t) (f.l t) t)
    (hm : Model C f a b) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ᵐ r ∂cyl ν, ‖cantField a b t r‖ ≤ B) :
    f.P t = (f.a.s-f.b.s)/2*(f.p₁ t-f.p₂ t) +
      (f.a.s+f.b.s)/2*remainderIntegral C.R a b t ∧
    f.p₁ t+f.p₂ t = remainderIntegral C.R a b t ∧
    |f.p₁ t+f.p₂ t| ≤ remainderBound a b t B := by
  have he := canting (h.first_rep hm.translations) (h.second_rep hm.translations)
    (C.T.meas.add (Lp.aestronglyMeasurable _)) (C.T.meas.add (Lp.aestronglyMeasurable _)).neg
    hb (by filter_upwards [cant_ae C.R a b t,hc] with r hr hz; rw [hr]; exact hz)
  dsimp only at he
  rw [h.one.dx, h.two.dx, h.one.dt, h.two.dt] at he
  have e (x y : Space ν) : neel x (-y) = cant x y := by simp [neel, cant]
  have e' (x y : Space ν) : cant x (-y) = neel x y := by simp [neel, cant, sub_eq_add_neg]
  rw [e, e, e', e'] at he
  have hi : f.p₁ t+f.p₂ t = remainderIntegral C.R a b t := he.1
  refine ⟨?_, hi, he.2⟩
  rw [Flow.P, gyro_split, hi]

/-- Vanishing of canting on a time neighborhood makes both its
longitudinal and time derivatives vanish at the test time. -/
theorem AtTime.zero_canting (h : AtTime C J a b (f.q t) (f.l t) t)
    (hm : Model C f a b) (hz : ∀ᶠ s in 𝓝 t, cantField a b s = 0) :
    f.p₁ t + f.p₂ t = 0 := by
  have he : a.u =ᶠ[𝓝 t] b.u := by
    filter_upwards [hz] with s hs
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left (by norm_num))
  obtain ⟨k,hk⟩ := h.first.space
  obtain ⟨j,hj⟩ := h.second.space
  have hx := (J.strong_wall C.T hm.translations h.first.sphere.self_of_nhds
    h.first.weak.self_of_nhds hk).value
  have hy := (J.strong_wall C.T hm.translations h.second.sphere.self_of_nhds
    h.second.weak.self_of_nhds hj).value
  rw [he.self_of_nhds] at hx
  have eqx := hx.unique hy
  obtain ⟨_,hp⟩ := h.first.time
  obtain ⟨_,hv⟩ := h.second.time
  have eqp := hp.value.unique (hv.value.congr_of_eventuallyEq he)
  have hb : ∀ᵐ p ∂cyl ν, ‖cantField a b t p‖ ≤ 0 := by
    rw [hz.self_of_nhds]
    filter_upwards [Lp.coeFn_zero (E := V) (p := 2) (μ := cyl ν)] with p h0
    change (0 : Space ν) p = (0 : V) at h0
    exact le_of_eq ((congrArg norm h0).trans norm_zero)
  have bound := (h.canting_estimate hm le_rfl hb).2.2
  simpa [remainderBound, cantBound, neel, eqx, eqp] using bound

omit [CompleteSpace K] in
/-- A uniform bound of one is automatic. A sharper B can be supplied to
the pointwise estimate without changing any derivative hypothesis. -/
theorem AtTime.unit_canting (h : AtTime C J a b (f.q t) (f.l t) t) :
    ∀ᵐ p ∂cyl ν, ‖cantField a b t p‖ ≤ 1 := by
  filter_upwards [cant_ae C.R a b t, h.first.sphere.self_of_nhds,
    h.second.sphere.self_of_nhds] with p he hx hy
  rw [← he, cant, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hn := norm_add_le (C.R.wall (a.u t) p) (-C.R.wall (b.u t) p)
  rw [norm_neg, hx, hy] at hn
  linarith

end Bridge

end MicromagneticDynamicsLaw.Ferri
