-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainSlab
public import MicromagneticDynamicsLaw.PlaneChainLaws
public import MicromagneticDynamicsLaw.PlaneChainExample

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Skyrmion

/-! # First variations for the planar force and power laws

* `first_variations` gives spatial and temporal tests and both AC statements.
* `Chart.Robin.power` allows a pinning energy and instantaneous applied field.
* `Chart.Motion.unpinned` and `Chart.Motion.pure` give the inputs used by
  `Bridge.theorem_1_3_c` and `Bridge.theorem_1_3_d_neutral` and the finite-window law.
* The configuration can be L², a closed first-jet graph, or any normed space
  with a continuous linear projection to the physical L² perturbation.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Film} {L : Flow F} {B ref : Vec} {A : Box}

/-- All planar directions at positive times, and time derivatives a.e. for
internal energy and internal plus static Zeeman energy. Pinning enters
separately in Chart.Robin.power. Integrability of the displayed internal
pairings is part of the conclusion, even on a slab of infinite volume. -/
theorem first_variations {C : Chart F E} {f : E → ℝ} {P : ℝ → Field F.μ}
    (hf : ContDiff ℝ 1 f) (hr : C.Represents ref) (hm : C.Motion)
    (hinv : C.Invariant f) (h : ∀ t, 0 < t → C.Robin f L B (P t) t)
    (hl : Localization F B ref) :
    (∀ t, 0 < t → L.Translation (C.energy f) B (P t) t) ∧
    (∀ t, 0 < t → ∀ v,
      Integrable (fun p => ⟪L.internalGradient B (P t) t p,
        deriv (fun r => shift F.m t v r p) 0⟫) F.μ ∧
      HasDerivAt (fun r => C.energy f (shift F.m t v r))
        (∫ p, ⟪L.internalGradient B (P t) t p,deriv (fun r => shift F.m t v r p) 0⟫ ∂F.μ) 0) ∧
    (∀ r, 0 < r → AbsolutelyContinuousOnInterval (Flow.internal F (C.energy f)) 0 r ∧
      AbsolutelyContinuousOnInterval (Flow.energy F (C.energy f) B ref) 0 r) ∧
    (∀ᵐ t, 0 < t →
      Integrable (fun p => ⟪L.internalGradient B (P t) t p,deriv (fun r => F.m (r,p)) t⟫) F.μ ∧
      HasDerivAt (Flow.internal F (C.energy f))
        (∫ p, ⟪L.internalGradient B (P t) t p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t ∧
      HasDerivAt (Flow.energy F (C.energy f) B ref) ⟪L.gradient t - P t,F.p t⟫ t) := by
  refine ⟨fun t ht => (h t ht).translation hf hr ht hm hinv (hl.control.atTime ht.le),
    fun t ht => (h t ht).all_shifts hf hr ht hm hinv (hl.control.atTime ht.le),
    fun _ hu => ⟨hm.internal_ac hf hu,hm.energy_ac hf hl hu⟩,?_⟩
  have hi : ∀ᵐ t, 0 < t → Integrable (F.work B T t) F.μ :=
    ae_positive fun r hu => (hl.control.time r hu).prod_right_ae
  filter_upwards [hm.temporal,hi,hm.energy_ae hf hr h hl] with t hd hw he ht
  refine ⟨?_,(h t ht).time_deriv hf hr ht (hd ht) (hw ht),he ht⟩
  apply ((h t ht).test ht (hr.time ht (hd ht).hasDerivAt) (hw ht)).1.congr
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [(F.time_derivative ht.le hp).deriv]

/-- On either geometry the C¹ L² class needs no extra path hypotheses. -/
theorem values_unpinned {f : Field F.μ → ℝ} (hf : ContDiff ℝ 1 f)
    (hl : Localization F B ref) (hinv : (values F ref).Invariant f)
    (h : ∀ t, 0 < t → (values F ref).Robin f L B 0 t)
    (hs : 0 < L.s) (hβ : L.β = 0) (hd : L.d = 0) :
    Unpinned L ((values F ref).energy f) B ref :=
  (values_motion hl).unpinned hf (values_represents hl) hinv h hl hs hβ hd

/-- For the H¹ periodic graph the film alone supplies the path hypotheses.
The energy and its weak derivative are intrinsic to the closed subspace. -/
theorem periodic_unpinned (hS : F.S = A.cell F.h) (hp : PeriodicCell F.m A)
    {f : periodicGraph F A ref → ℝ} (hf : ContDiff ℝ 1 f)
    (hinv : (periodic F A ref).Invariant f)
    (h : ∀ t, 0 < t → (periodic F A ref).Robin f L B 0 t)
    (hs : 0 < L.s) (hβ : L.β = 0) (hd : L.d = 0) :
    Unpinned L ((periodic F A ref).energy f) B ref :=
  (periodic_motion hS hp ref).unpinned hf (periodic_represents hS hp ref) hinv h
    (Localization.periodic hS B ref) hs hβ hd

/-- On the infinite slab the extra strong regularity concerns the first jet.
Time and space derivatives of the scalar functional are conclusions. -/
theorem localized_unpinned (hS : F.S = slab F.h) (hl : Localization F B ref)
    (hz : ∀ t, 0 ≤ t → MemLp (partialField F.m t (0,Stress.normal)) 2 F.μ)
    (hm : (jets F ref).Motion) {f : slabGraph F ref → ℝ} (hf : ContDiff ℝ 1 f)
    (hinv : (localized F ref).Invariant f)
    (h : ∀ t, 0 < t → (localized F ref).Robin f L B 0 t)
    (hs : 0 < L.s) (hβ : L.β = 0) (hd : L.d = 0) :
    Unpinned L ((localized F ref).energy f) B ref :=
  (localized_motion hS hl hz hm).unpinned hf (localized_represents hS hl hz) hinv h
    hl hs hβ hd

end MicromagneticDynamicsLaw.PlaneChain
