-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainCore

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace

/-! # Weak natural boundary tests for Theorem 1.3(c,d)

A continuous linear projection reads the physical perturbation of a configuration.
The weak boundary condition is a variational equation on this space. Neither
scalar absolute continuity nor a first variation along a curve is input.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Film} {L : Flow F} {B ref : Vec} {pin : Field F.μ} {t : ℝ}

namespace Chart

variable (C : Chart F E)

/-- The physical functional on configurations given as maps. -/
def energy (f : E → ℝ) (m : Space → Vec) := f (C.encode m)

/-- Translation invariance of the internal energy on the solution profiles. -/
def Invariant (f : E → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ v r, f (C.orbit t v r) = f (C.path t)

/-- Strong regularity of the configuration, with only the two generating
translation directions needed. The time derivative need only exist a.e. -/
structure Motion : Prop where
  spatial : ∀ t, 0 < t → ∀ v, v ∈ ({ex,ey} : Set Dynamics.Plane) →
    DifferentiableAt ℝ (C.orbit t v) 0
  temporal : ∀ᵐ t, 0 < t → DifferentiableAt ℝ C.path t
  ac : ∀ r, 0 < r → AbsolutelyContinuousOnInterval C.path 0 r

/-- Weak Robin first variation on all tangent tests for which the uniform
field has finite work. No L² assumption on a constant field on the slab. -/
def Robin (f : E → ℝ) (L : Flow F) (B : Vec) (pin : Field F.μ) (t : ℝ) : Prop :=
  ∀ w : E, (F.spin t).Tangent (C.value w) →
    Integrable (fun p => ⟪B,C.value w p⟫) F.μ →
    fderiv ℝ f (C.path t) w = ∫ p, ⟪L.internalGradient B pin t p,C.value w p⟫ ∂F.μ

variable {C} {f : E → ℝ}

/-- The full internal pairing is integrable on every admissible tangent test. -/
theorem integrable_pair (L : Flow F) (pin : Field F.μ) (ht : 0 < t)
    {u : Field F.μ} (hu : (F.spin t).Tangent u)
    (hi : Integrable (fun p => ⟪B,u p⟫) F.μ) :
    Integrable (fun p => ⟪L.internalGradient B pin t p,u p⟫) F.μ := by
  apply ((L2.integrable_inner (𝕜 := ℝ) (L.gradient t - pin) u).add hi).congr
  filter_upwards [Lp.coeFn_sub (L.gradient t) pin,L.gradient_ae ht,hu] with p hs he hp
  change ⟪F.m (clock t,p),u p⟫ = 0 at hp
  rw [clock_eq ht.le] at hp
  rw [Pi.add_apply,hs,Pi.sub_apply,he,Flow.internalGradient,inner_add_left,
    tangent_pair _ _ _ hp]

/-- Apply the boundary equation to a lifted derivative. The tangency is a
consequence of the unit constraint on the film, including at slab faces. -/
theorem Robin.test (h : C.Robin f L B pin t) (ht : 0 < t)
    {w : E} {v : Event} (hw : ∀ᵐ p ∂F.μ, C.value w p = D v F.m (t,p))
    (hi : Integrable (F.work B v t) F.μ) :
    Integrable (fun p => ⟪L.internalGradient B pin t p,D v F.m (t,p)⟫) F.μ ∧
    fderiv ℝ f (C.path t) w = L.test B pin t v := by
  have htan : (F.spin t).Tangent (C.value w) := by
    filter_upwards [hw,ae_restrict_mem F.measurable] with p he hp
    change ⟪F.m (clock t,p),C.value w p⟫ = 0
    rw [he,clock_eq ht.le]
    exact F.tangent ht.le (F.sub hp) v
  have hB : Integrable (fun p => ⟪B,C.value w p⟫) F.μ := by
    apply hi.congr
    filter_upwards [hw] with p he
    rw [he]
    rfl
  have he : (fun p => ⟪L.internalGradient B pin t p,C.value w p⟫) =ᵐ[F.μ]
      (fun p => ⟪L.internalGradient B pin t p,D v F.m (t,p)⟫) := by
    filter_upwards [hw] with p hp
    rw [hp]
  exact ⟨(integrable_pair L pin ht htan hB).congr he, (h w htan hB).trans (integral_congr_ae he)⟩

/-- Spatial chain rule in any planar direction having a strong orbit derivative. -/
theorem Robin.shift_deriv (h : C.Robin f L B pin t) (hf : ContDiff ℝ 1 f)
    (hr : C.Represents ref) (ht : 0 < t) {v : Dynamics.Plane}
    (hd : DifferentiableAt ℝ (C.orbit t v) 0)
    (hi : Integrable (F.work B (axis v) t) F.μ) :
    HasDerivAt (fun r => C.energy f (shift F.m t v r))
      (∫ p, ⟪L.internalGradient B pin t p,deriv (fun r => shift F.m t v r p) 0⟫ ∂F.μ) 0 := by
  have hc := ((hf.differentiable one_ne_zero) (C.orbit t v 0)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hd.hasDerivAt
  refine hc.congr_deriv ?_
  rw [orbit_zero, (h.test ht (hr.space ht hd.hasDerivAt) hi).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [(F.shift_derivative ht.le v (F.sub hp)).deriv]

/-- Internal time derivative at a regular time with finite uniform-field work.
The applied field and pinning gradient may be chosen separately at each time. -/
theorem Robin.time_deriv (h : C.Robin f L B pin t) (hf : ContDiff ℝ 1 f)
    (hr : C.Represents ref) (ht : 0 < t) (hd : DifferentiableAt ℝ C.path t)
    (hi : Integrable (F.work B T t) F.μ) :
    HasDerivAt (Flow.internal F (C.energy f))
      (∫ p, ⟪L.internalGradient B pin t p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t := by
  have hc := ((hf.differentiable one_ne_zero) (C.path t)).hasFDerivAt.comp_hasDerivAt
    t hd.hasDerivAt
  refine hc.congr_deriv ?_
  rw [(h.test ht (hr.time ht hd.hasDerivAt) hi).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [(F.time_derivative ht.le hp).deriv]

theorem Robin.translation (h : C.Robin f L B pin t) (hf : ContDiff ℝ 1 f)
    (hr : C.Represents ref) (ht : 0 < t) (hm : C.Motion) (hinv : C.Invariant f)
    {b : Vec} (hc : F.AtTime B b t) :
    L.Translation (C.energy f) B pin t := by
  refine ⟨hinv t ht,fun v hv => h.shift_deriv hf hr ht (hm.spatial t ht v hv) ?_⟩
  rcases (show v = ex ∨ v = ey by simpa using hv) with rfl | rfl
  · exact hc.dx
  · exact hc.dy

theorem Motion.internal_ac (hm : C.Motion) (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) :
    AbsolutelyContinuousOnInterval (Flow.internal F (C.energy f)) 0 r :=
  ac_comp (f := f) (u := C.path) hf (hm.ac r hr)

/-- A pure adiabatic flow satisfies the full variational input of the
dynamical bridge, including scalar absolute continuity. -/
theorem Motion.unpinned (hm : C.Motion) (hf : ContDiff ℝ 1 f)
    (hr : C.Represents ref) (hinv : C.Invariant f)
    (h : ∀ t, 0 < t → C.Robin f L B 0 t)
    (hl : Localization F B ref) (hs : 0 < L.s) (hβ : L.β = 0) (hd : L.d = 0) :
    Unpinned L (C.energy f) B ref := by
  refine ⟨hs,hβ,hd,hl,fun t ht => (h t ht).translation hf hr ht hm hinv
    (hl.control.atTime ht.le),.inr (fun _ h' => hm.internal_ac hf h'),?_⟩
  filter_upwards [hm.temporal] with t hd' ht hi
  exact (h t ht).time_deriv hf hr ht (hd' ht) hi

/-- Finite-window drive identities, with Zeeman energy included. -/
theorem Motion.pure (hm : C.Motion) (hf : ContDiff ℝ 1 f)
    (hr : C.Represents ref) (hinv : C.Invariant f)
    (h : ∀ t, 0 < t → C.Robin f L B 0 t)
    (hl : Localization F B ref) (hs : 0 < L.s) (hβ : L.β = 0) (hd : L.d = 0) :
    Skyrmion.Gram.PureDrive F.gram (Flow.energy F (C.energy f) B ref) L.α L.s L.u :=
  (hm.unpinned hf hr hinv h hl hs hβ hd).driven_windows

end Chart

end MicromagneticDynamicsLaw.PlaneChain
