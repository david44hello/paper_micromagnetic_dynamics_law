-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainVariation

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Skyrmion

/-! # All planar directions and the internal plus pinning power law -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Film} {L : Flow F} {B ref : Vec} {pin : Field F.μ} {t : ℝ}
  {C : Chart F E} {f g : E → ℝ}

namespace Chart

/-- Linear combination of the two generating translation tests. This gives
every directional first variation without assuming a joint orbit derivative. -/
theorem Robin.all_shifts (h : C.Robin f L B pin t) (hf : ContDiff ℝ 1 f)
    (hr : C.Represents ref) (ht : 0 < t) (hm : C.Motion) (hinv : C.Invariant f)
    {b : Vec} (hc : F.AtTime B b t) (v : Dynamics.Plane) :
    Integrable (fun p => ⟪L.internalGradient B pin t p,deriv (fun r => shift F.m t v r p) 0⟫) F.μ ∧
    HasDerivAt (fun r => C.energy f (shift F.m t v r))
      (∫ p, ⟪L.internalGradient B pin t p,deriv (fun r => shift F.m t v r p) 0⟫ ∂F.μ) 0 := by
  have H := h.translation hf hr ht hm hinv hc
  let k (w : Event) (p : Space) := ⟪L.internalGradient B pin t p,D w F.m (t,p)⟫
  have hx : Integrable (k X) F.μ :=
    (h.test ht (hr.space ht (hm.spatial t ht ex (by simp)).hasDerivAt) hc.dx).1
  have hy : Integrable (k Y) F.μ :=
    (h.test ht (hr.space ht (hm.spatial t ht ey (by simp)).hasDerivAt) hc.dy).1
  have h₁ : (∫ p, k X p ∂F.μ) = 0 := L.test_zero ht H (v := ex) (by simp)
  have h₂ : (∫ p, k Y p ∂F.μ) = 0 := L.test_zero ht H (v := ey) (by simp)
  have hv : axis v = v.1 • X + v.2 • Y := by
    rcases v with ⟨x,y⟩
    simp [axis,X,Y,ex,ey,Prod.mk_add_mk,Prod.smul_mk]
  have he : (fun p => ⟪L.internalGradient B pin t p,deriv (fun r => shift F.m t v r p) 0⟫)
      =ᵐ[F.μ] (fun p => v.1 * k X p + v.2 * k Y p) := by
    filter_upwards [ae_restrict_mem F.measurable] with p hp
    rw [(F.shift_derivative ht.le v (F.sub hp)).deriv,hv]
    simp only [k,D,map_add,map_smul,inner_add_right,real_inner_smul_right]
  refine ⟨((hx.const_mul v.1).add (hy.const_mul v.2)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add (hx.const_mul _) (hy.const_mul _),
    integral_const_mul,integral_const_mul,h₁,h₂,mul_zero,mul_zero,add_zero]
  exact (hasDerivAt_const (0:ℝ) (C.energy f (fun p => F.m (t,p)))).congr_of_eventuallyEq
    (.of_forall (H.invariant v))

/-- A pinning functional may break translation symmetry. Its equation
identifies the derivative on all tangent tests with an L² pinning gradient. -/
def Pinning (C : Chart F E) (g : E → ℝ) (pin : Field F.μ) (t : ℝ) : Prop :=
  ∀ w : E, (F.spin t).Tangent (C.value w) → fderiv ℝ g (C.path t) w = ⟪pin,C.value w⟫

theorem Pinning.time_deriv (h : C.Pinning g pin t) (hg : ContDiff ℝ 1 g)
    (hr : C.Represents ref) (ht : 0 < t) (hd : DifferentiableAt ℝ C.path t) :
    HasDerivAt (Flow.internal F (C.energy g))
      (∫ p, ⟪pin p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t := by
  have he : C.value (deriv C.path t) = F.p t := by
    apply Lp.ext
    filter_upwards [hr.time ht hd.hasDerivAt,F.coe t T (by simp)] with p hw hp
    rw [hw,Film.p,hp,clock_eq ht.le]
  have ht' : (F.spin t).Tangent (C.value (deriv C.path t)) := by
    rw [he]
    exact F.tangent_field t T (by simp)
  have hc := ((hg.differentiable one_ne_zero) (C.path t)).hasFDerivAt.comp_hasDerivAt
    t hd.hasDerivAt
  refine hc.congr_deriv ?_
  rw [h _ ht',he,Film.p,Flow.pin_pair ht.le pin (v := T) (by simp)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [(F.time_derivative ht.le hp).deriv]

/-- Instantaneous power for general torques. Both first variations are
consequences of the configuration derivative, including for the pinning term. -/
theorem Robin.power (h : C.Robin f L B pin t) (hu : C.Pinning g pin t)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hr : C.Represents ref)
    (ht : 0 < t) (hm : C.Motion) (hd : DifferentiableAt ℝ C.path t)
    (hinv : C.Invariant f) {b : Vec} (hc : F.AtTime B b t)
    (hi : Integrable (F.work B T t) F.μ) :
    HasDerivAt (fun r => Flow.internal F (C.energy f) r + Flow.internal F (C.energy g) r)
      (L.sotPower t + F.power B t - L.α * L.s * (F.gram t).Dt -
        L.s * dot L.u (F.gram t).P + L.β * L.s * dot L.u (F.gram t).C) t :=
  L.power ht (h.translation hf hr ht hm hinv hc) hc hi (h.time_deriv hf hr ht hd hi)
    (hu.time_deriv hg hr ht hd)

/-- The internal plus static Zeeman energy is absolutely continuous without
a separate hypothesis on its time regularity or an adiabatic drive. -/
theorem Motion.energy_ac (hm : C.Motion) (hf : ContDiff ℝ 1 f)
    (hl : Localization F B ref) {r : ℝ} (hr : 0 < r) :
    AbsolutelyContinuousOnInterval (Flow.energy F (C.energy f) B ref) 0 r :=
  (hm.internal_ac hf hr).add
    (F.zeeman_motion B ref hr hl.control.projection (hl.control.time r hr)).ac

/-- Time first variation including the static Zeeman term, with only the
internal Robin equation. The instantaneous pinning gradient may vary in time. -/
theorem Motion.energy_ae (hm : C.Motion) (hf : ContDiff ℝ 1 f) (hr : C.Represents ref)
    {P : ℝ → Field F.μ} (h : ∀ t, 0 < t → C.Robin f L B (P t) t)
    (hl : Localization F B ref) :
    ∀ᵐ t, 0 < t → HasDerivAt (Flow.energy F (C.energy f) B ref)
      ⟪L.gradient t - P t,F.p t⟫ t := by
  have hz : ∀ᵐ t, 0 < t → HasDerivAt (F.zeeman B ref) (-F.power B t) t :=
    ae_positive fun r hr' =>
      (F.zeeman_motion B ref hr' hl.control.projection (hl.control.time r hr')).ae_derivative
  have hi : ∀ᵐ t, 0 < t → Integrable (F.work B T t) F.μ :=
    ae_positive fun r hr' => (hl.control.time r hr').prod_right_ae
  filter_upwards [hm.temporal,hz,hi] with t hd h₁ h₂ ht
  have hc := ((hf.differentiable one_ne_zero) (C.path t)).hasFDerivAt.comp_hasDerivAt
    t (hd ht).hasDerivAt
  refine (hc.add (h₁ ht)).congr_deriv ?_
  rw [((h t ht).test ht (hr.time ht (hd ht).hasDerivAt) (h₂ ht)).2,
    L.test_eq ht B (P t) (v := T) (by simp) (h₂ ht),Film.power,add_neg_cancel_right]

end Chart

end MicromagneticDynamicsLaw.PlaneChain
