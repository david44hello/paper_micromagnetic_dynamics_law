-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.Switching

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.SwitchChain

open MeasureTheory Set Filter Topology
open MicromagneticDynamicsLaw.Switching
open scoped RealInnerProductSpace

/-! Time chain rule for Theorem 1.4. The spatial domain of the energy is the
graph of the distributional gradient, with the product L² norm. In particular
a derivative in the L² topology of the magnetization alone is unnecessary. -/

abbrev GraphSpace (Ω : Set Vec) := Switching.Field (volume.restrict Ω) × Grad Ω

def graph (Ω : Set Vec) : Set (GraphSpace Ω) := {q | WeakGradient q.1 q.2}

variable {Ω : Set Vec} {u : Motion (volume.restrict Ω)} {T α γ s : ℝ}
  {G Q : ℝ → Grad Ω} {F : GraphSpace Ω → ℝ}

/-- Time representatives of the magnetization and its three spatial derivatives.
The gradient of the velocity is the time derivative of the spatial gradient. -/
structure GraphPath (u : Motion (volume.restrict Ω)) (G Q : ℝ → Grad Ω) (T : ℝ) : Prop where
  sphere : SpherePath u T
  spatial : ∀ t ∈ Icc 0 T, WeakGradient (u.m t) (G t)
  gradAC : AbsolutelyContinuousOnInterval G 0 T
  gradDeriv : ∀ᵐ t ∂window T, HasDerivAt G (Q t) t
  weakVelocity : ∀ᵐ t ∂window T, WeakGradient (u.p t) (Q t)

/-- Weak natural boundary condition. At almost every time the same spatial
first variation pairs with the raw field for *every* tangent H¹ test.
The derivative only has to exist within the weak gradient graph. -/
def WeakRobin (u : Motion (volume.restrict Ω)) (G : ℝ → Grad Ω)
    (T s : ℝ) (F : GraphSpace Ω → ℝ) : Prop :=
  ∀ᵐ t ∂window T, ∃ D : GraphSpace Ω →L[ℝ] ℝ,
    HasFDerivWithinAt F D (graph Ω) (u.m t, G t) ∧
    ∀ v H, WeakGradient v H → Tangent (u.m t) v → D (v,H) = s * (-⟪u.h t, v⟫)

/-- The trace specifies energy values including both endpoints. -/
def EnergyTrace (u : Motion (volume.restrict Ω)) (G : ℝ → Grad Ω)
    (T : ℝ) (F : GraphSpace Ω → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, u.E t = F (u.m t, G t)

theorem GraphPath.ac (h : GraphPath u G Q T) :
    AbsolutelyContinuousOnInterval (fun t => (u.m t, G t)) 0 T := by
  have h₁ := (ContinuousLinearMap.inl ℝ _ (Grad Ω)).lipschitzWith.comp_absolutelyContinuousOnInterval
    h.sphere.path
  have h₂ := (ContinuousLinearMap.inr ℝ (Switching.Field (volume.restrict Ω)) _).lipschitzWith.comp_absolutelyContinuousOnInterval
    h.gradAC
  apply (h₁.add h₂).congr
  intro t _
  exact Prod.ext (add_zero (u.m t)) (zero_add (G t))

/-- Local Lipschitz continuity on the graph suffices, since the graph path
has compact image, even though its ambient space is infinite-dimensional. -/
theorem GraphPath.energy_ac (h : GraphPath u G Q T) (he : EnergyTrace u G T F)
    (hl : LocallyLipschitzOn (graph Ω) F) :
    AbsolutelyContinuousOnInterval u.E 0 T := by
  let q : ℝ → GraphSpace Ω := fun t => (u.m t, G t)
  have ha : AbsolutelyContinuousOnInterval q 0 T := h.ac
  have hm : MapsTo q (uIcc 0 T) (graph Ω) := by
    rw [uIcc_of_le h.sphere.time_pos.le]
    exact h.spatial
  obtain ⟨K,hK⟩ := (hl.mono hm.image_subset).exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn ha.continuousOn)
  apply (hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) ha).congr
  rw [uIcc_of_le h.sphere.time_pos.le]
  exact fun t ht => (he t ht).symm

variable [IsFiniteMeasure (volume.restrict Ω)]

/-- The sphere constraint supplies tangency, so the velocity is an admissible
weak test. Differentiate the graph trace at interior times only. -/
theorem GraphPath.energy_deriv (h : GraphPath u G Q T) (he : EnergyTrace u G T F)
    (hr : WeakRobin u G T s F) :
    ∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t := by
  filter_upwards [h.sphere.velocity, h.gradDeriv, h.weakVelocity, h.sphere.tangent, hr,
    ae_restrict_mem (μ := volume) measurableSet_Ioc, (countable_singleton T).ae_notMem (window T)]
    with t hm hg hp ht hR hi hn
  obtain ⟨D, hd, hw⟩ := hR
  have hi' := Icc_mem_nhds hi.1 (lt_of_le_of_ne hi.2 hn)
  have dq : HasDerivAt (fun r => (u.m r, G r)) (u.p t, Q t) t := hm.prodMk hg
  rw [← hw _ _ hp ht]
  apply (hd.comp_hasDerivAt t dq ?_).congr_of_eventuallyEq
  · filter_upwards [hi'] with r hr'
    exact he r hr'
  · filter_upwards [hi'] with r hr'
    exact h.spatial r hr'

/-- Current-free Gilbert dynamics with weak natural boundary data yields
the strong switching solution for the tangentially projected field. -/
theorem GraphPath.strong (h : GraphPath u G Q T) (hv : 0 < V (volume.restrict Ω))
    (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂volume.restrict Ω,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : EnergyTrace u G T F) (hl : LocallyLipschitzOn (graph Ω) F)
    (hr : WeakRobin u G T s F) : Strong u.projected T α γ s :=
  h.sphere.strong_of_gilbert hv ha hg hs hb hf (h.energy_ac he hl) (h.energy_deriv he hr)

/-- Theorem 1.4(c)(ii) with the endpoint comparison made on the graph energy. -/
theorem GraphPath.dissipative (h : GraphPath u G Q T) (hv : 0 < V (volume.restrict Ω))
    (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂volume.restrict Ω,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : EnergyTrace u G T F) (hl : LocallyLipschitzOn (graph Ω) F)
    (hr : WeakRobin u G T s F) {z : Vec} (hz : ‖z‖ = 1)
    (hend : F (u.m 0, G 0) ≤ F (u.m T, G T)) :
    α / γ * u.delta z T ≤ u.rms T * T ∧ α / γ * meanDistance u T ≤ u.rms T * T := by
  have sol := h.strong hv ha hg hs hb hf he hl hr
  have hE : u.E 0 ≤ u.E T := by
    rw [he 0 (left_mem_Icc.mpr h.sphere.time_pos.le), he T (right_mem_Icc.mpr h.sphere.time_pos.le)]
    exact hend
  exact dissipative_switching (u := u.projected) sol hz hE

/-- A C¹ extension to the product space in particular gives a derivative
within the graph. Its values off the graph do not enter the conclusion. -/
theorem GraphPath.strong_of_C1 (h : GraphPath u G Q T) (hv : 0 < V (volume.restrict Ω))
    (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂volume.restrict Ω,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : EnergyTrace u G T F) (hF : ContDiff ℝ 1 F)
    (hr : ∀ᵐ t ∂window T, ∀ v H, WeakGradient v H → Tangent (u.m t) v →
      fderiv ℝ F (u.m t, G t) (v,H) = s * (-⟪u.h t, v⟫)) :
    Strong u.projected T α γ s := by
  apply h.strong hv ha hg hs hb hf he hF.locallyLipschitz.locallyLipschitzOn
  filter_upwards [hr] with t ht
  exact ⟨_, (hF.differentiable one_ne_zero _).hasFDerivAt.hasFDerivWithinAt, ht⟩

abbrev ExchangeForm (Ω : Set Vec) := Grad Ω →L[ℝ] Grad Ω →L[ℝ] ℝ

variable {B : ExchangeForm Ω} {R : Switching.Field (volume.restrict Ω) → ℝ}

/-- Quadratic exchange and a separate lower-order field energy. -/
def energy (B : ExchangeForm Ω) (R : Switching.Field (volume.restrict Ω) → ℝ)
    (q : GraphSpace Ω) : ℝ := B q.2 q.2 + R q.1

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem energy_C1 (B : ExchangeForm Ω) (hR : ContDiff ℝ 1 R) :
    ContDiff ℝ 1 (energy B R) :=
  ((B.contDiff.comp contDiff_snd).clm_apply contDiff_snd).add (hR.comp contDiff_fst)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem energy_fderiv (B : ExchangeForm Ω) (hR : ContDiff ℝ 1 R) (q w : GraphSpace Ω) :
    fderiv ℝ (energy B R) q w =
      B w.2 q.2 + B q.2 w.2 + fderiv ℝ R q.1 w.1 := by
  let L := ContinuousLinearMap.snd ℝ (Switching.Field (volume.restrict Ω)) (Grad Ω)
  let M := ContinuousLinearMap.fst ℝ (Switching.Field (volume.restrict Ω)) (Grad Ω)
  have hd := ((B.hasFDerivAt.comp q L.hasFDerivAt).clm_apply L.hasFDerivAt).add
    ((hR.differentiable one_ne_zero (M q)).hasFDerivAt.comp q M.hasFDerivAt)
  rw [show fderiv ℝ (energy B R) q = _ from hd.fderiv]
  change B q.2 w.2 + B w.2 q.2 + fderiv ℝ R q.1 w.1 = _
  rw [add_comm (B q.2 w.2)]

/-- Bilinear exchange needs no derivative of its spatial coefficients. -/
theorem GraphPath.strong_of_form (h : GraphPath u G Q T) (hv : 0 < V (volume.restrict Ω))
    (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂volume.restrict Ω,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : ∀ t ∈ Icc 0 T, u.E t = B (G t) (G t) + R (u.m t)) (hR : ContDiff ℝ 1 R)
    (hr : ∀ᵐ t ∂window T, ∀ v H, WeakGradient v H → Tangent (u.m t) v →
      B H (G t) + B (G t) H + fderiv ℝ R (u.m t) v = s * (-⟪u.h t, v⟫)) :
    Strong u.projected T α γ s := by
  apply h.strong_of_C1 (F := energy B R) hv ha hg hs hb hf he (energy_C1 B hR)
  filter_upwards [hr] with t ht
  intro v H hw hv'
  rw [energy_fderiv B hR]
  exact ht v H hw hv'

section Exchange

omit [IsFiniteMeasure (volume.restrict Ω)]

variable {A : Vec → ℝ}

/-- Multiplication of a spin field by an essentially bounded scalar coefficient. -/
def coefficientMap (hA : MemLp A ⊤ (volume.restrict Ω)) :
    Switching.Field (volume.restrict Ω) →L[ℝ] Switching.Field (volume.restrict Ω) :=
  let b := hA.toLp A
  LinearMap.mkContinuous
    { toFun := fun v => b • v
      map_add' := Lp.add_smul b
      map_smul' := fun c v => (Lp.smul_comm c b v).symm }
    ‖b‖ (fun v => Lp.norm_smul_le b v)

theorem coefficientMap_ae (hA : MemLp A ⊤ (volume.restrict Ω))
    (v : Switching.Field (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, coefficientMap hA v x = A x • v x := by
  have h : ∀ᵐ x ∂volume.restrict Ω, coefficientMap hA v x = (hA.toLp A) x • v x :=
    Lp.coeFn_lpSMul (hA.toLp A) v
  filter_upwards [h, hA.coeFn_toLp] with x hx hax
  rw [hx, hax]

theorem coefficientMap_inner (hA : MemLp A ⊤ (volume.restrict Ω))
    (v w : Switching.Field (volume.restrict Ω)) :
    Integrable (fun x => A x * ⟪v x, w x⟫) (volume.restrict Ω) ∧
    ⟪coefficientMap hA v, w⟫ = ∫ x in Ω, A x * ⟪v x, w x⟫ := by
  have e : (fun x => ⟪coefficientMap hA v x, w x⟫) =ᵐ[volume.restrict Ω]
      (fun x => A x * ⟪v x, w x⟫) := by
    filter_upwards [coefficientMap_ae hA v] with x hx
    rw [hx, real_inner_smul_left]
  exact ⟨(L2.integrable_inner _ _).congr e, integral_congr_ae e⟩

/-- The inhomogeneous exchange as a continuous bilinear form of two gradients. -/
def exchangeForm (hA : MemLp A ⊤ (volume.restrict Ω)) : ExchangeForm Ω :=
  ∑ i : Fin 3, (innerSL ℝ).bilinearComp
    ((coefficientMap hA).comp (ContinuousLinearMap.proj i)) (ContinuousLinearMap.proj i)

theorem exchangeForm_integral (hA : MemLp A ⊤ (volume.restrict Ω)) (g k : Grad Ω) :
    exchangeForm hA g k = ∫ x in Ω, A x * (∑ i, ⟪g i x, k i x⟫) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (coefficientMap_inner hA (g i) (k i)).1)]
  have h (i : Fin 3) := (coefficientMap_inner hA (g i) (k i)).2
  simp only [Fin.sum_univ_three, exchangeForm, ← h]
  rfl

theorem exchangeForm_comm (hA : MemLp A ⊤ (volume.restrict Ω)) (g k : Grad Ω) :
    exchangeForm hA g k = exchangeForm hA k g := by
  rw [exchangeForm_integral, exchangeForm_integral]
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (A x * ·) (Finset.sum_congr rfl fun _ _ => real_inner_comm _ _)

/-- Exchange part of the internal energy on the product space. -/
def exchangeEnergy (Ω : Set Vec) (A : Vec → ℝ) (q : GraphSpace Ω) : ℝ :=
  ∫ x in Ω, A x * (∑ i, ‖q.2 i x‖ ^ 2)

theorem exchangeEnergy_eq (hA : MemLp A ⊤ (volume.restrict Ω)) (q : GraphSpace Ω) :
    exchangeEnergy Ω A q = exchangeForm hA q.2 q.2 := by
  rw [exchangeForm_integral]
  simp only [exchangeEnergy, real_inner_self_eq_norm_sq]

/-- Bounded measurable exchange is C¹ in the product L² topology. -/
theorem exchangeEnergy_C1 (hA : MemLp A ⊤ (volume.restrict Ω)) :
    ContDiff ℝ 1 (exchangeEnergy Ω A) := by
  rw [show exchangeEnergy Ω A = (fun q : GraphSpace Ω => exchangeForm hA q.2 q.2) from
    funext (exchangeEnergy_eq hA)]
  exact ((exchangeForm hA).contDiff.comp contDiff_snd).clm_apply contDiff_snd

/-- The full exchange variation, with no derivative of the coefficient. -/
theorem exchangeEnergy_fderiv (hA : MemLp A ⊤ (volume.restrict Ω)) (q w : GraphSpace Ω) :
    fderiv ℝ (exchangeEnergy Ω A) q w =
      ∫ x in Ω, 2 * A x * (∑ i, ⟪q.2 i x, w.2 i x⟫) := by
  let L := ContinuousLinearMap.snd ℝ (Switching.Field (volume.restrict Ω)) (Grad Ω)
  have hd := ((exchangeForm hA).hasFDerivAt.comp q L.hasFDerivAt).clm_apply L.hasFDerivAt
  rw [show exchangeEnergy Ω A = (fun r : GraphSpace Ω => exchangeForm hA r.2 r.2) from
    funext (exchangeEnergy_eq hA)]
  rw [show fderiv ℝ (fun r : GraphSpace Ω => exchangeForm hA r.2 r.2) q = _ from hd.fderiv]
  change exchangeForm hA q.2 w.2 + exchangeForm hA w.2 q.2 = _
  rw [exchangeForm_comm hA w.2, ← two_mul, exchangeForm_integral, ← integral_const_mul]
  simp only [mul_assoc]

end Exchange

/-- Switching with measurable exchange and a C¹ remainder on the whole
gradient graph. The weak condition is expressed directly by the exchange
integral and the remainder derivative, allowing mixed field-gradient terms. -/
theorem GraphPath.strong_of_exchange {A : Vec → ℝ} (h : GraphPath u G Q T)
    (hv : 0 < V (volume.restrict Ω)) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂volume.restrict Ω,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (hA : MemLp A ⊤ (volume.restrict Ω)) (hF : ContDiff ℝ 1 F)
    (he : ∀ t ∈ Icc 0 T, u.E t = (∫ x in Ω, A x * (∑ i, ‖G t i x‖ ^ 2)) + F (u.m t, G t))
    (hr : ∀ᵐ t ∂window T, ∀ v H, WeakGradient v H → Tangent (u.m t) v →
      (∫ x in Ω, 2 * A x * (∑ i, ⟪G t i x, H i x⟫)) + fderiv ℝ F (u.m t, G t) (v,H) =
        s * (-⟪u.h t, v⟫)) :
    Strong u.projected T α γ s := by
  have hX := exchangeEnergy_C1 hA
  apply h.strong_of_C1 (F := fun q => exchangeEnergy Ω A q + F q)
    hv ha hg hs hb hf he (hX.add hF)
  filter_upwards [hr] with t ht
  intro v H hw hv'
  have hd := (hX.differentiable one_ne_zero (u.m t, G t)).hasFDerivAt.add
    (hF.differentiable one_ne_zero (u.m t, G t)).hasFDerivAt
  change fderiv ℝ (exchangeEnergy Ω A + F) (u.m t, G t) (v,H) = _
  rw [hd.fderiv]
  change fderiv ℝ (exchangeEnergy Ω A) (u.m t, G t) (v,H) + fderiv ℝ F (u.m t, G t) (v,H) = _
  rw [exchangeEnergy_fderiv hA]
  exact ht v H hw hv'

end MicromagneticDynamicsLaw.SwitchChain
