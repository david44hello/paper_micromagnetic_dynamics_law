-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressShift

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-! ## Translation of the nonlocal energy -/

variable {F : Film}

/-- An energy on the L² deviation from the reference and its unprojected source.
Differentiability at the configuration of interest is stated separately. -/
structure Interaction (F : Film) where
  value : Field F.μ → ℝ
  source : Field F.μ → Field F.μ

namespace Interaction

def Regular (Q : Interaction F) (u : Field F.μ) : Prop :=
  HasFDerivAt Q.value (innerSL ℝ (Q.source u)) u

def Invariant (Q : Interaction F) (hS : F.S = slab F.h) : Prop :=
  ∀ a u, Q.value (pull hS a u) = Q.value u

/-- A bounded quadratic energy with its symmetric first variation. -/
def quadratic (A : Field F.μ →L[ℝ] Field F.μ) : Interaction F where
  value u := (2:ℝ)⁻¹ * ⟪A u,u⟫
  source u := (2:ℝ)⁻¹ • (A u + ContinuousLinearMap.adjoint A u)

theorem quadratic_regular (A : Field F.μ →L[ℝ] Field F.μ) (u : Field F.μ) :
    (quadratic (F := F) A).Regular u := by
  have hd := (A.hasFDerivAt (x := u)).inner ℝ (hasFDerivAt_id u)
  have he := hd.const_mul (2:ℝ)⁻¹
  apply he.congr_fderiv
  ext w
  change (2:ℝ)⁻¹ * (⟪A u,w⟫ + ⟪A w,u⟫) =
    ⟪(2:ℝ)⁻¹ • (A u + ContinuousLinearMap.adjoint A u), w⟫
  rw [real_inner_smul_left,inner_add_left,ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm (A w)]

theorem quadratic_invariant (hS : F.S = slab F.h) (A : Field F.μ →L[ℝ] Field F.μ)
    (hc : ∀ a u, A (pull hS a u) = pull hS a (A u)) :
    (quadratic (F := F) A).Invariant hS := by
  intro a u
  simp only [quadratic,hc,LinearIsometry.inner_map_map]

/-- Differentiation of the constant energy on the strong L² translation orbit.
The tested derivative of the spin is supplied by the film. -/
theorem cancel (Q : Interaction F) (hS : F.S = slab F.h) (hQ : Q.Invariant hS)
    {t : ℝ} (ht : 0 ≤ t) {ref : Vec} (hm : MemLp (deviation F t ref) 2 F.μ)
    (hreg : Q.Regular (hm.toLp _)) {v : Dynamics.Plane}
    (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    ⟪Q.source (hm.toLp _),F.field t (axis v) (axis_mem hv)⟫ = 0 := by
  let u := hm.toLp (deviation F t ref)
  have hd := deviation_derivative hS ht hm hv
  have hr : HasFDerivAt Q.value (innerSL ℝ (Q.source u)) (pull hS ((0:ℝ) • v) u) := by
    rw [zero_smul,pull_zero]
    exact hreg
  have he := hr.comp_hasDerivAt (0:ℝ) hd
  exact he.unique ((hasDerivAt_const (0:ℝ) (Q.value u)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => hQ (r • v) u))

end Interaction

/-- The decay assumption on the deviation already gives its L² class since
the spin is bounded. -/
theorem deviation_square {t : ℝ} (ht : 0 ≤ t) {ref : Vec}
    (hi : Integrable (deviation F t ref) F.μ) :
    MemLp (deviation F t ref) 2 F.μ := by
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (1+‖ref‖)).mono' (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  have le := norm_sub_le (F.m (t,p)) ref
  rw [F.unit ht (F.sub hp)] at le
  change ‖‖F.m (t,p) - ref‖ ^ 2‖ ≤ (1+‖ref‖) * ‖F.m (t,p) - ref‖
  rw [norm_pow,norm_norm,sq]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

/-- Raw nonlocal field plus a constant reference contribution, projected
only after the addition. -/
def projected (F : Film) (t : ℝ) (g : Field F.μ) (c : Vec) (p : Space) :=
  tangent (F.m (t,p)) (g p + c)

/-- The constant reference need not be in L². Its pairing is controlled
by the L¹ hypotheses of the spatial test. -/
theorem projected_pair {t : ℝ} (ht : 0 ≤ t) {v : Event} (hv : v ∈ ({X,Y,T} : Set Event))
    (g : Field F.μ) (c : Vec) (hc : Integrable (F.work c v t) F.μ) :
    Integrable (fun p => ⟪projected F t g c p, D v F.m (t,p)⟫) F.μ ∧
    (∫ p, ⟪projected F t g c p, D v F.m (t,p)⟫ ∂F.μ) =
      ⟪g,F.field t v hv⟫ + ∫ p, F.work c v t p ∂F.μ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) g (F.field t v hv)
  have he : (fun p => ⟪projected F t g c p,D v F.m (t,p)⟫) =ᵐ[F.μ]
      fun p => ⟪g p,F.field t v hv p⟫ + F.work c v t p := by
    filter_upwards [F.coe t v hv,ae_restrict_mem F.measurable] with p hd hp
    rw [hd,clock_eq ht,projected,tangent_pair _ _ _ (F.tangent ht (F.sub hp) v),inner_add_left]
    rfl
  refine ⟨(hi.add hc).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add hi hc,L2.inner_def]

theorem interaction_test (Q : Interaction F) (hS : F.S = slab F.h) (hQ : Q.Invariant hS)
    {t : ℝ} (ht : 0 ≤ t) {ref : Vec} (hm : MemLp (deviation F t ref) 2 F.μ)
    (hreg : Q.Regular (hm.toLp _)) {v : Dynamics.Plane}
    (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) (c : Vec)
    (hc : Integrable (F.projection c ref t) F.μ)
    (hw : Integrable (F.work c (axis v) t) F.μ) :
    (∫ p, ⟪projected F t (Q.source (hm.toLp _)) c p, D (axis v) F.m (t,p)⟫ ∂F.μ) = 0 := by
  rw [(projected_pair ht (axis_mem hv) _ _ hw).2, Q.cancel hS hQ ht hm hreg hv,
    F.spatial_slab ht c ref v hS hc hw,add_zero]

end MicromagneticDynamicsLaw.Stress
