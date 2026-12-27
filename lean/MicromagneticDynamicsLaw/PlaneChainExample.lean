-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainCell

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Dynamics.Bridge.Traveling

/-! # A charged traveling solution with a quadratic energy -/

namespace Example

/-- On the ambient L² space this is a nonconstant quadratic functional.
Its restriction to spin fields on a cell is constant by saturation. -/
def mass (u : Field film.μ) := ⟪u,u⟫

theorem regular : ContDiff ℝ 1 mass :=
  contDiff_id.inner ℝ contDiff_id

theorem localizes : Localization film 0 0 :=
  Localization.periodic (C := Wave.cell) rfl _ _

theorem invariant : (values film 0).Invariant mass := by
  intro t ht v r
  unfold mass
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [values_represents localizes t ht v r,values_ae localizes ht.le,
    ae_restrict_mem film.measurable] with p h₁ h₂ hp
  change (values film 0).orbit t v r p = _ at h₁
  rw [h₁,h₂,sub_zero,sub_zero,Stress.move_shift,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, film.unit ht.le (Stress.move_mem (film.sub hp) _),
    film.unit ht.le (film.sub hp)]

theorem robin (a : ℝ) {t : ℝ} (ht : 0 < t) : (values film 0).Robin mass (flow a) 0 0 t := by
  intro w hw _
  let u := (values film 0).path t
  have h : ⟪u,w⟫ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [values_ae localizes ht.le,hw] with p hu hp
    change ⟪film.m (clock t,p),w p⟫ = 0 at hp
    rw [clock_eq ht.le] at hp
    change u p = _ at hu
    rw [hu,sub_zero,hp]
    rfl
  have hd := (hasFDerivAt_id (𝕜 := ℝ) u).inner ℝ (hasFDerivAt_id u)
  change fderiv ℝ (fun x : Field film.μ => ⟪id x,id x⟫) u w = _
  rw [hd.fderiv]
  change ⟪u,w⟫ + ⟪w,u⟫ = _
  rw [real_inner_comm u,h,add_zero]
  symm
  apply integral_eq_zero_of_ae
  have hz : ∀ᵐ p ∂film.μ, (0 : Field film.μ) p = 0 := Lp.coeFn_zero _ _ _
  filter_upwards [hz] with p hp
  rw [Flow.internalGradient,hp]
  simp [Flow.effectiveVariation,flow,MicromagneticDynamicsLaw.tangent]

/-- The advected solution has unit guiding velocity and charge minus one.
At zero damping it realizes the pure drive hypotheses. -/
theorem charged {t : ℝ} (ht : 0 < t) :
    film.Q = -1 ∧ (film.gram t).velocity = (1,0) ∧
    Unpinned (flow 0) ((values film 0).energy mass) 0 0 :=
  ⟨Traveling.charge,(check_motion 0 ht).2.1,
    (values_motion localizes).unpinned regular (values_represents localizes)
      invariant (fun _ h => robin 0 h) localizes one_pos rfl rfl⟩

end Example

end MicromagneticDynamicsLaw.PlaneChain
