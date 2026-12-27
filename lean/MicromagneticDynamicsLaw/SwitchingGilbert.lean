-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingKinematics

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {μ : Measure Vec} {u : Motion μ} {T α γ s : ℝ}

lemma double_cross {m : Vec} (hm : ‖m‖ = 1) (v : Vec) :
    cross m (cross m v) = -perp m v := by
  apply ext_inner_left ℝ
  intro z
  have h : ⟪z, cross m (cross m v)⟫ = ⟪cross m v, cross z m⟫ := by
    rw [inner_dot, inner_dot]
    exact (triple_product_permutation (WithLp.ofLp (cross m v)) z m).symm
  rw [h, cross_pair, real_inner_self_eq_norm_sq, hm, perp, inner_neg_right, inner_sub_right,
    real_inner_smul_right, real_inner_comm z v, real_inner_comm z m]
  ring

/-- Crossing the zero-current Gilbert equation with m gives the tangential
force equation. H is the internal field in frequency units and B is μ₀ Hₐ. -/
theorem force_of_gilbert {m p H B : Vec} (hm : ‖m‖ = 1) (hp : ⟪p, m⟫ = 0)
    (he : p = -cross m (H + γ • B) + α • cross m p) :
    γ • perp m B = cross m p - perp m H + α • p := by
  have e : cross m p = -cross m (cross m (H + γ • B)) + α • cross m (cross m p) := by
    have e' := congrArg (cross m) he
    refine e'.trans ?_
    simp only [cross, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul,
      map_add, map_neg, map_smul, WithLp.toLp_add, WithLp.toLp_neg, WithLp.toLp_smul]
  have proj : perp m (H + γ • B) = perp m H + γ • perp m B := by
    rw [perp, perp, perp, inner_add_left, real_inner_smul_left, add_smul, mul_smul, smul_sub]
    abel
  have pt : perp m p = p := by simp [perp, hp]
  rw [e, double_cross hm, double_cross hm, pt, proj, smul_neg]
  abel

open scoped Classical in
/-- Discard the normal part of a raw internal field. Values off the unit
constraint are irrelevant for a solution. -/
def Motion.projected (u : Motion μ) : Motion μ :=
  { u with h := fun t => if hm : UnitField (u.m t) then project hm (u.h t) else 0 }

lemma projected_eq {t : ℝ} (hm : UnitField (u.m t)) :
    u.projected.h t = project hm (u.h t) := by simp [Motion.projected, hm]

theorem SpherePath.projected (h : SpherePath u T) : SpherePath u.projected T :=
  ⟨h.time_pos, h.path, h.velocity, h.velocity_sq, h.unit⟩

variable [IsFiniteMeasure μ]

/-- The raw-field version of the Gilbert equation suffices. Spatial tangency,
projection of the force, and invariance of the velocity pairing under
projection are consequences of the path and the equation. -/
theorem SpherePath.strong_of_gilbert (h : SpherePath u T) (hv : 0 < V μ) (ha : 0 < α)
    (hg : 0 < γ) (hs : 0 < s) (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂μ,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : AbsolutelyContinuousOnInterval u.E 0 T)
    (hc : ∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t) :
    Strong u.projected T α γ s := by
  refine h.projected.strong_of_force hv ha hg hs hb ?_ he ?_
  · filter_upwards [hf, h.tangent, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hp hm
    have hu := h.unit t (Ioc_subset_Icc_self hm)
    rw [projected_eq hu]
    filter_upwards [ht, hp, hu, project_ae hu (u.h t)] with x hx hp' hu' hproj
    rw [hproj]
    exact force_of_gilbert hu' hp' hx
  · filter_upwards [hc, h.tangent, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hp hm
    have hu := h.unit t (Ioc_subset_Icc_self hm)
    change HasDerivAt u.E (s * (-⟪u.projected.h t, u.p t⟫)) t
    rw [projected_eq hu, project_inner hu _ hp]
    exact ht

/-- The rotation first variation is unchanged by the same orthogonal projection. -/
theorem RotationLaw.projected {F : Field μ → ℝ} {z : Vec} {hz : ‖z‖ = 1}
    (law : RotationLaw hz u F T s) (h : SpherePath u T) :
    RotationLaw hz u.projected F T s := by
  refine ⟨law.trace, ?_⟩
  filter_upwards [law.variation, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hm
  have hu := h.unit t (Ioc_subset_Icc_self hm)
  change HasDerivAt (fun φ => F (rotate hz (u.m t) φ))
    (-s * ⟪u.projected.h t, eta hz (u.m t)⟫) 0
  rw [projected_eq hu, project_inner hu _ (eta_tangent hz _)]
  exact ht

end MicromagneticDynamicsLaw.Switching
