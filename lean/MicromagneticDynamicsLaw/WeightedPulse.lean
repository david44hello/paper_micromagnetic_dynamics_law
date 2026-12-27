-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingGilbert

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.WeightedPulse

open MeasureTheory Set Switching
open scoped RealInnerProductSpace

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {u : Motion μ} {T α γ s : ℝ} {A : ℝ → ℝ} {z : Vec}

/-- The variational path and chain rule, with no time norm imposed on the drive. -/
structure Solution (u : Motion μ) (T α γ s : ℝ) : Prop where
  time_pos : 0 < T
  damping_pos : 0 < α
  gyro_pos : 0 < γ
  spin_pos : 0 < s
  volume_pos : 0 < V μ
  path : AbsolutelyContinuousOnInterval u.m 0 T
  velocity : ∀ᵐ t ∂window T, HasDerivAt u.m (u.p t) t
  velocity_sq : MemLp u.p 2 (window T)
  equation : ∀ᵐ t ∂window T, LLG α γ (u.m t) (u.p t) (u.h t) (u.B t)
  energy : AbsolutelyContinuousOnInterval u.E 0 T
  chain : ∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t

/-- The polar estimates depend only on the path and its velocity. To apply
the existing regularized arccos theorem, realize the same kinematics with
unit constants, applied field p, internal field Jp and constant energy.
This auxiliary equation makes no assertion about the physical field. -/
theorem Solution.kinematics (sol : Solution u T α γ s) (hz : ‖z‖ = 1) :
    u.Angular z T ∧ Integrable (fun t => rate z (u.m t) (u.p t)) (window T) := by
  classical
  let H := fun t => if hm : UnitField (u.m t) then J hm (u.p t) else 0
  let v : Motion μ := ⟨u.m, u.p, H, u.p, fun _ => 0⟩
  have aux : Strong v T 1 1 1 := by
    refine ⟨sol.time_pos, one_pos, one_pos, one_pos, sol.volume_pos, sol.path,
      sol.velocity, sol.velocity_sq, sol.velocity_sq, ?_, ?_, ?_⟩
    · filter_upwards [sol.equation] with t hf
      change LLG 1 1 (u.m t) (u.p t) (H t) (u.p t)
      refine ⟨hf.unit, hf.tangent, ?_⟩
      simp only [H, dite_eq_left hf.unit, sub_self, zero_add, one_smul]
      apply Lp.ext
      filter_upwards [project_ae hf.unit (u.p t), hf.tangent] with x hx ht
      simp [hx, perp, ht]
    · exact (LipschitzWith.const (0 : ℝ)).comp_absolutelyContinuousOnInterval sol.energy
    · filter_upwards [sol.equation] with t hf
      change HasDerivAt (fun _ : ℝ => (0 : ℝ)) (1 * (-⟪H t, u.p t⟫)) t
      simp only [H, dite_eq_left hf.unit, J_orthogonal, neg_zero, mul_zero]
      exact hasDerivAt_const _ _
  exact ⟨aux.angular hz, aux.rate_integrable hz⟩

/-- Young's inequality for signed axial work, including a zero weight. -/
private lemma work_square {w d : ℝ} (a k : ℝ) (hw : 0 ≤ w) (hd : w = 0 → d = 0) :
    2 * k * (a * d) ≤ a ^ 2 * w + k ^ 2 * (d ^ 2 / w) := by
  rcases hw.eq_or_lt with h | h
  · simp [hd h.symm, ← h]
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ h]
  linarith only [sq_nonneg (a * w - k * d)]

/-- The sharp instantaneous estimate retains the signed derivative of the
internal energy. The zero-weight case uses vanishing mean velocity at a pole. -/
theorem slice_bound {m p H B : Switching.Field μ} {a : ℝ}
    (hv : 0 < V μ) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (hz : ‖z‖ = 1)
    (hf : LLG α γ m p H B) (hi : SpinSymm hz m H) (hb : B = a • uniform μ z) :
    let k := (1 + α ^ 2) / (α * γ)
    k ^ 2 * rate z m p + (2 * k / (γ * V μ * s)) * (s * (-⟪H, p⟫)) ≤
      a ^ 2 * (1 - mean z m ^ 2) := by
  let k := (1 + α ^ 2) / (α * γ)
  have hk : 0 < k := by unfold k; positivity
  have hkg : γ * k = (1 + α ^ 2) / α := by unfold k; field_simp
  have hkin := hf.axial_rate hz hv ha hi hb
  rw [← hkg] at hkin
  have hpower := hf.power
  rw [hb, real_inner_smul_left, mean_mul hv] at hpower
  have hw : γ * V μ * k * rate z m p + (-⟪H, p⟫) ≤ γ * V μ * (a * mean z p) := by
    linarith only [hkin, hpower]
  have hy := work_square a k (weight_nonneg hv hf.unit hz)
    (velocity_at_pole hz hv hf.unit hf.tangent)
  change 2 * k * (a * mean z p) ≤ a ^ 2 * (1 - mean z m ^ 2) + k ^ 2 * rate z m p at hy
  change k ^ 2 * rate z m p + (2 * k / (γ * V μ * s)) * (s * (-⟪H, p⟫)) ≤ _
  rw [← mul_assoc (2 * k / _) s, ← div_div, div_mul_cancel₀ _ hs.ne']
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (mul_pos hg hv)]
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * k by positivity),
    mul_le_mul_of_nonneg_left hy (mul_pos hg hv).le]

/-- The weighted cost bounds the whole polar action plus the signed
energy increment. Only the weighted density is assumed integrable. -/
theorem axial_action (sol : Solution u T α γ s) (hz : ‖z‖ = 1)
    (hi : u.Symmetric hz T) (hb : u.Axial z A T)
    (hw : Integrable (fun t => A t ^ 2 * u.weight z t) (window T)) :
    let k := (1 + α ^ 2) / (α * γ)
    k ^ 2 * u.polarAction z T + (2 * k / (γ * V μ * s)) * (u.E T - u.E 0) ≤
      weighted u z A T := by
  let k := (1 + α ^ 2) / (α * γ)
  have hE : Integrable (deriv u.E) (window T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le sol.time_pos.le).mp
      sol.energy.intervalIntegrable_deriv
  have hE' : (∫ t in Ioc 0 T, deriv u.E t) = u.E T - u.E 0 := by
    rw [← intervalIntegral.integral_of_le sol.time_pos.le, sol.energy.integral_deriv_eq_sub]
  have h := integral_mono_ae
    ((((sol.kinematics hz).2).const_mul (k ^ 2)).add
      (hE.const_mul (2 * k / (γ * V μ * s)))) hw (by
    filter_upwards [sol.equation, sol.chain, hi, hb] with t hf hd hsym hax
    simp only [Pi.add_apply, hd.deriv]
    exact slice_bound sol.volume_pos sol.damping_pos sol.gyro_pos sol.spin_pos hz hf hsym hax)
  simp only [Pi.add_apply] at h
  rw [integral_add (((sol.kinematics hz).2).const_mul (k ^ 2))
        (hE.const_mul (2 * k / (γ * V μ * s))),
      integral_const_mul, integral_const_mul, hE'] at h
  exact h

/-- Theorem 1.4(b), weighted pulse-energy floor for either sign of the
axial amplitude, allowing polar endpoints and infinite unweighted cost. -/
theorem axial_energy (sol : Solution u T α γ s) (hz : ‖z‖ = 1)
    (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T) (hb : u.Axial z A T)
    (hw : Integrable (fun t => A t ^ 2 * u.weight z t) (window T)) :
    ((1 + α ^ 2) / (α * γ)) ^ 2 * (u.delta z T ^ 2 / T) ≤ weighted u z A T := by
  have ha := sol.damping_pos
  have hg := sol.gyro_pos
  have hv := sol.volume_pos
  have hs := sol.spin_pos
  refine le_trans ?_ (axial_action sol hz hi hb hw)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (sub_nonneg.mpr he))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀' sol.time_pos, Motion.delta, sq_abs]
  exact (sol.kinematics hz).1

/-- The pointwise Gilbert equation supplies the variational equation after
projecting the internal field. Tangency follows from the sphere path. -/
theorem Solution.of_gilbert (h : SpherePath u T) (hv : 0 < V μ) (ha : 0 < α)
    (hg : 0 < γ) (hs : 0 < s)
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂μ,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : AbsolutelyContinuousOnInterval u.E 0 T)
    (hc : ∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t) :
    Solution u.projected T α γ s := by
  refine ⟨h.time_pos, ha, hg, hs, hv, h.path, h.velocity, h.velocity_sq, ?_, he, ?_⟩
  · filter_upwards [hf, h.tangent, ae_restrict_mem (μ := volume) measurableSet_Ioc]
      with t ht hp hm
    have hu := h.unit t (Ioc_subset_Icc_self hm)
    change LLG α γ (u.m t) (u.p t) (u.projected.h t) (u.B t)
    rw [projected_eq hu]
    apply LLG.of_ae hu hp
    filter_upwards [ht, hp, hu, project_ae hu (u.h t)] with x hx hp' hu' hproj
    rw [hproj]
    exact force_of_gilbert hu' hp' hx
  · filter_upwards [hc, h.tangent, ae_restrict_mem (μ := volume) measurableSet_Ioc]
      with t ht hp hm
    have hu := h.unit t (Ioc_subset_Icc_self hm)
    change HasDerivAt u.E (s * (-⟪u.projected.h t, u.p t⟫)) t
    rw [projected_eq hu, project_inner hu _ hp]
    exact ht

/-- Theorem 1.4(b) from the Gilbert equation and an invariant internal
energy with its velocity and rotation first variations. The pulse integral
assumption concerns only A² times the polar weight, with A = μ₀ H_z. -/
theorem gilbert_axial_energy {F : Switching.Field μ → ℝ} (h : SpherePath u T)
    (hv : 0 < V μ) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (hz : ‖z‖ = 1)
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂μ,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : AbsolutelyContinuousOnInterval u.E 0 T)
    (hc : ∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t)
    (law : RotationLaw hz u F T s) (hi : Invariant hz F)
    (hd : F (u.m 0) ≤ F (u.m T)) (hb : u.Axial z A T)
    (hw : Integrable (fun t => A t ^ 2 * u.weight z t) (window T)) :
    ((1 + α ^ 2) / (α * γ)) ^ 2 * (u.delta z T ^ 2 / T) ≤ weighted u z A T := by
  have sol := Solution.of_gilbert h hv ha hg hs hf he hc
  have hsym : u.projected.Symmetric hz T := by
    filter_upwards [sol.equation, (law.projected h).variation] with t ht hd'
    have hconst : (fun φ => F (rotate hz (u.projected.m t) φ)) = fun _ => F (u.projected.m t) :=
      funext (hi _ ht.unit)
    rw [hconst] at hd'
    exact (mul_eq_zero.mp (hd'.unique (hasDerivAt_const _ _))).resolve_left
      (neg_ne_zero.mpr hs.ne')
  rw [← law.trace 0 (left_mem_Icc.mpr h.time_pos.le),
    ← law.trace T (right_mem_Icc.mpr h.time_pos.le)] at hd
  exact axial_energy (u := u.projected) (A := A) sol hz hsym hd hb hw

end MicromagneticDynamicsLaw.WeightedPulse
