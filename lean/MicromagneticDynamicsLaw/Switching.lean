-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingExchange
public import MicromagneticDynamicsLaw.SwitchingMeridian
public import MicromagneticDynamicsLaw.SwitchingMinimum

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

/-!
Theorem 1.4(a), (b) and (c)(i)–(iii). Use μ = volume.restrict Ω and B = μ₀ Hₐ,
with γ = γₑ and s = Mₛ/γₑ. The hypotheses on a strong solution are specified
in `Strong`, `LLG`, and `RotationLaw`. Spin symmetry may also be supplied
in the infinitesimal form `Motion.Symmetric`. The angular inequality follows
from the evolution in L². Part (a) follows by Fubini and time slicing in
`dissipation_on_magnet` and supplies the geodesic input to part (c)(ii).
`SpherePath.strong_of_gilbert` starts directly from the current-free Gilbert
equation. `Local.invariant` proves spin symmetry for the weak-gradient model.
The sharp paths are `Meridian.attainment` and `Spiral.attainment`.
`ConstantPulse.minimum` treats the separate unweighted minimum.
-/

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {u : Motion μ} {F : Field μ → ℝ} {T α γ s : ℝ} {A : ℝ → ℝ} {z : Vec}

lemma mean_axis (m : Field μ) : mean axis m = (∫ x, m x 2 ∂μ) / V μ := by
  rw [mean_integral]
  simp [axis, inner_dot]
  rfl

omit [IsFiniteMeasure μ] in
lemma action_integral (u : Motion μ) (T : ℝ) :
    u.action T = ∫ t in Ioc 0 T, ∫ x, ‖u.p t x‖ ^ 2 ∂μ := by
  simp only [Motion.action, norm_sq_integral]

/-- Theorem 1.4(b), axial energy and RMS bounds. A is μ₀ H_z. -/
theorem axial_switching (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
    (symm : u.Symmetric hz T) (he : u.E 0 ≤ u.E T) (hb : u.Axial z A T) :
    ((1 + α ^ 2) / (α * γ)) ^ 2 * (u.delta z T ^ 2 / T) ≤ weighted u z A T ∧
    weighted u z A T ≤ pulse A T ∧
    (1 + α ^ 2) / (α * γ) * u.delta z T ≤ axialRms A T * T ∧
    (0 < u.delta z T → (1 + α ^ 2) / (α * γ) * u.delta z T < axialRms A T * T) := by
  have h := sol.angular hz
  have hw := sol.axial_energy hz symm he hb h
  exact ⟨hw.1, hw.2, sol.axial hz symm he hb h, sol.axial_strict hz symm he hb h⟩

/-- Theorem 1.4(c)(ii), with no spin-symmetry assumption. -/
theorem dissipative_switching (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
    (he : u.E 0 ≤ u.E T) :
    α / γ * u.delta z T ≤ u.rms T * T ∧
    α / γ * meanDistance u T ≤ u.rms T * T :=
  ⟨sol.dissipative hz he (sol.angular hz), sol.distance_floor he⟩

/-- Theorem 1.4(c)(iii), space-time spin-U(1) vector bound. -/
theorem vector_switching (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
    (symm : u.Symmetric hz T) (he : u.E 0 ≤ u.E T) :
    Real.sqrt (1 + α ^ 2) / γ * u.delta z T ≤ u.rms T * T :=
  sol.vector hz symm he (sol.angular hz)

/-- A spin-rotation invariant functional yields both vector and axial conclusions. -/
theorem invariant_switching (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
    (law : RotationLaw hz u F T s) (hi : Invariant hz F)
    (he : F (u.m 0) ≤ F (u.m T)) :
    Real.sqrt (1 + α ^ 2) / γ * u.delta z T ≤ u.rms T * T ∧
    ∀ A, u.Axial z A T →
      ((1 + α ^ 2) / (α * γ)) ^ 2 * (u.delta z T ^ 2 / T) ≤ weighted u z A T ∧
      weighted u z A T ≤ pulse A T ∧
      (1 + α ^ 2) / (α * γ) * u.delta z T ≤ axialRms A T * T ∧
      (0 < u.delta z T → (1 + α ^ 2) / (α * γ) * u.delta z T < axialRms A T * T) := by
  have hi' := symmetry hz sol law hi
  rw [← law.trace 0 (left_mem_Icc.mpr sol.time_pos.le),
    ← law.trace T (right_mem_Icc.mpr sol.time_pos.le)] at he
  exact ⟨vector_switching sol hz hi' he, fun _ => axial_switching sol hz hi' he⟩

/-- A drive below the vector threshold requires nonzero internal torque
on a set of times of positive measure. -/
theorem symmetry_breaking (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
    (he : u.E 0 ≤ u.E T)
    (hcost : u.rms T * T < Real.sqrt (1 + α ^ 2) / γ * u.delta z T) :
    0 < window T {t | ⟪u.h t, eta hz (u.m t)⟫ ≠ 0} := by
  by_contra! h
  have hi : u.Symmetric hz T := ae_iff.mpr (nonpos_iff_eq_zero.mp h)
  exact (not_lt_of_ge (vector_switching sol hz hi he)) hcost

omit [IsFiniteMeasure μ] in
/-- The internal force in the Hilbert-space equation is automatically tangent. -/
theorem LLG.internal_tangent {m p h B : Field μ} (f : LLG α γ m p h B) :
    Tangent m h := by
  have he := f.force
  have he' : h = J f.unit p + α • p - γ • project f.unit B := by
    rw [he]
    abel
  rw [he']
  filter_upwards [f.unit, f.tangent, J_ae f.unit p, project_ae f.unit B,
    Lp.coeFn_sub (J f.unit p + α • p) (γ • project f.unit B),
    Lp.coeFn_add (J f.unit p) (α • p), Lp.coeFn_smul α p,
    Lp.coeFn_smul γ (project f.unit B)] with x hm hp hj hb hu hv hw hy
  simp only [hu, Pi.sub_apply, hv, Pi.add_apply, hw, hy, Pi.smul_apply, hj, hb, perp,
    inner_sub_left, inner_add_left, real_inner_smul_left, hp, real_inner_self_eq_norm_sq,
    hm, real_inner_comm (m x) (cross (m x) (p x)), cross_left]
  ring

/-- The spatially uniform zero internal energy examples have vanishing
rotation first variation, for every spin axis. -/
theorem coherent_variation (m p B : ℝ → Vec) (hz : ‖z‖ = 1) (T s : ℝ) :
    RotationLaw hz (coherent μ m p B) (fun _ => 0) T s := by
  refine ⟨fun _ _ => rfl, ?_⟩
  filter_upwards with t
  simp only [coherent, inner_zero_left, mul_zero]
  exact hasDerivAt_const _ _

/-- Zero-field stationary equality, including a spin initially aligned with a pole. -/
theorem stationary (hv : 0 < V μ) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    (hs : 0 < s) {m : Vec} (hm : ‖m‖ = 1) :
    let v := coherent μ (fun _ => m) (fun _ => 0) (fun _ => 0)
    Strong v T α γ s ∧ v.Axial axis (fun _ => 0) T ∧ v.Symmetric axis_unit T ∧
      v.delta axis T = 0 ∧ axialRms (fun _ => 0) T * T = 0 := by
  refine ⟨coherent_strong hv ht ha hg hs (fun t _ => hasDerivAt_const t m)
    continuousOn_const continuousOn_const (fun _ _ => hm) (fun _ _ => inner_zero_left _) ?_,
    ?_, coherent_symmetric _ _ _ axis_unit T, ?_, ?_⟩
  · intro t _
    simp [perp, cross]
  · filter_upwards with t
    simp [coherent, uniform]
  · simp [Motion.delta, Motion.M, coherent]
  · simp [axialRms, pulse]

section Magnet

variable {Ω : Set Vec} [IsFiniteMeasure (volume.restrict Ω)]
variable {v : Motion (volume.restrict Ω)}

/-- Specialization to three-dimensional Lebesgue volume. Every norm and
average in the pulse bounds is written as an integral on the magnet. -/
theorem switching_on_magnet (sol : Strong v T α γ s) (he : v.E 0 ≤ v.E T) :
    let M := fun t => (∫ x in Ω, v.m t x 2) / volume.real Ω
    let Δ := |Real.arccos (M T) - Real.arccos (M 0)|
    let R := Real.sqrt ((∫ t in Ioc 0 T, ∫ x in Ω, ‖v.B t x‖ ^ 2) / (volume.real Ω * T))
    α / γ * Δ ≤ R * T ∧
    α / γ * ((∫ x in Ω, Real.arccos ⟪v.m 0 x, v.m T x⟫) / volume.real Ω) ≤ R * T ∧
    (v.Symmetric axis_unit T →
      Real.sqrt (1 + α ^ 2) / γ * Δ ≤ R * T ∧
      ∀ A, v.Axial axis A T →
        ((1 + α ^ 2) / (α * γ)) ^ 2 * (Δ ^ 2 / T) ≤
          (∫ t in Ioc 0 T, A t ^ 2 * (1 - M t ^ 2)) ∧
        (∫ t in Ioc 0 T, A t ^ 2 * (1 - M t ^ 2)) ≤ (∫ t in Ioc 0 T, A t ^ 2) ∧
        (1 + α ^ 2) / (α * γ) * Δ ≤ Real.sqrt ((∫ t in Ioc 0 T, A t ^ 2) / T) * T ∧
        (0 < Δ → (1 + α ^ 2) / (α * γ) * Δ < Real.sqrt ((∫ t in Ioc 0 T, A t ^ 2) / T) * T)) := by
  have hd := dissipative_switching sol axis_unit he
  simp only [Motion.delta, Motion.M, mean_axis, Motion.rms_integral, meanDistance, distance,
    V_restrict] at hd
  refine ⟨hd.1, hd.2, fun hi => ⟨?_, fun A hA => ?_⟩⟩
  · simpa only [Motion.delta, Motion.M, mean_axis, Motion.rms_integral, V_restrict] using!
      vector_switching sol axis_unit hi he
  · simpa only [weighted, Motion.weight, Motion.delta, Motion.M, mean_axis, axialRms, pulse,
      V_restrict] using! axial_switching sol axis_unit hi he hA

end Magnet

namespace Meridian

open Real

/-- Constant-speed meridional reversals also attain both inequalities in
Theorem 1.4(a). The mean geodesic distance and every pointwise distance
are π up to the spatial null sets of the endpoint representatives. -/
theorem dissipation_attainment (hv : 0 < V μ) (ht : 0 < T)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (α γ s : ℝ) :
    let v := path μ σ T α γ
    meanDistance v T = π ∧
    (∫ x, distance v T x ^ 2 ∂μ) = V μ * π ^ 2 ∧
    v.dissipation T α s * T = α * s * V μ * π ^ 2 := by
  let v := path μ σ T α γ
  have hd : distance v T =ᵐ[μ] fun _ => π := by
    filter_upwards [uniform_ae (μ := μ) (spin σ (π/T) 0),
      uniform_ae (μ := μ) (spin σ (π/T) T)] with x h0 hT
    change arccos ⟪uniform μ (spin σ (π/T) 0) x, uniform μ (spin σ (π/T) T) x⟫ = π
    rw [h0, hT, spin, spin, vec_inner, div_mul_cancel₀ _ ht.ne']
    rcases sq_eq_one_iff.mp hσ with h | h <;> simp [h]
  have hp (t : ℝ) : ‖speed σ (π/T) t‖ ^ 2 = (π/T) ^ 2 := by
    rw [speed, vec_sq]
    simp only [mul_pow, hσ, one_mul, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    linear_combination (π/T)^2 * sin_sq_add_cos_sq (π/T*t)
  change meanDistance v T = π ∧ (∫ x, distance v T x ^ 2 ∂μ) = _ ∧ v.dissipation T α s * T = _
  refine ⟨?_, ?_, ?_⟩
  · rw [meanDistance, integral_congr_ae hd, integral_const, smul_eq_mul]
    exact mul_div_cancel_left₀ _ hv.ne'
  · have hd2 : (fun x => distance v T x ^ 2) =ᵐ[μ] fun _ => π ^ 2 :=
      hd.fun_comp (fun a => a ^ 2)
    rw [integral_congr_ae hd2, integral_const, smul_eq_mul]
    rfl
  · simp only [Motion.dissipation, Motion.action, v, path, coherent, uniform_sq, hp, integral_constant ht]
    field_simp

end Meridian

end MicromagneticDynamicsLaw.Switching
