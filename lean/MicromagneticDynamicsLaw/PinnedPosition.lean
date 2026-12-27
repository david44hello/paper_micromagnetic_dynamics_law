-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedSlice
public import MicromagneticDynamicsLaw.FerriBridgeOperator

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! The trajectory consists only of the affine wall, its distributional
gradient and its time derivative. All three take values in spatial L².
The scalar integrals below use actual representatives of these fields. -/

abbrev Motion {S : Type*} [MeasurableSpace S] (ν : Measure S) := Ferri.Bridge.Path ν
abbrev times := Ferri.window
abbrev mean := Ferri.avg

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

def area (ν : Measure S) := ν.real univ

def position (m : Motion ν) (t : ℝ) :=
  (∫ y, ⟪Ferri.axis, m.u t y⟫ ∂Noether.cyl ν) / (2 * area ν)

def speed (m : Motion ν) (t : ℝ) :=
  (∫ y, ⟪Ferri.axis, m.p t y⟫ ∂Noether.cyl ν) / (2 * area ν)

def stiffness (m : Motion ν) (t : ℝ) := ‖m.g t 0‖^2
def dissipation (m : Motion ν) (t : ℝ) := ‖m.p t‖^2
def correlation (m : Motion ν) (t : ℝ) := -⟪m.g t 0, m.p t⟫

def phase (R : Noether.Reference ν) (m : Motion ν) (t : ℝ) :=
  ∫ y, ⟪R.wall (m.u t) y, J (m.g t 0 y) (m.p t y)⟫ ∂Noether.cyl ν

variable {R : Noether.Reference ν} {U : Noether.Tails R} {m : Motion ν} {t : ℝ}

theorem phase_eq (U : Noether.Tails R) (hs : Noether.OnSphere R (m.u t)) :
    phase R m t = ⟪(DMI.spin U hs).turn (m.g t 0), m.p t⟫ := by
  rw [Spin.turn_inner]
  exact integral_congr_ae (.of_forall fun _ => real_inner_comm _ _)

theorem phase_integrable (U : Noether.Tails R) (hs : Noether.OnSphere R (m.u t)) :
    Integrable (fun y => ⟪R.wall (m.u t) y, J (m.g t 0 y) (m.p t y)⟫)
      (Noether.cyl ν) := by
  let q := DMI.spin U hs
  apply (L2.integrable_inner (𝕜 := ℝ) (q.turn (m.g t 0)) (m.p t)).congr
  filter_upwards [q.turn_ae (m.g t 0)] with y h
  rw [h, J_cycle, real_inner_comm]
  rfl

theorem action_eq (U : Noether.Tails R) {u : Space ν} (hs : Noether.OnSphere R u)
    (w : Space ν) :
    Ferri.Bridge.act U u w = (DMI.spin U hs).turn w := by
  apply Lp.ext
  filter_upwards [Ferri.Bridge.act_unit U hs w, (DMI.spin U hs).turn_ae w] with y h k
  rw [h,k]
  rfl

theorem speed_eq (hA : 0 < area ν) (U : Noether.Tails R) (hs : Noether.OnSphere R (m.u t))
    (hp : Noether.Tangent R (m.u t) (m.p t)) :
    2 * area ν * speed m t = ⟪(DMI.axis U hs).axial,m.p t⟫ := by
  rw [(DMI.axis U hs).axial_pair (m.p t) hp]
  change 2 * area ν * speed m t = ∫ y, ⟪Ferri.axis,m.p t y⟫ ∂Noether.cyl ν
  unfold speed
  exact mul_div_cancel₀ _ (by positivity)

open Ferri.Bridge in
theorem excess_int (ho : Oriented U) {v : Space ν} (hs : Noether.OnSphere R v) :
    Integrable (fun y => ⟪Ferri.axis, v y⟫) (Noether.cyl ν) := by
  have h0 : Noether.OnSphere R 0 := by
    filter_upwards [U.unit, Lp.coeFn_zero (E := Vec) (p := 2)
      (μ := Noether.cyl ν)] with y hy hz
    simpa only [Noether.Reference.wall, hz, Pi.zero_apply, add_zero] using hy
  apply ((excessZ_int ho hs).sub (excessZ_int ho h0)).congr
  filter_upwards [Lp.coeFn_zero (E := Vec) (p := 2) (μ := Noether.cyl ν)] with y hz
  simp only [Pi.sub_apply, excessZ, Noether.Reference.wall, hz, Pi.zero_apply, add_zero,
    inner_sub_right, inner_add_right]
  ring

/-- The excess position can be differentiated in spatial L², even
though the constant axial vector is not a spatial L² test. -/
theorem position_derivative (ho : Ferri.Bridge.Oriented U)
    (hs : ∀ᶠ r in 𝓝 t, Noether.OnSphere R (m.u r)) (hd : HasDerivAt m.u (m.p t) t) :
    HasDerivAt (position m) (speed m t) t := by
  let a := DMI.axis U hs.self_of_nhds
  have he : HasDerivAt (fun r => ∫ y, ⟪Ferri.axis, m.u r y⟫ ∂Noether.cyl ν)
      ⟪a.axial, m.p t⟫ t := by
    apply Noether.deriv_of_remainder (C := (1/2 : ℝ)) hd
    filter_upwards [hs] with r hr
    apply Noether.integral_remainder (excess_int ho hr) (excess_int ho hs.self_of_nhds)
    filter_upwards [hr, hs.self_of_nhds, a.axial_ae] with y hy hy' hyz
    have eq : m.u r y - m.u t y = R.wall (m.u r) y - R.wall (m.u t) y := by
      unfold Noether.Reference.wall
      abel
    have hb := abs_real_inner_le_norm (R.wall (m.u t) y) Ferri.axis
    rw [hy', ← Ferri.Bridge.ez_axis, Noether.ez_norm, one_mul, Ferri.Bridge.ez_axis] at hb
    change a.axial y = tangent (R.wall (m.u t) y) Ferri.axis at hyz
    rw [← inner_sub_right, eq, hyz, tangent, inner_sub_left, real_inner_smul_left,
      Ferri.Bridge.chord hy' hy, sub_sub_cancel, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<1/2),
      abs_of_nonneg (sq_nonneg ‖R.wall (m.u r) y - R.wall (m.u t) y‖)]
    exact mul_le_of_le_one_left (by positivity) hb
  rw [a.axial_pair (m.p t) (Noether.tangent_of_deriv hd hs)] at he
  exact he.div_const _


end MicromagneticDynamicsLaw.Pinned
