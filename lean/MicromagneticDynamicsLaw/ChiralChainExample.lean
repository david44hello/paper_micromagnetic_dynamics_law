-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ChiralChain

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ChiralChain

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace

/-- Continuous fields have the required mean deviation at every point. -/
theorem precise_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Vec → E}
    (Ω : Set Vec) (hf : Continuous f) : Precise Ω f := by
  refine Eventually.of_forall (fun x => Metric.tendsto_nhds.mpr (fun ε hε => ?_))
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  have hfin : (volume.restrict Ω) (Metric.ball x r) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall x r).measure_lt_top).ne
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (average_nonneg (fun _ => norm_nonneg _)),
    setAverage_eq, smul_eq_mul]
  have hi : (∫ y in Metric.ball x r, ‖f y - f x‖ ∂volume.restrict Ω) ≤
      ∫ _ in Metric.ball x r, ε/2 ∂volume.restrict Ω := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
      (integrableOn_const (C := ε/2) hfin (by finiteness))
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [← dist_eq_norm]
    exact (hd ((Metric.mem_ball.mp hy).trans hr)).le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi (by positivity)) ?_
  rw [setIntegral_const, smul_eq_mul]
  by_cases hz : (volume.restrict Ω).real (Metric.ball x r) = 0
  · simp [hz, hε]
  rw [inv_mul_cancel_left₀ hz]
  exact half_lt_self hε

namespace Bloch

/-- A compact transition joining the two poles, constant in y and z.
The angle is measured from the equator. -/
def angle (s : ℝ) := max (min s (π/2)) (-(π/2))

theorem angle_lipschitz : LipschitzWith 1 angle :=
  (LipschitzWith.id.min_const _).max_const _

theorem angle_left {s : ℝ} (h : s ≤ -(π/2)) : angle s = -(π/2) :=
  max_eq_right ((min_le_left _ _).trans h)

theorem angle_right {s : ℝ} (h : π/2 ≤ s) : angle s = π/2 := by
  rw [angle, min_eq_right h, max_eq_left (by linarith [pi_pos])]

theorem angle_mid {s : ℝ} (h : s ∈ Icc (-(π/2)) (π/2)) : angle s = s := by
  rw [angle, min_eq_left h.2, max_eq_left h.1]

def m (x : Vec) : Vec := !₂[0, cos (angle (x 0)), -sin (angle (x 0))]

def g (x : Vec) : Vec := !₂[-cos (angle (x 0)), 0, 0]

theorem m_unit (x : Vec) : ‖m x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, DMI.dot]
  simp [m]
  nlinarith [sin_sq_add_cos_sq (angle (x 0))]

theorem g_eq (x : Vec) : g x = J DMI.z (m x) := by
  rw [DMI.spinJ]
  simp [m, g]

theorem m_continuous : Continuous m := by
  have hc := angle_lipschitz.continuous
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem g_continuous : Continuous g := by
  rw [show g = (J DMI.z).toContinuousLinearMap ∘ m from funext g_eq]
  exact (J DMI.z).toContinuousLinearMap.continuous.comp m_continuous

theorem g_memLp : MemLp g 2 (volume.restrict (cell 1 2)) := by
  let ref (t : ℝ) : Vec := !₂[0, cos (angle t), -sin (angle t)]
  have hc : Continuous ref := by
    have ha := angle_lipschitz.continuous
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hl (s : ℝ) (h : s ≤ -(π/2)) : ref s = DMI.z := by
    simp [ref, angle_left h, DMI.z]
  have hr (s : ℝ) (h : π/2 ≤ s) : ref s = -DMI.z := by
    ext i
    fin_cases i <;> simp [ref, angle_right h, DMI.z]
  rw [show g = (fun x : Vec => J DMI.z (ref (x 0))) from funext g_eq]
  exact reference_rotation hc hl hr

def spin : Spin (volume.restrict (cell 1 2)) :=
  ⟨m, m_continuous.aestronglyMeasurable, Eventually.of_forall m_unit⟩

def axis : Axis spin where
  z := DMI.z
  unit := DMI.z_unit
  rot := g_memLp.toLp g
  generator := by
    filter_upwards [g_memLp.coeFn_toLp] with x hx
    exact hx.trans (g_eq x)

/-- The only potential corners of the clipped angle are the two poles. -/
theorem profile_derivative {s : ℝ} (hl : s ≠ -(π/2)) (hr : s ≠ π/2) :
    HasDerivAt (fun y => -sin (angle y)) (-cos (angle s)) s := by
  rcases lt_or_gt_of_ne hl with hs | hs
  · rw [angle_left hs.le, cos_neg, cos_pi_div_two, neg_zero]
    apply (hasDerivAt_const s (-sin (-(π/2)))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs] with t ht
    rw [angle_left ht.le]
  rcases lt_or_gt_of_ne hr with hs' | hs'
  · rw [angle_mid ⟨hs.le, hs'.le⟩]
    apply (Real.hasDerivAt_sin s).neg.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs hs'] with t ht
    rw [angle_mid (Ioo_subset_Icc_self ht)]
    rfl
  rw [angle_right hs'.le, cos_pi_div_two, neg_zero]
  apply (hasDerivAt_const s (-sin (π/2))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs'] with t ht
  rw [angle_right ht.le]

theorem axial_eq (x : Vec) : axial axis x = -sin (angle (x 0)) := by
  change ⟪DMI.z, m x⟫ = _
  simp [DMI.dot, DMI.z, m]

theorem wall_acl : ACL (cell 1 2) (axial axis) g := by
  intro i
  filter_upwards with x
  intro a b _ _
  by_cases hi : i = 0
  · subst i
    have he : axial axis ∘ line 0 x = fun t => -sin (angle (x 0 + t)) := by
      ext t
      simp [axial_eq, line]
    rw [he]
    constructor
    · have hc : AbsolutelyContinuousOnInterval (fun t => x 0 + t) a b :=
        ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
      exact ((Real.lipschitzWith_sin.comp angle_lipschitz).comp_absolutelyContinuousOnInterval hc).neg
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (-(π/2) - x 0)),
        ae_restrict_of_ae (volume.ae_ne (π/2 - x 0))] with t hl hr
      have hd := (profile_derivative (s := x 0 + t) (by intro h; apply hl; linarith)
        (by intro h; apply hr; linarith)).comp t ((hasDerivAt_id' t).const_add (x 0))
      simp only [mul_one, Function.comp_def] at hd
      simpa [line, g] using hd
  · have he : axial axis ∘ line i x = fun _ => axial axis x := by
      ext t
      simp [axial_eq, line, Ne.symm hi]
    rw [he]
    constructor
    · exact ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    · filter_upwards with t
      have hz : g (line i x t) i = 0 := by
        fin_cases i <;> simp_all [g]
      rw [hz]
      exact hasDerivAt_const _ _

theorem wall_hasACL : HasACL (cell 1 2) (axial axis) axis.rot :=
  ⟨_, g, EventuallyEq.rfl, g_memLp.coeFn_toLp.symm, wall_acl⟩

theorem wall_weak : WeakGradient (cell 1 2) (axial axis) axis.rot :=
  wall_hasACL.weak (cell_open _ _) (axial_bounded axis) (Lp.memLp _)

theorem rot_ae : axis.rot =ᵐ[volume.restrict (cell 1 2)] g :=
  g_memLp.coeFn_toLp

theorem planar_rot : planarField axis.rot = axis.rot := by
  apply Lp.ext
  filter_upwards [planarField_ae axis.rot, rot_ae] with x hx hx'
  rw [hx, hx', planar_apply]
  simp [g]

theorem rot_ne_zero : axis.rot ≠ 0 := by
  intro hz
  have he : g =ᵐ[volume.restrict (cell 1 2)] fun _ => (0 : Vec) := by
    have h := rot_ae
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero Vec 2 _)
  have hx : (!₂[0, 1/2, 0] : Vec) ∈ cell 1 2 := by norm_num [cell]
  have hh := Measure.eqOn_open_of_ae_eq he (cell_open 1 2) g_continuous.continuousOn
    continuousOn_const hx
  have h0 : angle 0 = 0 := angle_mid ⟨by linarith [pi_pos], by positivity⟩
  have h1 := congrArg (fun v : Vec => v 0) hh
  simp [g, h0] at h1

/-- A vanishing substitute for the gradient fails the weak derivative test. -/
theorem zero_rejected :
    ¬WeakGradient (cell 1 2) (axial axis) (0 : Field (volume.restrict (cell 1 2))) := by
  intro h
  exact rot_ne_zero (weak_unique (cell_open _ _) (localL2_of_bounded (axial_bounded axis))
    wall_weak h)

/-- The wall has strictly negative pure interfacial torque, independently
of the analytic coarea input. -/
theorem torque_neg : axis.torque 1 0 (planarField axis.rot) < 0 := by
  have hp := norm_pos_iff.mpr rot_ne_zero
  rw [planar_rot, Axis.torque, Axis.chiralField, one_smul, zero_smul, add_zero,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_pos_of_pos hp]

def areaProfile : ℝ → ℝ :=
  Chiral.levels (cell 1 2) (polar ∘ axial axis) (planarField axis.rot) axis.rot

/-- The wall attains the nonzero directional bound, with the planar field
and the area weight chosen by the general construction. -/
theorem saturation (coarea : SobolevCoarea) :
    IntegrableOn areaProfile (Ioc 0 (π/2)) ∧
    0 < |axis.torque 1 0 (planarField axis.rot)| ∧
    |axis.torque 1 0 (planarField axis.rot)| = 2 * ∫ t in Ioc 0 (π/2), areaProfile t := by
  have hp : Precise (cell 1 2) spin.m := precise_of_continuous _ m_continuous
  refine ⟨(cell_bound coarea axis axis.rot 1 0 wall_weak hp).1,
    abs_pos.mpr torque_neg.ne, ?_⟩
  have he := directional_identity coarea (cell_open 1 2) axis axis.rot wall_weak
    (axial_precise axis hp)
  have he' : (fun x => ‖planar (transformedGrad (axial axis) axis.rot x)‖)
      =ᵐ[volume.restrict (cell 1 2)] (fun x => ‖axis.rot x‖ ^ 2) := by
    filter_upwards [axis.rot_sq_ae, planarField_ae axis.rot] with x hx hpl
    rw [planar_rot] at hpl
    rw [norm_planar_transformedGrad, axial, ← hx, Real.sqrt_sq (norm_nonneg _), ← hpl, sq]
  rw [areaProfile, he, integral_congr_ae he', ← norm_formula, abs_of_neg torque_neg, planar_rot,
    Axis.torque, Axis.chiralField, one_smul, zero_smul, add_zero, real_inner_self_eq_norm_sq]
  ring

end Bloch

end MicromagneticDynamicsLaw.ChiralChain
