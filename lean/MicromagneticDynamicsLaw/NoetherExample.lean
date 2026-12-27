-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherProfile
public import MicromagneticDynamicsLaw.NoetherLocal

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! A nontrivial reference-work cancellation in a local perpendicular
projection model. This example checks the excess construction for a
pointwise orthogonal projection. -/

namespace Example

open Set
open scoped Real

def ey : Spin := EuclideanSpace.single 1 1

def angle (x : ℝ) := max (-1) (min 1 (-x)) * (π / 2)

def wall (x : ℝ) : Spin := Real.cos (angle x) • ey + Real.sin (angle x) • ez

theorem left (x : ℝ) (h : x ≤ -1) : wall x = ez := by
  have e : angle x = π / 2 := by
    rw [angle, min_eq_left (by linarith), max_eq_right (by norm_num), one_mul]
  simp [wall, e]

theorem right (x : ℝ) (h : 1 ≤ x) : wall x = -ez := by
  have e : angle x = -(π / 2) := by
    rw [angle, min_eq_right (by linarith), max_eq_left (by linarith), neg_one_mul]
  simp [wall, e]

theorem wall_z (x : ℝ) : wall x 2 = Real.sin (angle x) := by
  simp [wall, ey, ez, EuclideanSpace.single]

theorem odd_z (x : ℝ) : wall (-x) 2 = -wall x 2 := by
  have h : angle (-x) = -angle x := by
    unfold angle
    rw [neg_neg]
    rcases le_total x (-1) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h,
        min_eq_left (by linarith), max_eq_right (by norm_num)]
      ring
    rcases le_total x 1 with k | k
    · rw [min_eq_right k, max_eq_right h, min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [min_eq_left k, max_eq_right (by norm_num), min_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring
  rw [wall_z, wall_z, h, Real.sin_neg]

theorem wall_norm (x : ℝ) : ‖wall x‖ = 1 := by
  have h : ⟪ey, ez⟫ = 0 := by simp [ey, ez, EuclideanSpace.single, PiLp.inner_apply]
  have he : ‖ey‖ = 1 := by simp [ey, EuclideanSpace.single]
  have hs : ‖wall x‖ ^ 2 = 1 := by
    rw [wall, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h]
    simp only [norm_smul, he, ez_norm, mul_one, Real.norm_eq_abs, sq_abs, mul_zero, add_zero]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (wall x)]

theorem wall_cont : Continuous wall := by
  unfold wall angle
  fun_prop

variable {S : Type*} [MeasurableSpace S]

def data (ν : Measure S) : Profile ν where
  r := wall
  cont := wall_cont
  unit := wall_norm
  r_x := by intro x; simp [wall, ey, ez, EuclideanSpace.single]
  r_z := odd_z
  L := 1
  positive := one_pos
  left := left
  right := right
  H p := -(wall p.1 2) • ez
  meas := by
    have h : Measurable (fun x => wall x 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp wall_cont).measurable
    exact ((h.comp measurable_fst).neg.smul measurable_const).aestronglyMeasurable
  bound := 1
  bdd := .of_forall fun p => by
    rw [norm_smul, ez_norm, mul_one, norm_neg]
    exact (PiLp.norm_apply_le (wall p.1) 2).trans_eq (wall_norm _)
  H_x := by simp [ez, EuclideanSpace.single]
  H_y := .of_forall fun p => by simp [ez, EuclideanSpace.single]
  H_z := .of_forall fun p => by simp [odd_z]

variable (ν : Measure S)

def plane : Submodule ℝ (Field ν) := (component 2).ker

theorem plane_ae {u : Field ν} (hu : u ∈ plane ν) :
    ∀ᵐ p ∂cyl ν, u p 2 = 0 := by
  have h : component 2 u = 0 := hu
  filter_upwards [component_ae 2 u, Lp.eq_zero_iff_ae_eq_zero.mp h] with p hp hq
  exact hp.symm.trans hq

local instance planeProj : (plane ν)ᗮ.HasOrthogonalProjection := by
  let _ : CompleteSpace (plane ν)ᗮ := (plane ν).isClosed_orthogonal.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem project_z (u : Field ν) :
    ∀ᵐ p ∂cyl ν, (plane ν)ᗮ.starProjection u p = (u p 2) • ez := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ ez
  let v := L.compLp (component 2 u)
  have hv : ∀ᵐ p ∂cyl ν, v p = u p 2 • ez := by
    filter_upwards [L.coeFn_compLp (component 2 u), component_ae 2 u] with p hp hq
    exact hp.trans (congrArg L hq)
  have hperp : v ∈ (plane ν)ᗮ := by
    apply ((plane ν).mem_orthogonal _).mpr
    intro w hw
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [plane_ae ν hw, hv] with p h k
    rw [k, real_inner_smul_right]
    simp [ez, EuclideanSpace.inner_single_right, h]
  have hpar : u-v ∈ plane ν := by
    change component 2 (u-v) = 0
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [component_ae 2 (u-v), Lp.coeFn_sub u v, hv] with p hp hq hr
    rw [hp, hq, Pi.sub_apply, hr]
    simp [ez, EuclideanSpace.single]
  rw [Submodule.eq_starProjection_of_mem_orthogonal hperp
    ((plane ν).le_orthogonal_orthogonal hpar)]
  exact hv

variable [IsFiniteMeasure ν]

def model : Exterior ν (Field ν) where
  Z := ContinuousLinearMap.id ℝ _
  U := translate ν
  inverse := by intro a u; simp [translate_add]
  extend_shift := by intro a u; rfl
  W := (plane ν)ᗮ
  proj := by infer_instance
  stable := by
    intro a w hw
    apply ((plane ν).mem_orthogonal _).mpr
    intro u hu
    have e : translate ν (-a) u ∈ plane ν := by
      change component 2 _ = 0
      rw [component_shift, show component 2 u = 0 from hu, map_zero]
    have h := ((plane ν).mem_orthogonal _).mp hw _ e
    have k := (translate ν a).inner_map_map (translate ν (-a) u) w
    rw [translate_add, add_neg_cancel, translate_zero, h] at k
    exact k

theorem covariance : (model ν).Covariant (data ν).reference 1 := by
  intro a
  let R := (data ν).reference
  have e : (model ν).interior (R.step a) = (plane ν)ᗮ.starProjection (R.step a) := by
    change (ContinuousLinearMap.id ℝ (Field ν)).adjoint _ = _
    rw [ContinuousLinearMap.adjoint_id]
    rfl
  filter_upwards [project_z ν (R.step a), R.step_eq a] with p hp hq
  change R.H (shift a p) = R.H p - (1 : ℝ) • (model ν).interior (R.step a) p
  rw [e, hp, hq, one_smul]
  change -(wall (p.1 + a) 2) • ez =
    -(wall p.1 2) • ez - (wall (p.1 + a) - wall p.1) 2 • ez
  rw [PiLp.sub_apply, sub_smul, neg_smul, neg_smul]
  abel

/-- The reference translation by four has strictly positive projected
quadratic energy, exactly cancelled by the work of the reference field. -/
theorem cancellation (hν : ν univ ≠ 0) :
    let R := (data ν).reference
    0 < ‖(model ν).P (R.step 4)‖ ^ 2 ∧ (model ν).stray R 1 1 (R.step 4) = 0 := by
  let R := (data ν).reference
  refine ⟨sq_pos_of_pos (norm_pos_iff.mpr ?_), (model ν).stray_reference _ _ (covariance ν) 1 4⟩
  intro hz
  have hpos : cyl ν (Icc (-3) (-1) ×ˢ (univ : Set S)) ≠ 0 := by
    rw [cyl, Measure.prod_prod, Real.volume_Icc]
    exact mul_ne_zero (by norm_num) hν
  have hi : (model ν).interior (R.step 4) = 0 := by
    change (model ν).Z.adjoint ((model ν).P (R.step 4)) = 0
    rw [hz, map_zero]
  obtain ⟨p, hp, h, k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (((covariance ν) 4).and (Lp.eq_zero_iff_ae_eq_zero.mp hi)))
  have hl := left p.1 hp.1.2
  have hr := right (p.1 + 4) (by linarith [hp.1.1])
  change -(wall (p.1 + 4) 2) • ez =
    -(wall p.1 2) • ez - (1 : ℝ) • (model ν).interior (R.step 4) p at h
  rw [k, hl, hr] at h
  have hn := congrArg (fun z : Spin => z 2) h
  norm_num [ez, EuclideanSpace.single] at hn

end Example

end MicromagneticDynamicsLaw.Noether
