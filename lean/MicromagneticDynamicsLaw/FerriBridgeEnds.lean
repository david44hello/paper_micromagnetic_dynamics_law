-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeCore

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

theorem ez_axis : ez = axis := by
  ext i
  fin_cases i <;> simp [ez, axis, EuclideanSpace.single]

theorem chord {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x,y-x⟫ = -(1/2)*‖y-x‖^2 := by
  rw [inner_sub_right, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_comm x y, hx, hy]
  ring

variable {R : Reference ν}

/-- Orientation of the common reference. The compact-transition profile
has this property definitionally. -/
def Oriented (T : Tails R) : Prop := ∀ p, T.axis p = pole p.1

theorem oriented_profile [IsFiniteMeasure ν] (P : Profile ν) : Oriented P.tails :=
  fun _ => rfl

def excessZ (R : Reference ν) (u : Space ν) (p : ℝ × S) : ℝ :=
  ⟪axis,R.wall u p - pole p.1⟫

theorem excessZ_int {T : Tails R} (hT : Oriented T) {u : Space ν} (hu : OnSphere R u) :
    Integrable (excessZ R u) (cyl ν) := by
  have hm : AEStronglyMeasurable (excessZ R u) (cyl ν) :=
    aestronglyMeasurable_const.inner ((T.meas.add (Lp.aestronglyMeasurable u)).sub
      (pole_meas.comp measurable_fst).aestronglyMeasurable)
  refine ((L2.integrable_inner (𝕜 := ℝ) (T.core+u) (T.core+u)).const_mul (1/2:ℝ)).mono' hm ?_
  filter_upwards [Anisotropy.offset_ae T u, hu] with p h hp
  rw [hT] at h
  change ‖excessZ R u p‖ ≤ 1/2 * ⟪(T.core+u) p,(T.core+u) p⟫
  rw [excessZ, Real.norm_eq_abs, real_inner_self_eq_norm_sq, ← h]
  have e := chord (pole_norm p.1) hp
  have ea : |⟪pole p.1,R.wall u p - pole p.1⟫| = 1/2 * ‖R.wall u p - pole p.1‖^2 := by
    rw [e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2), abs_of_nonneg (sq_nonneg _)]
  apply le_of_eq
  rw [← ea]
  have eq : pole p.1 = axis ∨ pole p.1 = -axis := by unfold pole; rw [ez_axis]; split <;> simp
  rcases eq with e' | e' <;> simp [e']

variable [IsFiniteMeasure ν]

theorem jump_strip {l r : ℝ} (hl : l ≤ r) (k : ℝ) :
    let s := Set.Ioc l r ×ˢ (Set.univ : Set S)
    let b := s.indicator (fun _ => k)
    Integrable b (cyl ν) ∧ (∫ p, b p ∂cyl ν) = (r-l)*ν.real Set.univ*k := by
  intro s b
  have hm : MeasurableSet s := measurableSet_Ioc.prod MeasurableSet.univ
  have hf : cyl ν s ≠ ⊤ := by
    rw [show cyl ν s = _ from Measure.prod_prod (μ := (volume : Measure ℝ)) (ν := ν)
      (Set.Ioc l r) Set.univ]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne (measure_ne_top _ _)
  refine ⟨(integrable_indicator_iff hm).mpr (integrableOn_const hf), ?_⟩
  rw [show b = _ from rfl, integral_indicator hm, setIntegral_const, smul_eq_mul]
  unfold Measure.real s
  rw [Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hl)]

def poleJump (a : ℝ) (p : ℝ × S) := ⟪axis,pole (p.1+a) - pole p.1⟫

theorem pole_integral (a : ℝ) :
    Integrable (poleJump a) (cyl ν) ∧
    (∫ p, poleJump a p ∂cyl ν) = -(2*ν.real Set.univ)*a := by
  rcases le_total 0 a with ha | ha
  · have e : (poleJump a : ℝ × S → ℝ) =
        (Set.Ioc (-a) 0 ×ˢ Set.univ).indicator (fun _ => -2) := by
      funext p
      simp only [poleJump, pole, ez_axis, Set.indicator, Set.mem_prod, Set.mem_Ioc,
        Set.mem_univ, and_true, inner_sub_right]
      split_ifs <;> norm_num [inner_neg_right, ← ez_axis] <;> grind
    rw [e]
    obtain ⟨hi,he⟩ := jump_strip (ν := ν) (neg_nonpos.mpr ha) (-2)
    exact ⟨hi, he.trans (by ring)⟩
  · have e : (poleJump a : ℝ × S → ℝ) =
        (Set.Ioc 0 (-a) ×ˢ Set.univ).indicator (fun _ => 2) := by
      funext p
      simp only [poleJump, pole, ez_axis, Set.indicator, Set.mem_prod, Set.mem_Ioc,
        Set.mem_univ, and_true, inner_sub_right]
      split_ifs <;> norm_num [inner_neg_right, ← ez_axis] <;> grind
    rw [e]
    obtain ⟨hi,he⟩ := jump_strip (ν := ν) (neg_nonneg.mpr ha) 2
    exact ⟨hi, he.trans (by ring)⟩

theorem excessZ_move {T : Tails R} (hT : Oriented T) {u : Space ν}
    (hu : OnSphere R u) (a : ℝ) :
    (∫ p, excessZ R (R.move a u) p ∂cyl ν) =
      (∫ p, excessZ R u p ∂cyl ν) + -(2*ν.real Set.univ)*a := by
  have e : excessZ R (R.move a u) =ᵐ[cyl ν]
      (fun p => excessZ R u (shift a p) + poleJump a p) := by
    filter_upwards [R.move_ae a u] with p hp
    unfold excessZ poleJump
    rw [hp, inner_sub_right, inner_sub_right, inner_sub_right, shift_apply]
    ring
  have hi : Integrable (fun p => excessZ R u (shift a p)) (cyl ν) :=
    (shift_mp ν a).integrable_comp (excessZ_int hT hu).aestronglyMeasurable |>.mpr
      (excessZ_int hT hu)
  obtain ⟨hj,he⟩ := pole_integral (ν := ν) a
  rw [integral_congr_ae e, integral_add hi hj, he, integral_shift]

/-- Differentiate the translated excess axial moment. The chord identity
gives a quadratic error against the projected axis in L². This avoids
interchanging a derivative with an integral against a constant field. -/
theorem endpoint {T : Tails R} (hT : Oriented T) {u x z : Space ν}
    (hu : OnSphere R u) (hz : ∀ᵐ p ∂cyl ν, z p = tangent (R.wall u p) axis)
    (hd : HasDerivAt (fun a => R.move a u) x 0) :
    ⟪z,x⟫ = -(2*ν.real Set.univ) := by
  let F (a : ℝ) := ∫ p, excessZ R (R.move a u) p ∂cyl ν
  have df : HasDerivAt F ⟪z,x⟫ 0 := by
    apply deriv_of_remainder (C := (1/2:ℝ)) hd
    filter_upwards with a
    unfold F
    rw [R.move_zero]
    apply integral_remainder (excessZ_int hT (hu.move a)) (excessZ_int hT hu)
    filter_upwards [hu, hu.move a, hz] with p hp ha h
    have he : R.move a u p - u p = R.wall (R.move a u) p - R.wall u p := by
      simp [Reference.wall]
    have hb := abs_real_inner_le_norm (R.wall u p) axis
    have hx : ‖axis‖ = 1 := ez_axis ▸ ez_norm
    rw [hp, hx, one_mul] at hb
    rw [he, h, tangent, inner_sub_left, real_inner_smul_left, chord hp ha]
    have eq : excessZ R (R.move a u) p - excessZ R u p =
        ⟪axis,R.wall (R.move a u) p - R.wall u p⟫ := by
      unfold excessZ
      simp only [inner_sub_right]
      ring
    rw [eq, sub_sub_cancel, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      abs_of_nonneg (sq_nonneg ‖R.wall (R.move a u) p - R.wall u p‖)]
    exact mul_le_of_le_one_left (by positivity) hb
  have e : HasDerivAt F (-(2*ν.real Set.univ)) 0 := by
    have he := ((hasDerivAt_id' (0:ℝ)).const_mul (-(2*ν.real Set.univ))).const_add
      (∫ p, excessZ R u p ∂cyl ν)
    rw [mul_one] at he
    exact he.congr_of_eventuallyEq (.of_forall (excessZ_move hT hu))
  exact df.unique e

end Bridge

end MicromagneticDynamicsLaw.Ferri
