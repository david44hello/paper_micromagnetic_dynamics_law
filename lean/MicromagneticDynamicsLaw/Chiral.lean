-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Stray

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : Spin μ}

namespace Axis
variable (a : Axis q)

def chiralField (Di Db : ℝ) := Di • a.rot + Db • a.transverse
def torque (Di Db : ℝ) (w : Field μ) := -2 * ⟪a.chiralField Di Db, w⟫

theorem chiral_norm (Di Db : ℝ) :
    ‖a.chiralField Di Db‖ = Real.sqrt (Di ^ 2 + Db ^ 2) * ‖a.rot‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [chiralField, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    a.rot_transverse, norm_smul, norm_smul, a.transverse_norm, mul_pow,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- The unconditional bulk torque bound for both DMI coefficients together.
w denotes the in-plane gradient of the axial spin. -/
theorem bulk_bound (Di Db : ℝ) (w : Field μ) :
    |a.torque Di Db w| ≤
    2 * Real.sqrt (Di ^ 2 + Db ^ 2) *
      Real.sqrt (∫ r, (1 - ⟪a.z, q.m r⟫ ^ 2) ∂μ) * ‖w‖ := by
  have hw := a.width_integral 1
  rw [width, div_one, div_one] at hw
  rw [← hw, Real.sqrt_sq (norm_nonneg _), torque, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := abs_real_inner_le_norm (a.chiralField Di Db) w
  rw [a.chiral_norm] at hh
  linarith

/-- The z-derivative term of bulk DMI is rotation invariant. The reduced
DMI energy is written along the in-plane rotation, with any constant c. -/
def rotatedEnergy (Di Db c : ℝ) (w : Field μ) (t : ℝ) : ℝ :=
  -2 * Di * (Real.cos t * ⟪a.transverse, w⟫ + Real.sin t * ⟪a.rot, w⟫) +
   2 * Db * (Real.cos t * ⟪a.rot, w⟫ - Real.sin t * ⟪a.transverse, w⟫) + c

theorem rotation_derivative (Di Db c : ℝ) (w : Field μ) :
    HasDerivAt (a.rotatedEnergy Di Db c w) (a.torque Di Db w) 0 := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have hd := ((((hc.mul_const ⟪a.transverse, w⟫).add
    (hs.mul_const ⟪a.rot, w⟫)).const_mul (-2 * Di)).add
      (((hc.mul_const ⟪a.rot, w⟫).sub
        (hs.mul_const ⟪a.transverse, w⟫)).const_mul (2 * Db))).add_const c
  apply hd.congr_deriv
  simp only [Real.cos_zero, Real.sin_zero, torque, chiralField, inner_add_left, real_inner_smul_left]
  ring

theorem rot_sq_ae : ∀ᵐ r ∂μ, ‖a.rot r‖ ^ 2 = 1 - ⟪a.z, q.m r⟫ ^ 2 := by
  filter_upwards [a.generator, q.unit] with r hrot hm
  rw [hrot, ← real_inner_self_eq_norm_sq, J_inner _ _ _ a.unit,
    real_inner_self_eq_norm_sq, hm, real_inner_comm a.z (q.m r), one_pow, sq]

theorem chiral_norm_ae (Di Db : ℝ) :
    ∀ᵐ r ∂μ, ‖a.chiralField Di Db r‖ = Real.sqrt (Di ^ 2 + Db ^ 2) * ‖a.rot r‖ := by
  filter_upwards [Lp.coeFn_add (Di • a.rot) (Db • a.transverse),
    Lp.coeFn_smul Di a.rot, Lp.coeFn_smul Db a.transverse, a.transverse_ae, a.rot_sq_ae,
    a.generator, q.unit] with r h1 h2 h3 h4 h5 h6 h7
  have ho : ⟪a.rot r, a.transverse r⟫ = 0 := by
    rw [h6, h4, inner_sub_right, real_inner_smul_right, J_orth, J_orth_left]
    ring
  have hn : ‖a.transverse r‖ ^ 2 = ‖a.rot r‖ ^ 2 := by
    rw [h4, norm_sub_sq_real, real_inner_smul_right, real_inner_comm a.z (q.m r),
      norm_smul, a.unit, Real.norm_eq_abs, mul_one, sq_abs, h7, h5]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [chiralField, h1, Pi.add_apply, h2, h3, Pi.smul_apply]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs,
    hn, mul_pow, Real.sq_sqrt (by positivity)]
  ring

theorem directional_bound (Di Db : ℝ) (w : Field μ) :
    |a.torque Di Db w| ≤ 2 * Real.sqrt (Di ^ 2 + Db ^ 2) *
      ∫ r, ‖a.rot r‖ * ‖w r‖ ∂μ := by
  have hh : Integrable (fun r => ‖a.rot r‖ * ‖w r‖) μ := (Lp.memLp a.rot).norm.integrable_mul (Lp.memLp w).norm
  rw [torque, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [L2.inner_def, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hh.const_mul _)
  filter_upwards [a.chiral_norm_ae Di Db] with r hr
  rw [Real.norm_eq_abs, ← mul_assoc, ← hr]
  exact abs_real_inner_le_norm _ _
end Axis

end MicromagneticDynamicsLaw
