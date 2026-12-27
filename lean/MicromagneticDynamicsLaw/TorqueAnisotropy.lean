-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueSlice

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether

/-! The uniaxial density on the sphere with an arbitrary bounded measurable
coefficient on the cross section. The force represented here is the
intrinsic gradient, so both subtracted value and gradient vanish at the poles. -/

def direction (m : Vec) := m 2 ^ 2 • m - m 2 • DMI.z

theorem component_bound (m : Vec) : |m 2| ≤ ‖m‖ :=
  PiLp.norm_apply_le m 2

theorem direction_lipschitz {m n : Vec} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) :
    ‖direction n - direction m‖ ≤ 4 * ‖n-m‖ := by
  have ha := (component_bound m).trans_eq hm
  have hb := (component_bound n).trans_eq hn
  have hd : |n 2 - m 2| ≤ ‖n-m‖ := component_bound (n-m)
  have hq : |n 2 ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (n 2)]
  have hs : |n 2 ^ 2 - m 2 ^ 2| ≤ 2 * ‖n-m‖ := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul (by linarith [abs_add_le (n 2) (m 2)]) hd (abs_nonneg _) (by norm_num)
  have he : direction n - direction m =
      (n 2 ^ 2 • (n-m) + (n 2 ^ 2 - m 2 ^ 2) • m) - (n 2 - m 2) • DMI.z := by
    unfold direction
    module
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_smul, norm_smul, hm, DMI.z_unit, mul_one, mul_one]
  simp only [Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_right hq (norm_nonneg (n-m)),hs,hd]

theorem direction_remainder (k : ℝ) {m n : Vec} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) :
    |k * (1 - n 2 ^ 2) - k * (1 - m 2 ^ 2) - ⟪(2*k) • direction m,n-m⟫| ≤
      |k| * ‖n-m‖ ^ 2 := by
  have hch : ⟪m,n-m⟫ = -(1/2)*‖n-m‖^2 := by
    rw [inner_sub_right, norm_sub_sq_real, real_inner_comm n m, real_inner_self_eq_norm_sq,
      hm, hn]
    ring
  have hz : ⟪DMI.z,n-m⟫ = n 2 - m 2 := by simp [DMI.dot, DMI.z]
  rw [direction,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,hch,hz]
  have he : k * (1 - n 2^2) - k * (1 - m 2^2) -
      2*k*(m 2^2*(-(1/2)*‖n-m‖^2) - m 2*(n 2 - m 2)) =
      k * (m 2^2*‖n-m‖^2 - (n 2-m 2)^2) := by ring
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ha := (component_bound m).trans_eq hm
  have hd : |n 2 - m 2| ≤ ‖n-m‖ := component_bound (n-m)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hx := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs hx
  rw [abs_le]
  constructor
  · linarith [mul_nonneg (sq_nonneg (m 2)) (sq_nonneg ‖n-m‖)]
  · linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖n-m‖), sq_nonneg (n 2-m 2)]

variable {S : Type*} [MeasurableSpace S]

/-- Realization in the same anisotropy class used by the weak Robin pairing. -/
def anisotropy (Ku : S → ℝ) (hm : Measurable Ku) (C : ℝ) (hc : 0 ≤ C)
    (hk : ∀ y, |Ku y| ≤ C) : Anisotropy S where
  Φ y m := Ku y * (1 - m 2 ^ 2)
  grad y m := (2 * Ku y) • direction m
  meas := by
    change Measurable (fun p : S × Vec => Ku p.1 * (1 - p.2 2 ^ 2))
    have he : Measurable (fun m : Vec => m 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.measurable
    exact (hm.comp measurable_fst).mul
      (measurable_const.sub ((he.comp measurable_snd).pow_const 2))
  grad_meas := by
    have hd : Continuous direction := by unfold direction; fun_prop
    exact (measurable_const.mul (hm.comp measurable_fst)).smul
      (hd.measurable.comp measurable_snd)
  pole := by
    intro y m hu hx hy
    have hz : m 2 ^ 2 = 1 := by
      have h := real_inner_self_eq_norm_sq m
      rw [DMI.dot, hu, hx, hy] at h
      linarith
    have he : m 2 • DMI.z = m := by
      ext i
      fin_cases i <;> simp [DMI.z, hx, hy]
    simp [direction, hz, he]
  C := 8*C
  lipschitz := by
    intro y m n hu hv
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hk y) (by norm_num : (0:ℝ)≤2))
      (direction_lipschitz hu hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  remainder := by
    intro y m n hu hv
    exact (direction_remainder (Ku y) hu hv).trans
      (mul_le_mul_of_nonneg_right (by linarith [hk y]) (sq_nonneg _))

theorem anisotropy_axial (Ku : S → ℝ) (hm : Measurable Ku) (C : ℝ) (hc : 0 ≤ C)
    (hk : ∀ y, |Ku y| ≤ C) : Axial (anisotropy Ku hm C hc hk) :=
  uniaxial Ku fun _ _ _ => rfl

end MicromagneticDynamicsLaw.Torque
