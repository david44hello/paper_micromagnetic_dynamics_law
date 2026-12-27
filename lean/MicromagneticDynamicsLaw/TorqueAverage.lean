-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueSlice
public import MicromagneticDynamicsLaw.Limits

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Film ν K} {J : TestSpace ν} {T s γ : ℝ} {m : Path ν T}

/-- Physical parameters for the exterior projection. In a slab the
embedding is extension by zero. The frequency constant is γ₀. -/
structure Material (F : Film ν K) (s γ : ℝ) : Prop where
  mu : 0 < F.μ₀
  saturation : 0 < F.M
  spin : 0 < s
  scale : s * γ = F.μ₀ * F.M
  extension : ∃ Z : Noether.Field ν →ₗᵢ[ℝ] K, F.D.Z = Z.toContinuousLinearMap

omit [CompleteSpace K] in
theorem Material.gyro (h : Material F s γ) : 0 < γ :=
  pos_of_mul_pos_right (h.scale.symm ▸ mul_pos h.mu h.saturation : 0 < s * γ) h.spin.le

/-- Torque per twice the cross-sectional area and spin density. -/
def rate (m : Path ν T) (s : ℝ) (f : ℝ → ℝ) :=
  ((∫ t in Ioc 0 T, f t) / T) / (2 * m.Sarea * s)

def meanTorque (m : Path ν T) (F : Film ν K) :=
  (∫ t in Ioc 0 T, m.spinTorque F t) / T

/-- The transverse mass from the spatial profiles agrees with the
space-time width of the same wall. -/
theorem width_average {R : Reference ν} (U : Tails R)
    (h : Limits.Evolution m R J) (hz : m.axis.z = DMI.z) :
    ((∫ t in Ioc 0 T, ‖rot U (m.u t)‖^2) / T) / m.Sarea = m.width := by
  rw [Path.width, Axis.width_integral, window_integral h.positive (Limits.width_density m),
    intervalIntegral.integral_of_le h.positive.le]
  congr 2
  apply integral_congr_ae
  filter_upwards [h.slices, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hi
  have hs := h.sphere t ⟨hi.1.le,hi.2⟩
  have hw := (DMI.axis U hs).width_integral 1
  rw [Axis.width, div_one, div_one] at hw
  refine hw.trans (integral_congr_ae ?_)
  filter_upwards [ht.2.2.1] with p hp
  rw [hp,hz]
  rfl

omit [CompleteSpace K] in
theorem termI_continuous (F : Film ν K) : Continuous (termI F) := by
  unfold termI plane rot
  fun_prop

theorem termII_continuous (F : Film ν K) : Continuous (termII F) := by
  unfold termII axialField plane rot DMI.horizontal
  fun_prop

theorem along_wall {R : Reference ν} (h : Limits.Evolution m R J)
    {f : Noether.Field ν → ℝ} (hc : Continuous f) :
    IntegrableOn (fun t => f (m.u t)) (Ioc 0 T) := by
  have hu := h.ac.continuousOn
  rw [uIcc_of_le h.positive.le] at hu
  exact ((hc.comp_continuousOn hu).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self

omit [CompleteSpace K] in
/-- Theorem 1.2(b). This estimate for Term I needs neither azimuthal
balance nor a restriction on the other torque contributions. -/
theorem termI_average (p : Material F s γ) (h : Limits.Evolution m F.R J)
    (hz : m.axis.z = DMI.z) :
    IntegrableOn (fun t => termI F (m.u t)) (Ioc 0 T) ∧
    |rate m s (fun t => termI F (m.u t))| ≤ γ * F.M * m.width / 4 := by
  obtain ⟨Z,hZ⟩ := p.extension
  have hi := along_wall h (termI_continuous F)
  have hw := along_wall h (f := fun u => ‖rot F.T u‖^2) (by unfold rot; fun_prop)
  have hb : |∫ t in Ioc 0 T, termI F (m.u t)| ≤
      F.μ₀ * F.M^2 / 2 * ∫ t in Ioc 0 T, ‖rot F.T (m.u t)‖^2 := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs (hw.const_mul _) ?_)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact termI_bound p.mu.le Z hZ (h.sphere t ⟨ht.1.le,ht.2⟩)
  refine ⟨hi, ?_⟩
  have hs := p.spin
  have hA := h.area
  have hT := h.positive
  rw [rate, abs_div, abs_div, abs_of_pos hT, abs_of_pos (by positivity : 0 < 2*m.Sarea*s)]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hb hT.le)
    (by positivity : 0 ≤ 2*m.Sarea*s)).trans_eq ?_
  rw [← width_average F.T h hz, show F.μ₀ * F.M^2 = s * γ * F.M by rw [p.scale]; ring]
  field_simp
  ring

/-- A decomposition of the time integrals before any cross-term
cancellation. -/
theorem mean_split (h : Limits.Evolution m F.R J) (ha : Axial F.Φ)
    (hi : F.Di = 0) (hb : F.Db = 0) (s : ℝ) :
    IntegrableOn (m.spinTorque F) (Ioc 0 T) ∧
    meanTorque m F / (2*m.Sarea*s) =
      rate m s (fun t => termI F (m.u t)) + rate m s (fun t => termII F (m.u t)) := by
  have h₁ := along_wall h (termI_continuous F)
  have h₂ := along_wall h (termII_continuous F)
  have he : m.spinTorque F =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => termI F (m.u t) + termII F (m.u t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact spin_split F (h.sphere t ⟨ht.1.le,ht.2⟩) ha hi hb
  refine ⟨(h₁.add h₂).congr he.symm, ?_⟩
  rw [meanTorque, integral_congr_ae he, integral_add h₁ h₂, add_div, add_div]
  rfl

/-- Total torque bound in the nonchiral axial case. Only the window
mean of the cross term needs to vanish. -/
theorem mean_cap (p : Material F s γ) (h : Limits.Evolution m F.R J)
    (hz : m.axis.z = DMI.z) (ha : Axial F.Φ) (hi : F.Di = 0) (hb : F.Db = 0)
    (hc : rate m s (fun t => termII F (m.u t)) = 0) :
    |meanTorque m F / (2*m.Sarea*s)| ≤ γ * F.M * m.width / 4 := by
  rw [(mean_split h ha hi hb s).2, hc, add_zero]
  exact (termI_average p h hz).2

theorem torque_eq (h : m.Regular F J) (hz : m.axis.z = DMI.z) :
    m.torque = meanTorque m F := by
  rw [Path.torque_mean h hz, intervalIntegral.integral_of_le h.positive.le]
  rfl

end MicromagneticDynamicsLaw.Torque
