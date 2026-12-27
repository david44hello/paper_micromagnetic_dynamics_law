-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIRobin
public import MicromagneticDynamicsLaw.TorqueAngle

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real Set

/-- A polar angle joining the two axial states, allowing plateaux.
No integral of its derivative is assumed. -/
structure WallAngle (θ : ℝ → ℝ) : Prop where
  mono : Monotone θ
  ac : ∀ l r, AbsolutelyContinuousOnInterval θ l r
  left : Tendsto θ atBot (𝓝 0)
  right : Tendsto θ atTop (𝓝 π)

variable {θ : ℝ → ℝ}

theorem WallAngle.total (h : WallAngle θ) :
    Integrable (deriv θ) ∧ (∫ x, deriv θ x) = π := by
  have ht : Tendsto (fun t => ∫ x in -t..t, deriv θ x) atTop (𝓝 π) := by
    have h' := h.right.sub (h.left.comp tendsto_neg_atTop_atBot)
    rw [sub_zero] at h'
    exact h'.congr' (Eventually.of_forall fun t => (h.ac (-t) t).integral_deriv_eq_sub.symm)
  have hi : Integrable (deriv θ) := by
    apply integrable_of_intervalIntegral_norm_tendsto π _ tendsto_neg_atTop_atBot tendsto_id
    · simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (h.mono.deriv_nonneg)] using ht
    · intro t
      exact (h.ac (-t) t).intervalIntegrable_deriv.1
  exact ⟨hi, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) ht⟩

def radial (φ : ℝ) : Vec := !₂[cos φ, sin φ, 0]

def line (θ : ℝ → ℝ) (φ x : ℝ) : Vec :=
  sin (θ x) • radial φ + cos (θ x) • z

def lineGrad (θ : ℝ → ℝ) (φ x : ℝ) : Grad := ![deriv (line θ φ) x, 0, 0]

theorem line_unit (θ : ℝ → ℝ) (φ x : ℝ) : ‖line θ φ x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, dot]
  simp [line, radial, z]
  linear_combination sin (θ x) ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq (θ x)

theorem line_dx (φ : ℝ) {x : ℝ} (hx : DifferentiableAt ℝ θ x) :
    deriv (line θ φ) x =
      (cos (θ x) * deriv θ x) • radial φ + (-sin (θ x) * deriv θ x) • z := by
  exact ((hx.hasDerivAt.sin.smul_const (radial φ)).add (hx.hasDerivAt.cos.smul_const z)).deriv

theorem line_density (Di Db φ t : ℝ) {x : ℝ} (hx : DifferentiableAt ℝ θ x) :
    rotated Di Db t (line θ φ x) (lineGrad θ φ x) =
      (Di * cos (φ + t) + Db * sin (φ + t)) * deriv θ x := by
  unfold lineGrad
  rw [line_dx φ hx]
  simp [rotated, density, rotate, inter, bulk, line, radial, z, cos_add, sin_add]
  linear_combination (Di * (cos φ * cos t - sin φ * sin t) +
    Db * (sin φ * cos t + cos φ * sin t)) * deriv θ x * sin_sq_add_cos_sq (θ x)

/-- Constant across the section, with a genuine derivative in x. -/
def wallEnergy {S : Type*} [MeasurableSpace S] (ν : Measure S)
    (θ : ℝ → ℝ) (Di Db φ t : ℝ) :=
  energy (volume.prod ν) Di Db (fun p => line θ φ p.1) (fun p => lineGrad θ φ p.1) t

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsFiniteMeasure ν]

theorem wall_integrable (h : WallAngle θ) (Di Db φ t : ℝ) :
    Integrable (fun p : ℝ × S => rotated Di Db t (line θ φ p.1) (lineGrad θ φ p.1))
      (volume.prod ν) := by
  apply ((h.total.1.const_mul (Di * cos (φ+t) + Db * sin (φ+t))).comp_fst ν).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.mono.ae_differentiableAt] with p hp
  exact (line_density Di Db φ t hp).symm

theorem wall_energy (h : WallAngle θ) (Di Db φ t : ℝ) :
    wallEnergy ν θ Di Db φ t =
      π * ν.real univ * (Di * cos (φ + t) + Db * sin (φ + t)) := by
  have he : wallEnergy ν θ Di Db φ t =
      ∫ p : ℝ × S, ((Di * cos (φ + t) + Db * sin (φ + t)) * deriv θ p.1) *
        (1 : ℝ) ∂volume.prod ν := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.mono.ae_differentiableAt] with p hp
    rw [mul_one]
    exact line_density Di Db φ t hp
  rw [he, integral_prod_mul (fun x => (Di * cos (φ + t) + Db * sin (φ + t)) * deriv θ x)
    (fun _ : S => (1 : ℝ)), integral_const_mul, h.total.2, integral_const, smul_eq_mul]
  ring


theorem wall_deriv (h : WallAngle θ) (Di Db φ : ℝ) :
    HasDerivAt (wallEnergy ν θ Di Db φ)
      (π * ν.real univ * (-Di * sin φ + Db * cos φ)) 0 := by
  have hf := (hasDerivAt_id' (0 : ℝ)).const_add φ
  have hd := ((hf.cos.const_mul Di).add (hf.sin.const_mul Db)).const_mul (π * ν.real univ)
  rw [show wallEnergy ν θ Di Db φ = _ from funext (wall_energy ν h Di Db φ)]
  apply hd.congr_deriv
  simp

def wallTorque (ν : Measure S) (θ : ℝ → ℝ) (Di Db φ : ℝ) :=
  deriv (wallEnergy ν θ Di Db φ) 0

theorem wall_torque (h : WallAngle θ) (Di Db φ : ℝ) :
    wallTorque ν θ Di Db φ = π * ν.real univ * (-Di * sin φ + Db * cos φ) :=
  (wall_deriv ν h Di Db φ).deriv

/-- Attained joint positive and negative extrema of the angular
derivative, including vanishing coefficients and zero section measure. -/
theorem extrema (h : WallAngle θ) (Di Db : ℝ) :
    IsGreatest (range (wallTorque ν θ Di Db)) (π * ν.real univ * √(Di^2 + Db^2)) ∧
    IsLeast (range (wallTorque ν θ Di Db)) (-(π * ν.real univ * √(Di^2 + Db^2))) := by
  obtain ⟨⟨φ,hφ⟩,_⟩ := TorqueAngle.torque_max Di Db
  change -Di * sin φ + Db * cos φ = √(Di^2 + Db^2) at hφ
  have hp : 0 ≤ π * ν.real univ := mul_nonneg pi_pos.le measureReal_nonneg
  have hb (ψ : ℝ) : |wallTorque ν θ Di Db ψ| ≤ π * ν.real univ * √(Di^2 + Db^2) := by
    rw [wall_torque ν h, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (TorqueAngle.torque_abs Di Db ψ) hp
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩, ⟨⟨φ+π, ?_⟩, ?_⟩⟩
  · rw [wall_torque ν h, hφ]
  · rintro _ ⟨ψ,rfl⟩
    exact (abs_le.mp (hb ψ)).2
  · rw [wall_torque ν h, sin_add_pi, cos_add_pi, ← hφ]
    ring
  · rintro _ ⟨ψ,rfl⟩
    exact (abs_le.mp (hb ψ)).1

theorem pure_angles (h : WallAngle θ) (D : ℝ) :
    wallTorque ν θ D 0 0 = 0 ∧ wallTorque ν θ D 0 π = 0 ∧
    wallTorque ν θ D 0 (π/2) = -(π * ν.real univ * D) ∧
    wallTorque ν θ D 0 (-(π/2)) = π * ν.real univ * D ∧
    wallTorque ν θ 0 D 0 = π * ν.real univ * D ∧
    wallTorque ν θ 0 D π = -(π * ν.real univ * D) ∧
    wallTorque ν θ 0 D (π/2) = 0 ∧ wallTorque ν θ 0 D (-(π/2)) = 0 := by
  simp [wall_torque ν h]


theorem WallAngle.center (h : WallAngle θ) : ∃ x, θ x = π/2 := by
  obtain ⟨l,hl⟩ := (h.left.eventually (gt_mem_nhds (show 0 < π/2 by positivity))).exists
  obtain ⟨r,hr⟩ := (h.right.eventually
    (lt_mem_nhds (show π/2 < π by linarith [pi_pos]))).exists
  have hlr : l ≤ r := (h.mono.reflect_lt (hl.trans hr)).le
  have hc := (h.ac l r).continuousOn
  rw [uIcc_of_le hlr] at hc
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hlr hc (show π/2 ∈ Icc (θ l) (θ r)
    from ⟨hl.le,hr.le⟩)
  exact ⟨x,hx⟩

/-- Necessity uses a point in the wall core forced by the two limits.
Sufficiency holds on both faces for arbitrary exchange values there. -/
theorem wall_robin (h : WallAngle θ) (A : ℝ → ℝ → ℝ) (Di Db φ : ℝ) :
    (∀ x σ, σ = 1 ∨ σ = -1 →
      Robin (A x σ) Di Db (line θ φ x) (lineGrad θ φ x) (σ • z)) ↔ Db = 0 := by
  constructor
  · intro hr
    obtain ⟨x,hx⟩ := h.center
    have hc : line θ φ x 0 ≠ 0 ∨ line θ φ x 1 ≠ 0 := by
      simp [line, radial, z, hx]
      by_contra! he
      have e := sin_sq_add_cos_sq φ
      simp [he.1,he.2] at e
    exact (uniform_robin _ _ _ 1 one_ne_zero _ _ rfl hc).mp (hr x 1 (.inl rfl))
  · rintro rfl x σ hσ
    have hz : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
    rw [face_robin _ _ _ _ hz _ _ (by simp [lineGrad])]
    simp [lineGrad]

/-- A smooth witness joining the two poles. -/
def exampleAngle (x : ℝ) := 2 * arctan (exp x)

theorem example_wall : WallAngle exampleAngle where
  mono := fun _ _ h => mul_le_mul_of_nonneg_left (arctan_mono (exp_le_exp.mpr h)) (by norm_num)
  ac := by
    intro l r
    have hc : ContDiff ℝ 1 exampleAngle :=
      contDiff_const.mul (contDiff_arctan.comp Real.contDiff_exp)
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  left := by
    have h := (contDiff_arctan (n := 1)).continuous.continuousAt.tendsto.comp
      tendsto_exp_atBot
    unfold exampleAngle
    simpa [Function.comp_def] using h.const_mul 2
  right := by
    have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_exp_atTop
    unfold exampleAngle
    simpa [Function.comp_def, show 2 * (π/2) = π by ring] using h.const_mul 2

theorem nonzero_bloch :
    wallTorque (Measure.dirac ()) exampleAngle 1 0 (π/2) = -π := by
  rw [(pure_angles (Measure.dirac ()) example_wall 1).2.2.1]
  simp [Measure.real]

end MicromagneticDynamicsLaw.DMI
