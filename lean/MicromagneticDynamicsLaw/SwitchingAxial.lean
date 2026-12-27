-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingBounds

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {μ : Measure Vec} [IsFiniteMeasure μ]
variable {u : Motion μ} {T α γ s : ℝ} {A : ℝ → ℝ} {z : Vec}

def pulse (A : ℝ → ℝ) (T : ℝ) := ∫ t in Ioc 0 T, A t ^ 2

def weighted (u : Motion μ) (z : Vec) (A : ℝ → ℝ) (T : ℝ) :=
  ∫ t in Ioc 0 T, A t ^ 2 * u.weight z t

def axialRms (A : ℝ → ℝ) (T : ℝ) := Real.sqrt (pulse A T / T)

lemma mean_memLp {g : ℝ → Field μ} (hg : MemLp g 2 (window T)) (z : Vec) :
    MemLp (fun t => mean z (g t)) 2 (window T) := by
  simpa [mean, div_eq_inv_mul] using
    hg.continuousLinearMap_comp ((V μ)⁻¹ • innerSL ℝ (uniform μ z))

lemma axial_scalar (hv : 0 < V μ) (hz : ‖z‖ = 1) (a : ℝ) :
    mean z (a • uniform μ z) = a := by
  rw [mean, real_inner_smul_right, real_inner_self_eq_norm_sq, unit_sq (uniform_unit hz),
    mul_div_cancel_right₀ _ hv.ne']

namespace Strong

variable (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
include sol hz

/-- The axial amplitude is in time L² as a consequence of the vector-field input. -/
lemma axial_memLp (hb : u.Axial z A T) : MemLp A 2 (window T) := by
  refine (mean_memLp sol.field_sq z).ae_eq ?_
  filter_upwards [hb] with t ht
  rw [ht, axial_scalar sol.volume_pos hz]

lemma weighted_integrable (hb : u.Axial z A T) :
    Integrable (fun t => A t ^ 2 * u.weight z t) (window T) := by
  have ha := (sol.axial_memLp hz hb).integrable_sq
  refine ha.mono_nonneg (ha.aemeasurable.mul (sol.weight_meas z)).aestronglyMeasurable ?_ ?_
  · filter_upwards [sol.weight_pos_ae hz] with t ht
    exact mul_nonneg (sq_nonneg _) ht
  · filter_upwards with t
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem weighted_le (hb : u.Axial z A T) : weighted u z A T ≤ pulse A T := by
  apply integral_mono_ae (sol.weighted_integrable hz hb) (sol.axial_memLp hz hb).integrable_sq
  filter_upwards with t
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

omit hz in
/-- Integrated force balance for an axial field with the energy change retained. -/
theorem axial_power (hb : u.Axial z A T) :
    γ * V μ * (∫ t in Ioc 0 T, A t * u.D z t) =
      α * u.action T + (u.E T - u.E 0) / s := by
  rw [← sol.energy_integral, Motion.action, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (sol.action_integrable.const_mul _) sol.energy_integrable]
  apply integral_congr_ae
  filter_upwards [sol.equation, hb] with t ht ht'
  have he := ht.power
  rw [ht', real_inner_smul_left, mean_mul sol.volume_pos] at he
  change γ * V μ * (A t * mean z (u.p t)) = _
  linarith only [he]

theorem axial_work (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T) (hb : u.Axial z A T) :
    (1 + α ^ 2) / α * u.polarAction z T ≤ γ * (∫ t in Ioc 0 T, A t * u.D z t) := by
  have h := integral_mono_ae
    ((sol.rate_integrable hz).const_mul ((1 + α ^ 2) / α * V μ))
    (sol.action_integrable.const_mul α) (by
      filter_upwards [sol.equation, hi, hb] with t ht hi' hb'
      exact ht.axial_rate hz sol.volume_pos sol.damping_pos hi' hb')
  rw [integral_const_mul, integral_const_mul] at h
  change (1 + α ^ 2) / α * V μ * u.polarAction z T ≤ α * u.action T at h
  apply le_of_mul_le_mul_left _ sol.volume_pos
  linarith only [h, sol.axial_power hb, div_nonneg (sub_nonneg.mpr he) sol.spin_pos.le]

theorem axial_CS (hb : u.Axial z A T) :
    (∫ t in Ioc 0 T, A t * u.D z t) ^ 2 ≤ weighted u z A T * u.polarAction z T := by
  refine weighted_CS (sol.axial_memLp hz hb) (sol.D_meas z) (sol.weight_meas z)
    (sol.weight_pos_ae hz) ?_ ?_ (sol.rate_integrable hz)
  · filter_upwards with t
    exact sub_le_self _ (sq_nonneg _)
  · filter_upwards [sol.equation] with t ht
    exact velocity_at_pole hz sol.volume_pos ht.unit ht.tangent

/-- Weighted pulse bound for the entire polar action without any angular-length input. -/
theorem axial_action (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T) (hb : u.Axial z A T) :
    ((1 + α ^ 2) / (α * γ)) ^ 2 * u.polarAction z T ≤ weighted u z A T := by
  have hr : 0 ≤ u.polarAction z T := integral_nonneg_of_ae (sol.rate_nonneg hz)
  have ha := sol.damping_pos
  have hg := sol.gyro_pos
  rcases hr.eq_or_lt with hr0 | hr0
  · rw [← hr0, mul_zero]
    apply integral_nonneg_of_ae
    filter_upwards [sol.weight_pos_ae hz] with t ht
    exact mul_nonneg (sq_nonneg _) ht
  have hp : (1 + α ^ 2) / (α * γ) * u.polarAction z T ≤ ∫ t in Ioc 0 T, A t * u.D z t := by
    rw [← div_div, div_mul_eq_mul_div, div_le_iff₀' hg]
    exact sol.axial_work hz hi he hb
  apply le_of_mul_le_mul_right _ hr0
  have hcs := (pow_le_pow_left₀ (by positivity) hp 2).trans (sol.axial_CS hz hb)
  linarith only [hcs]

/-- Theorem 1.4(b), both pulse-energy inequalities. -/
theorem axial_energy (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T)
    (hb : u.Axial z A T) (hang : u.Angular z T) :
    ((1 + α ^ 2) / (α * γ)) ^ 2 * (u.delta z T ^ 2 / T) ≤ weighted u z A T ∧
      weighted u z A T ≤ pulse A T := by
  refine ⟨le_trans ?_ (sol.axial_action hz hi he hb), sol.weighted_le hz hb⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_iff₀' sol.time_pos, Motion.delta, sq_abs]
  exact hang

/-- Theorem 1.4(b), RMS axial impulse. -/
theorem axial (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T)
    (hb : u.Axial z A T) (hang : u.Angular z T) :
    (1 + α ^ 2) / (α * γ) * u.delta z T ≤ axialRms A T * T := by
  have h := sol.axial_energy hz hi he hb hang
  have ht := sol.time_pos
  have hp : 0 ≤ pulse A T := integral_nonneg (fun _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ht.le)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
  have hl := h.1.trans h.2
  rw [← mul_div_assoc, div_le_iff₀ ht] at hl
  rw [le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_right hl ht.le]

end Strong

/-- A scalar function has zero derivative almost everywhere on its zero set.
The zeros with nonzero derivative form a discrete set. -/
lemma deriv_ae_zero_on_level (f : ℝ → ℝ) (T : ℝ) :
    ∀ᵐ t ∂window T, f t = 0 → deriv f t = 0 := by
  let S := {t | f t = 0 ∧ deriv f t ≠ 0}
  have hd : DiscreteTopology S := by
    apply discreteTopology_of_noAccPts
    intro t ht hacc
    exact ht.2 (deriv_zero_of_frequently_const
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono (fun x hx => hx.1)))
  have hc : S.Countable := IsLindelof.of_coe.countable hd
  filter_upwards [hc.ae_notMem (window T)] with t ht hx
  exact by_contra (fun h => ht ⟨hx, h⟩)

namespace Strong

variable (sol : Strong u T α γ s) (hz : ‖z‖ = 1)
include sol hz

theorem weighted_lt (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T)
    (hb : u.Axial z A T) (hang : u.Angular z T) (hd : 0 < u.delta z T) :
    weighted u z A T < pulse A T := by
  refine lt_of_le_of_ne (sol.weighted_le hz hb) ?_
  intro heq
  have hae := (integral_eq_iff_of_ae_le (sol.weighted_integrable hz hb)
    (sol.axial_memLp hz hb).integrable_sq (by
      filter_upwards with t
      exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _)))).mp heq
  have hzero : (∫ t in Ioc 0 T, A t * u.D z t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hae, sol.mean_velocity z, deriv_ae_zero_on_level (u.M z) T]
      with t ht hv hz'
    change A t ^ 2 * (1 - u.M z t ^ 2) = A t ^ 2 at ht
    have hp : A t ^ 2 * u.M z t ^ 2 = 0 := by linarith only [ht]
    rcases mul_eq_zero.mp hp with h0 | h0
    · simp [sq_eq_zero_iff.mp h0]
    · have he' := hz' (sq_eq_zero_iff.mp h0)
      rw [hv.deriv] at he'
      simp [he']
  have hr : 0 < u.polarAction z T := by
    have hd' : u.delta z T ^ 2 ≤ T * u.polarAction z T := by
      rw [Motion.delta, sq_abs]; exact hang
    exact pos_of_mul_pos_right ((sq_pos_of_pos hd).trans_le hd') sol.time_pos.le
  have ha := sol.damping_pos
  have hp := sol.axial_work hz hi he hb
  rw [hzero, mul_zero] at hp
  exact (not_lt_of_ge hp) (by positivity)

/-- The unweighted RMS inequality cannot be attained for nonzero angle change. -/
theorem axial_strict (hi : u.Symmetric hz T) (he : u.E 0 ≤ u.E T)
    (hb : u.Axial z A T) (hang : u.Angular z T) (hd : 0 < u.delta z T) :
    (1 + α ^ 2) / (α * γ) * u.delta z T < axialRms A T * T := by
  have hl := (sol.axial_energy hz hi he hb hang).1.trans_lt (sol.weighted_lt hz hi he hb hang hd)
  have ht := sol.time_pos
  rw [← mul_div_assoc, div_lt_iff₀ ht] at hl
  refine lt_of_le_of_ne (sol.axial hz hi he hb hang) ?_
  intro heq
  have heq' := congrArg (fun v : ℝ => v ^ 2) heq
  have hp : 0 ≤ pulse A T := integral_nonneg (fun _ => sq_nonneg _)
  simp only [mul_pow, axialRms, Real.sq_sqrt (div_nonneg hp ht.le)] at heq'
  field_simp at heq'
  exact (ne_of_lt hl) (by field_simp; exact heq')

end Strong

end MicromagneticDynamicsLaw.Switching
