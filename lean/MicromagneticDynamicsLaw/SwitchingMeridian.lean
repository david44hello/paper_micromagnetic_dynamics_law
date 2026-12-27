-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingUniform

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real

namespace Meridian

/-- The sign σ = 1 starts at the south pole and σ = -1 at the north pole. -/
def spin (σ k t : ℝ) : Vec := !₂[0, sin (k*t), -σ * cos (k*t)]

def speed (σ k t : ℝ) : Vec := !₂[0, k * cos (k*t), σ * k * sin (k*t)]

/-- Co-moving transverse field in units of μ₀ H. -/
def drive (σ k α γ t : ℝ) : Vec :=
  !₂[σ * k / γ, α * k * cos (k*t) / γ, α * σ * k * sin (k*t) / γ]

lemma deriv (σ k t : ℝ) : HasDerivAt (spin σ k) (speed σ k t) t := by
  have h : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  apply vec_deriv (hasDerivAt_const _ _)
  · simpa [mul_comm] using h.sin
  · convert h.cos.const_mul (-σ) using 1
    ring

variable {σ T α γ s : ℝ}

lemma unit (hsig : σ ^ 2 = 1) (k t : ℝ) : ‖spin σ k t‖ = 1 := by
  have h : ‖spin σ k t‖ ^ 2 = 1 := by
    rw [spin, vec_sq, mul_pow, neg_sq, hsig]
    simp
  nlinarith [norm_nonneg (spin σ k t)]

lemma tangent (hsig : σ ^ 2 = 1) (k t : ℝ) :
    ⟪speed σ k t, spin σ k t⟫ = 0 := by
  rw [speed, spin, vec_inner]
  linear_combination -k * sin (k*t) * cos (k*t) * hsig

lemma transverse (hsig : σ ^ 2 = 1) (k α γ t : ℝ) :
    ⟪drive σ k α γ t, spin σ k t⟫ = 0 := by
  rw [drive, spin, vec_inner]
  linear_combination -α * k * sin (k*t) * cos (k*t) / γ * hsig

lemma force (hsig : σ ^ 2 = 1) (hg : 0 < γ) (k α t : ℝ) :
    γ • perp (spin σ k t) (drive σ k α γ t) =
      cross (spin σ k t) (speed σ k t) + α • speed σ k t := by
  rw [perp, transverse hsig, zero_smul, sub_zero]
  ext i
  fin_cases i <;> simp [spin, speed, drive, cross, cross_apply, mul_div_cancel₀ _ hg.ne']
  · linear_combination -σ * k * sin_sq_add_cos_sq (k*t)
  all_goals ring

lemma drive_sq (hsig : σ ^ 2 = 1) (k α γ t : ℝ) :
    ‖drive σ k α γ t‖ ^ 2 = (1 + α ^ 2) * k ^ 2 / γ ^ 2 := by
  rw [drive, vec_sq]
  simp only [div_pow, mul_pow, hsig]
  linear_combination α ^ 2 * k ^ 2 / γ ^ 2 * sin_sq_add_cos_sq (k*t)

variable {μ : Measure Vec} [IsFiniteMeasure μ]

def path (μ : Measure Vec) [IsFiniteMeasure μ] (σ T α γ : ℝ) : Motion μ :=
  coherent μ (spin σ (π/T)) (speed σ (π/T)) (drive σ (π/T) α γ)

theorem strong (hv : 0 < V μ) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (hsig : σ ^ 2 = 1) : Strong (path μ σ T α γ) T α γ s := by
  apply coherent_strong hv ht ha hg hs
  · exact fun t _ => deriv _ _ _
  · unfold speed
    apply vec_cont <;> fun_prop
  · unfold drive
    apply vec_cont <;> fun_prop
  · exact fun t _ => unit hsig _ _
  · exact fun t _ => tangent hsig _ _
  · exact fun t _ => force hsig hg _ _ _

lemma mean_path (hv : 0 < V μ) (σ T α γ t : ℝ) :
    (path μ σ T α γ).M axis t = -σ * cos (π/T*t) := by
  simp [path, Motion.M, coherent, mean_uniform hv, axis, spin, vec_inner]

lemma rate_path (hv : 0 < V μ) (σ T α γ t : ℝ) :
    (path μ σ T α γ).D axis t = σ * (π/T) * sin (π/T*t) := by
  simp [path, Motion.D, coherent, mean_uniform hv, axis, speed, vec_inner]

theorem full_reversal (hv : 0 < V μ) (ht : 0 < T) (hsig : σ ^ 2 = 1) (α γ : ℝ) :
    (path μ σ T α γ).delta axis T = π := by
  rw [Motion.delta, mean_path hv, mean_path hv, div_mul_cancel₀ _ ht.ne']
  rcases sq_eq_one_iff.mp hsig with h | h <;> simp [h, abs_of_pos pi_pos]

theorem angular (hv : 0 < V μ) (ht : 0 < T) (hsig : σ ^ 2 = 1) (α γ : ℝ) :
    (path μ σ T α γ).Angular axis T := by
  let u := path μ σ T α γ
  have he : (fun t => u.D axis t ^ 2 / (1 - u.M axis t ^ 2)) =ᵐ[window T]
      fun _ => (π/T) ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
      (countable_singleton T).ae_notMem (window T)] with t h hne
    have hx : π / T * t < π := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ ht]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_ne h.2 hne) pi_pos
    have hy := sin_pos_of_pos_of_lt_pi (mul_pos (div_pos pi_pos ht) h.1) hx
    simp only [u, rate_path hv, mean_path hv, mul_pow, neg_sq, hsig, one_mul]
    rw [show 1 - cos (π / T * t) ^ 2 = sin (π / T * t) ^ 2 by
      linarith [sin_sq_add_cos_sq (π / T * t)]]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hy.ne')
  unfold Motion.Angular
  rw [integral_congr_ae he, integral_constant ht, ← sq_abs, ← Motion.delta,
    full_reversal hv ht hsig]
  field_simp
  exact le_rfl

/-- Equality in the vector floor for a full reversal, with no angular input. -/
theorem impulse (hv : 0 < V μ) (ht : 0 < T) (hg : 0 < γ) (hsig : σ ^ 2 = 1) (α : ℝ) :
    (path μ σ T α γ).rms T * T = √(1 + α ^ 2) / γ * π := by
  have he : (path μ σ T α γ).exposure T =
      T * (V μ * ((1 + α ^ 2) * (π/T) ^ 2 / γ ^ 2)) := by
    simp only [Motion.exposure, path, coherent, uniform_sq, drive_sq hsig, integral_constant ht]
  rw [Motion.rms, he]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, div_pow (√(1 + α ^ 2)), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp

/-- Both orientations realize the hypotheses and exact cost on every finite
positive-volume magnet. -/
theorem attainment (hv : 0 < V μ) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (hsig : σ ^ 2 = 1) :
    let u := path μ σ T α γ
    Strong u T α γ s ∧ u.Symmetric axis_unit T ∧ u.E 0 = u.E T ∧ u.Angular axis T ∧
      u.delta axis T = π ∧ u.rms T * T = √(1 + α ^ 2) / γ * u.delta axis T := by
  refine ⟨strong hv ht ha hg hs hsig, coherent_symmetric _ _ _ axis_unit T, rfl,
    angular hv ht hsig α γ, full_reversal hv ht hsig α γ, ?_⟩
  rw [full_reversal hv ht hsig, impulse hv ht hg hsig]

end Meridian

end MicromagneticDynamicsLaw.Switching
