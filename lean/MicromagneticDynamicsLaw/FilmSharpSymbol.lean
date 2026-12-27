-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FilmSharpKernel

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

open MeasureTheory (convolution)
open ContinuousLinearMap (mul)

/-- Projection onto the x component of the wavevector, tested with eₓ. -/
def xx (k t : ℝ) := k ^ 2 / (k ^ 2 + t ^ 2)

theorem poisson_L1 (k : ℝ) : Integrable (poisson k) := by
  by_cases hk : k = 0
  · unfold poisson; simp [hk]
  have hp := abs_pos.mpr hk
  have hi : IntegrableOn (poisson k) (Iic 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hp 0).const_mul (|k| / 2)) ?_ measurableSet_Iic
    intro t ht
    rw [poisson, abs_of_nonpos (mem_Iic.mp ht), neg_mul_neg]
  have hj : IntegrableOn (poisson k) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).const_mul (|k| / 2))
      ?_ measurableSet_Ioi
    intro t ht
    rw [poisson, abs_of_pos (mem_Ioi.mp ht)]
  simpa using hi.union hj

theorem response_convolution (k h : ℝ) :
    response k h = convolution (slab h) (poisson k) (mul ℝ ℝ) volume := by
  ext z
  rw [response, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with c
  by_cases hc : c ∈ Icc 0 h <;> simp [slab, hc]

theorem response_L1 (k h : ℝ) : Integrable (response k h) := by
  rw [response_convolution]
  exact (slab_L1 h).integrable_convolution _ (poisson_L1 k)

theorem response_L2 (k h : ℝ) : MemLp (response k h) 2 := by
  have hi := response_L1 k h
  rw [memLp_two_iff_integrable_sq hi.aestronglyMeasurable]
  let B := (|k| / 2) * volume.real (Icc 0 h)
  have hb (z : ℝ) : ‖response k h z‖ ≤ B := by
    exact norm_setIntegral_le_of_norm_le_const (C := |k| / 2) measure_Icc_lt_top
      (fun c _ => (Real.norm_eq_abs _).le.trans (poisson_bound _ _))
  refine (hi.mul_const B).mono (by simp_rw [sq]; exact hi.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [sq, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hb z).trans (le_abs_self B)) (norm_nonneg _)

theorem transform_response (k h η : ℝ) :
    transform (response k h) η = transform (slab h) η * transform (poisson k) η := by
  have he : (fun z => (response k h z : ℂ)) =
      convolution (fun c => (slab h c : ℂ)) (fun z => (poisson k z : ℂ)) (mul ℂ ℂ) volume := by
    rw [response_convolution]
    ext z
    simp [convolution, ← integral_complex_ofReal]
  unfold transform
  rw [he]
  exact Real.fourier_mul_convolution_eq (R := ℂ) (slab_L1 h).ofReal (poisson_L1 k).ofReal η


private theorem frac {b t : ℝ} (hb : 0 < b) :
    (↑b / 2 : ℂ) * (1 / (↑b - ↑t * Complex.I)) +
    (↑b / 2 : ℂ) * (-1 / (-↑b - ↑t * Complex.I)) =
    ↑(b ^ 2 / (b ^ 2 + t ^ 2)) := by
  have hn : (b : ℂ) - ↑t * Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    exact hb.ne' this
  have hm : -(b : ℂ) - ↑t * Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    exact hb.ne' this
  have hd : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show b ^ 2 + t ^ 2 ≠ 0 by positivity)
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Taking the remaining Fourier transform gives precisely the xx entry
of the full-space gradient projection. Mathlib uses cycles per unit length. -/
theorem transform_poisson {k : ℝ} (hk : k ≠ 0) (η : ℝ) :
    transform (poisson k) η = ↑(xx k (2 * π * η)) := by
  let t := 2 * π * η
  let u : ℂ := ↑|k| - ↑t * Complex.I
  let v : ℂ := -↑|k| - ↑t * Complex.I
  let F (x : ℝ) := Complex.exp (↑(-2 * π * x * η) * Complex.I) • (poisson k x : ℂ)
  let c : ℂ := ↑|k| / 2
  have hu : 0 < u.re := by simp [u, abs_pos.mpr hk]
  have hv : v.re < 0 := by simp [v, abs_pos.mpr hk]
  have hl : EqOn F (fun x => c * Complex.exp (u * x)) (Iic 0) := by
    intro x hx
    simp only [F, poisson, abs_of_nonpos (mem_Iic.mp hx), c, u, t, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_ofNat, mul_left_comm (Complex.exp _) _ (Complex.exp _), ← Complex.exp_add]
    congr 2
    ring
  have hr : EqOn F (fun x => c * Complex.exp (v * x)) (Ioi 0) := by
    intro x hx
    simp only [F, poisson, abs_of_pos (mem_Ioi.mp hx), c, v, t, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_ofNat, mul_left_comm (Complex.exp _) _ (Complex.exp _), ← Complex.exp_add]
    congr 2
    ring
  have hi : IntegrableOn F (Iic 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Iic hu 0).const_mul c)
      hl.symm measurableSet_Iic
  have hj : IntegrableOn F (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Ioi hv 0).const_mul c)
      hr.symm measurableSet_Ioi
  rw [transform, Real.fourier_real_eq_integral_exp_smul,
    ← intervalIntegral.integral_Iic_add_Ioi hi hj, setIntegral_congr_fun measurableSet_Iic hl,
    setIntegral_congr_fun measurableSet_Ioi hr, integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Iic hu, integral_exp_mul_complex_Ioi hv]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  simpa only [xx, sq_abs] using frac (t := t) (abs_pos.mpr hk)


def power (f : ℝ → ℝ) (ξ : ℝ) := ‖transform f ξ‖ ^ 2

theorem power_L1 {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    Integrable (power f) := by
  have e : power f = pairing f f := by ext; simp [power, pairing]
  rw [e]
  exact pairing_integrable hi hf hi hf

theorem power_mass {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    (∫ ξ, power f ξ) = ∫ x, f x ^ 2 := by
  simpa only [power, pairing, real_inner_self_eq_norm_sq, ← sq] using pairing_mass hi hf hi hf

theorem slab_power {h : ℝ} (hh : 0 ≤ h) : (∫ η, power (slab h) η) = h := by
  rw [power_mass (slab_L1 h) (slab_L2 h)]
  simpa only [sq] using slab_mass hh

theorem xx_scale (ξ η : ℝ) : xx (2 * π * ξ) (2 * π * η) = xx ξ η := by
  rw [xx, xx, mul_pow, mul_pow (2 * π) η, ← mul_add, mul_div_mul_left _ _ (by positivity)]

/-- Projecting the slab indicator in the full Fourier plane and testing
against that indicator equals the integral of the Green response. -/
theorem xx_parseval {ξ : ℝ} (h : ℝ) (hξ : ξ ≠ 0) :
    (∫ η, xx ξ η * power (slab h) η) = ∫ z in Icc 0 h, response (2 * π * ξ) h z := by
  let k := 2 * π * ξ
  have hk : k ≠ 0 := by unfold k; positivity
  calc
    _ = ∫ η, pairing (slab h) (response k h) η := by
      apply integral_congr_ae
      filter_upwards with η
      rw [pairing, transform_response, transform_poisson hk, mul_comm (transform _ _),
        ← Complex.real_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, xx_scale]
      rfl
    _ = _ := by
      rw [pairing_mass (slab_L1 h) (slab_L2 h) (response_L1 k h) (response_L2 k h),
        ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Icc 0 h <;> simp [slab, hz, k]

/-- The thickness average in cycles per unit length. -/
theorem xx_average {ξ h : ℝ} (hξ : ξ ≠ 0) (hh : 0 < h) :
    (∫ η, xx ξ η * power (slab h) η) = h * Multiplier.demag ξ (2 * π * h) := by
  rw [xx_parseval h hξ, response_integral (by positivity) hh]
  simp only [Multiplier.demag, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring_nf


theorem xx_bounds (ξ η : ℝ) : 0 ≤ xx ξ η ∧ xx ξ η ≤ 1 := by
  unfold xx
  refine ⟨by positivity, ?_⟩
  by_cases h : ξ = 0
  · simp [h]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [sq_nonneg η])

theorem xx_integrable {w : ℝ → ℝ} (hw : Integrable w) (ξ : ℝ) :
    Integrable (fun η => xx ξ η * w η) := by
  have hm : Measurable (xx ξ) := by unfold xx; fun_prop
  refine hw.mono (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards with η
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (xx_bounds _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (xx_bounds _ _).2

/-- The normal entry is the complementary multiplier. In particular
the thin-film limit is one only after taking the limit. -/
theorem zz_average {ξ h : ℝ} (hξ : ξ ≠ 0) (hh : 0 < h) :
    (∫ η, xx η ξ * power (slab h) η) = h * (1 - Multiplier.demag ξ (2 * π * h)) := by
  have he (η : ℝ) : xx η ξ * power (slab h) η =
      power (slab h) η - xx ξ η * power (slab h) η := by
    rw [xx, xx, add_comm (η ^ 2)]
    have hn : ξ ^ 2 + η ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hi := power_L1 (slab_L1 h) (slab_L2 h)
  simp_rw [he]
  rw [integral_sub hi (xx_integrable hi ξ), slab_power hh.le, xx_average hξ hh]
  ring

/-- The off-diagonal multiplier is odd across the mid-plane in frequency.
Its integral vanishes for any uniform input and test. -/
theorem xz_average (ξ h : ℝ) :
    (∫ η, ξ * η / (ξ ^ 2 + η ^ 2) * power (slab h) η) = 0 := by
  let F (η : ℝ) := ξ * η / (ξ ^ 2 + η ^ 2) * power (slab h) η
  have he (η : ℝ) : F (-η) = -F η := by
    simp [F, power, transform_neg, mul_neg, neg_div, neg_mul]
  have hi := integral_neg_eq_self F volume
  simp_rw [he, integral_neg] at hi
  change (∫ η, F η) = 0
  linarith

end MicromagneticDynamicsLaw.FilmSharp
