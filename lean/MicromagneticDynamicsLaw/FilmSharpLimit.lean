-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FilmSharpTorque

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

open MicromagneticDynamicsLaw.FilmSharp.Geometry

theorem longitudinal_limits {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    Tendsto (longitudinalMass f) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (longitudinalMass f) atTop (𝓝 (mass f)) := by
  obtain ⟨h₀, h₁⟩ := Multiplier.film_limits _ (power_L1 hi hf)
  rw [power_mass hi hf] at h₁
  have hm : Tendsto (fun h : ℝ => 2 * π * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun h : ℝ => 2 * π * h) (𝓝 0) (𝓝 (2 * π * 0)) :=
        (continuous_const.mul continuous_id).tendsto _
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos (by positivity) hh
  exact ⟨h₀.comp hm, h₁.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π))⟩

/-- At either sharp end the contrast tends to the whole transverse mass. -/
def sharpEnd : Geometry → Filter ℝ
  | pma => atTop
  | inPlane => 𝓝[>] 0

theorem sharpEnd_pos (G : Geometry) : ∀ᶠ h in sharpEnd G, 0 < h := by
  cases G
  · exact eventually_gt_atTop 0
  · exact self_mem_nhdsWithin

theorem contrast_limit (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    Tendsto (contrast G f) (sharpEnd G) (𝓝 (mass f)) := by
  obtain ⟨h₀, h₁⟩ := longitudinal_limits hi hf
  cases G
  · exact h₁
  · change Tendsto (fun h => mass f - 2 * longitudinalMass f h) (𝓝[>] 0) _
    simpa only [mul_zero, sub_zero] using (h₀.const_mul 2).const_sub (mass f)

/-- Signed sharpness for all nonzero real L¹ ∩ L² envelopes at fixed width. -/
theorem ratio_limit (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (hm : mass f ≠ 0) (φ : ℝ) :
    Tendsto (ratio G hi hf φ) (sharpEnd G) (𝓝 (-(sin φ * cos φ))) := by
  have ht := ((contrast_limit G hi hf).const_mul (-(sin φ * cos φ))).div_const (mass f)
  rw [mul_div_cancel_right₀ _ hm] at ht
  exact ht.congr' ((sharpEnd_pos G).mono fun h hh => (ratio_formula G hi hf φ hh).symm)

/-- Dilation acts on thickness by h ↦ h/d. -/
theorem longitudinal_dilate (f : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (h : ℝ) :
    longitudinalMass (fun x => f (x / d)) h = d * longitudinalMass f (h / d) := by
  let F (ξ : ℝ) := Multiplier.demag ξ (2 * π * (h / d)) * power f ξ
  have he : longitudinalMass (fun x => f (x / d)) h = d ^ 2 * ∫ ξ, F (d * ξ) := by
    rw [longitudinalMass, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    have hs : |d * ξ| * (2 * π * (h / d)) = |ξ| * (2 * π * h) := by
      rw [abs_mul, abs_of_pos hd]
      field_simp
    simp only [F, Multiplier.demag, hs, power, transform_dilate f hd, norm_smul,
      Real.norm_eq_abs, abs_of_pos hd]
    ring
  rw [he, Measure.integral_comp_mul_left F, abs_inv, abs_of_pos hd, smul_eq_mul]
  change _ = d * ∫ ξ, F ξ
  field_simp

theorem sech_L1 : Integrable sech := by
  convert envelope_L1 (d := 1) one_pos using 1
  ext x
  simp [envelope]

theorem sech_L2 : MemLp sech 2 := by
  convert envelope_L2 (d := 1) one_pos using 1
  ext x
  simp [envelope]

theorem envelope_mass_eq {d : ℝ} (hd : 0 < d) : mass (envelope d) = 2 * d :=
  envelope_sq_mass hd

theorem contrast_envelope (G : Geometry) {d : ℝ} (hd : 0 < d) (h : ℝ) :
    contrast G (envelope d) h = d * contrast G sech (h / d) := by
  have hl : longitudinalMass (envelope d) h = d * longitudinalMass sech (h / d) :=
    longitudinal_dilate sech hd h
  cases G
  · exact hl
  · rw [contrast, contrast, hl, envelope_mass_eq hd, mass, sech_sq_mass]
    ring


/-- The physical torque ratio for the sech wall depends only on aspect ratio. -/
theorem ratio_envelope (G : Geometry) (φ : ℝ) {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    ratio G (envelope_L1 hd) (envelope_L2 hd) φ h =
      ratio G sech_L1 sech_L2 φ (h / d) := by
  rw [ratio_formula _ _ _ _ hh, ratio_formula _ _ _ _ (div_pos hh hd),
    contrast_envelope G hd, envelope_mass_eq hd, mass, sech_sq_mass]
  field_simp

/-- The aspect-ratio limit allows the width and the thickness to vary
simultaneously. The sign is that of the prescribed rotation generator. -/
theorem wall_limit (G : Geometry) (φ : ℝ) {ι : Type*} {l : Filter ι}
    {d h : ι → ℝ} (hd : ∀ i, 0 < d i) (hh : ∀ᶠ i in l, 0 < h i)
    (hr : Tendsto (fun i => h i / d i) l (sharpEnd G)) :
    Tendsto (fun i => ratio G (envelope_L1 (hd i)) (envelope_L2 (hd i)) φ (h i))
      l (𝓝 (-(sin φ * cos φ))) := by
  have hm : mass sech ≠ 0 := by rw [mass, sech_sq_mass]; norm_num
  exact ((ratio_limit G sech_L1 sech_L2 hm φ).comp hr).congr'
    (hh.mono fun i hi => (ratio_envelope G φ (hd i) hi).symm)

theorem wall_half (G : Geometry) {ι : Type*} {l : Filter ι}
    {d h : ι → ℝ} (hd : ∀ i, 0 < d i) (hh : ∀ᶠ i in l, 0 < h i)
    (hr : Tendsto (fun i => h i / d i) l (sharpEnd G)) :
    Tendsto (fun i => |ratio G (envelope_L1 (hd i)) (envelope_L2 (hd i)) (π / 4) (h i)|)
      l (𝓝 (1 / 2)) := by
  have ht := (wall_limit G (π / 4) hd hh hr).abs
  rwa [angle_eq, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht

/-- No strictly smaller constant works, even if the width is fixed
and the azimuth is fixed to π/4. -/
theorem sharp_constant (G : Geometry) {d : ℝ} (hd : 0 < d) :
    IsLUB {r : ℝ | ∃ h : ℝ, 0 < h ∧
      r = |ratio G (envelope_L1 hd) (envelope_L2 hd) (π / 4) h|} (1 / 2) := by
  have hm : 0 < mass (envelope d) := by rw [envelope_mass_eq hd]; positivity
  constructor
  · rintro r ⟨h, hh, rfl⟩
    rw [ratio, abs_div, abs_of_pos (mul_pos hh hm), div_le_iff₀ (mul_pos hh hm)]
    exact (torque_bound G _ _ _ hh).trans_eq (by ring)
  intro r hr
  have : (sharpEnd G).NeBot := by cases G <;> simp only [sharpEnd] <;> infer_instance
  have ht := (ratio_limit G (envelope_L1 hd) (envelope_L2 hd) hm.ne' (π / 4)).abs
  rw [angle_eq, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
  exact le_of_tendsto ht ((sharpEnd_pos G).mono fun h hh => hr ⟨h, hh, rfl⟩)

end MicromagneticDynamicsLaw.FilmSharp
