-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FilmSharpSlab

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

theorem xz_integrable {w : ℝ → ℝ} (hw : Integrable w) (ξ : ℝ) :
    Integrable (fun η => ξ * η / (ξ ^ 2 + η ^ 2) * w η) := by
  have hm : Measurable (fun η => ξ * η / (ξ ^ 2 + η ^ 2)) := by fun_prop
  refine hw.mono (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards with η
  rw [norm_mul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ ξ ^ 2 + η ^ 2)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  by_cases h : ξ = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity), one_mul, abs_le]
  constructor <;> nlinarith [sq_nonneg (ξ + η), sq_nonneg (ξ - η)]

/-- The full averaged tensor in a uniform layer is diagonal, with entries
Nxx, 0, 1-Nxx. This formula already includes the thickness of the layer. -/
theorem entry_average (a b c d e g : ℝ) {ξ h : ℝ} (hξ : ξ ≠ 0) (hh : 0 < h) :
    (∫ η, entry (direction a b c) (direction d e g) ξ η * power (slab h) η) =
      h * (c*g + (a*d - c*g) * Multiplier.demag ξ (2 * π * h)) := by
  let W := power (slab h)
  have he (η : ℝ) :
      entry (direction a b c) (direction d e g) ξ η * power (slab h) η =
      c*g * W η + (a*d - c*g) * (xx ξ η * W η) +
      (a*g + c*d) * (ξ * η / (ξ ^ 2 + η ^ 2) * W η) := by
    rw [entry_formula, xx]
    have hn : ξ ^ 2 + η ^ 2 ≠ 0 := by positivity
    unfold W
    field_simp
    ring
  have hi : Integrable W := power_L1 (slab_L1 h) (slab_L2 h)
  have i₁ := hi.const_mul (c*g)
  have i₂ := (xx_integrable hi ξ).const_mul (a*d - c*g)
  have i₃ := (xz_integrable hi ξ).const_mul (a*g + c*d)
  simp_rw [he]
  erw [integral_add (i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
    integral_const_mul, integral_const_mul]
  unfold W
  rw [slab_power hh.le, xx_average hξ hh, xz_average]
  ring

/-- Per unit thickness and unit length in the invariant direction. -/
def longitudinalMass (f : ℝ → ℝ) (h : ℝ) :=
  ∫ ξ, Multiplier.demag ξ (2 * π * h) * power f ξ

def mass (f : ℝ → ℝ) := ∫ x, f x ^ 2

theorem demag_bounds {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    0 ≤ Multiplier.demag ξ (2 * π * h) ∧ Multiplier.demag ξ (2 * π * h) ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [hξ, Multiplier.demag]
  have hi := power_L1 (slab_L1 h) (slab_L2 h)
  have hl : 0 ≤ ∫ η, xx ξ η * power (slab h) η :=
    integral_nonneg fun η => mul_nonneg (xx_bounds _ _).1 (sq_nonneg _)
  have hu := integral_mono (xx_integrable hi ξ) hi (fun η =>
    mul_le_of_le_one_left (sq_nonneg _) (xx_bounds _ _).2)
  rw [xx_average hξ hh] at hl hu
  rw [slab_power hh.le] at hu
  exact ⟨nonneg_of_mul_nonneg_right hl hh, le_of_mul_le_mul_left (by rwa [mul_one]) hh⟩

theorem demag_integrable {h : ℝ} (hh : 0 < h) {w : ℝ → ℝ} (hw : Integrable w) :
    Integrable (fun ξ => Multiplier.demag ξ (2 * π * h) * w ξ) := by
  have hm : Measurable (fun ξ => Multiplier.demag ξ (2 * π * h)) := by
    unfold Multiplier.demag
    fun_prop
  refine hw.mono (hm.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (demag_bounds hh _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (demag_bounds hh _).2

theorem field_pair {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (a b c d e g : ℝ) :
    inner ℝ (field h hi hf (direction a b c))
      (maxwell (field h hi hf (direction d e g))) =
      h * (c*g * mass f + (a*d - c*g) * longitudinalMass f h) := by
  rw [layer_pair, mass, ← power_mass hi hf, longitudinalMass]
  have hw := power_L1 hi hf
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hw.const_mul _)
    ((demag_integrable hh hw).const_mul _), ← integral_const_mul]
  apply integral_congr_ae
  have hn : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with ξ hξ
  rw [entry_average _ _ _ _ _ _ hξ hh]
  ring


inductive Geometry
  | pma
  | inPlane

open MicromagneticDynamicsLaw.FilmSharp.Geometry

/-- The transverse spin direction in x,y,z order. -/
def transverse : Geometry → ℝ → Vec
  | pma, φ => direction (cos φ) (sin φ) 0
  | inPlane, φ => direction (cos φ) 0 (sin φ)

/-- Right-handed cross product of the easy axis with the transverse spin.
The in-plane parameter increases towards +z, so the y generator has
the opposite orientation to differentiation in that parameter. -/
def rotation : Geometry → ℝ → Vec
  | pma, φ => direction (-sin φ) (cos φ) 0
  | inPlane, φ => direction (sin φ) 0 (-cos φ)

/-- Signed Term I divided by the material constant μ₀ Mₛ² and lateral period.
The field and its rotation are physical zero extensions. -/
def torque (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) (φ h : ℝ) :=
  inner ℝ (field h hi hf (rotation G φ)) (maxwell (field h hi hf (transverse G φ)))

def contrast (G : Geometry) (f : ℝ → ℝ) (h : ℝ) :=
  match G with
  | pma => longitudinalMass f h
  | inPlane => mass f - 2 * longitudinalMass f h

theorem torque_formula (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (φ : ℝ) {h : ℝ} (hh : 0 < h) :
    torque G hi hf φ h = -(sin φ * cos φ) * h * contrast G f h := by
  cases G <;> simp only [torque, rotation, transverse, field_pair hh, contrast] <;> ring

theorem angle_bound (φ : ℝ) : |sin φ * cos φ| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (sin φ + cos φ),
    sq_nonneg (sin φ - cos φ)]

theorem angle_eq : sin (π / 4) * cos (π / 4) = 1 / 2 := by
  rw [sin_pi_div_four, cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Exact finite-thickness angular extremum, including the case of zero contrast. -/
theorem torque_extremum (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    {h : ℝ} (hh : 0 < h) :
    IsGreatest (Set.range (fun φ => |torque G hi hf φ h|)) (h * |contrast G f h| / 2) := by
  constructor
  · refine ⟨π / 4, ?_⟩
    dsimp only
    rw [torque_formula _ _ _ _ hh, angle_eq, abs_mul, abs_mul, abs_neg,
      abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  rintro _ ⟨φ, rfl⟩
  dsimp only
  rw [torque_formula _ _ _ _ hh, abs_mul, abs_mul, abs_neg, abs_of_pos hh]
  calc
    _ ≤ 1 / 2 * h * |contrast G f h| := by gcongr; exact angle_bound φ
    _ = _ := by ring


theorem longitudinal_bounds {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    {h : ℝ} (hh : 0 < h) :
    0 ≤ longitudinalMass f h ∧ longitudinalMass f h ≤ mass f := by
  rw [longitudinalMass, mass, ← power_mass hi hf]
  have hw := power_L1 hi hf
  exact ⟨integral_nonneg fun ξ => mul_nonneg (demag_bounds hh _).1 (sq_nonneg _),
    integral_mono (demag_integrable hh hw) hw fun ξ =>
      mul_le_of_le_one_left (sq_nonneg _) (demag_bounds hh _).2⟩

theorem torque_bound (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (φ : ℝ) {h : ℝ} (hh : 0 < h) :
    |torque G hi hf φ h| ≤ h * mass f / 2 := by
  have h₁ : |contrast G f h| ≤ mass f := by
    obtain ⟨hl, hu⟩ := longitudinal_bounds hi hf hh
    cases G <;> rw [contrast, abs_le] <;> constructor <;> linarith
  exact ((torque_extremum G hi hf hh).2 ⟨φ, rfl⟩).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hh.le) (by norm_num))

/-- Ratio to the transverse mass in the slab, including its thickness. -/
def ratio (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) (φ h : ℝ) :=
  torque G hi hf φ h / (h * mass f)

theorem ratio_formula (G : Geometry) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (φ : ℝ) {h : ℝ} (hh : 0 < h) :
    ratio G hi hf φ h = -(sin φ * cos φ) * contrast G f h / mass f := by
  rw [ratio, torque_formula _ _ _ _ hh, mul_comm _ h, mul_assoc,
    mul_div_mul_left _ _ hh.ne']

end MicromagneticDynamicsLaw.FilmSharp
