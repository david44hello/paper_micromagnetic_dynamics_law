-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FilmSharpLimit
public import MicromagneticDynamicsLaw.Vectors

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

open MicromagneticDynamicsLaw.FilmSharp.Geometry

abbrev SpinVec := MicromagneticDynamicsLaw.Vec

def easy : Geometry → SpinVec
  | pma => !₂[0, 0, 1]
  | inPlane => !₂[0, 1, 0]

def meridian : Geometry → ℝ → SpinVec
  | pma, φ => !₂[cos φ, sin φ, 0]
  | inPlane, φ => !₂[cos φ, 0, sin φ]

def axial (d x : ℝ) := -tanh (x / d)

/-- Real magnetization, independent of y and z in the film. -/
def wall (G : Geometry) (φ d x : ℝ) : SpinVec :=
  envelope d x • meridian G φ + axial d x • easy G

theorem easy_unit (G : Geometry) : ‖easy G‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  cases G <;> simp [easy, Fin.sum_univ_succ]

theorem meridian_unit (G : Geometry) (φ : ℝ) : ‖meridian G φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  cases G <;> simp [meridian, Fin.sum_univ_succ]

theorem easy_orthogonal (G : Geometry) (φ : ℝ) : ⟪easy G, meridian G φ⟫ = 0 := by
  cases G <;> simp [easy, meridian, PiLp.inner_apply, Fin.sum_univ_succ]

theorem wall_axial (G : Geometry) (φ d x : ℝ) : ⟪easy G, wall G φ d x⟫ = axial d x := by
  rw [wall, inner_add_right, real_inner_smul_right, easy_orthogonal, real_inner_smul_right,
    real_inner_self_eq_norm_sq, easy_unit]
  ring

theorem wall_unit (G : Geometry) (φ d x : ℝ) : ‖wall G φ d x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, wall, norm_add_sq_real, norm_smul, norm_smul,
    meridian_unit, easy_unit, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
    easy_orthogonal, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
    envelope, sech_sq, axial]
  ring

theorem width_density (G : Geometry) (φ d x : ℝ) :
    1 - ⟪easy G, wall G φ d x⟫ ^ 2 = envelope d x ^ 2 := by
  rw [wall_axial, axial, neg_sq, envelope, sech_sq]

theorem wall_width (G : Geometry) (φ : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ x, 1 - ⟪easy G, wall G φ d x⟫ ^ 2) = 2 * d := by
  simp_rw [width_density]
  exact envelope_sq_mass hd

/-- Complexification of a real spin vector. -/
def embed (m : SpinVec) := direction (m 0) (m 1) (m 2)

theorem embed_meridian (G : Geometry) (φ : ℝ) :
    embed (meridian G φ) = transverse G φ := by
  cases G <;> rfl

theorem embed_rotated (G : Geometry) (φ : ℝ) :
    embed (J (easy G) (meridian G φ)) = rotation G φ := by
  cases G <;> simp [embed, J, easy, meridian, rotation, crossProduct, direction]

theorem embed_smul (r : ℝ) (v : SpinVec) :
    embed (r • v) = (r : ℂ) • embed v := by
  ext i
  fin_cases i <;> simp [embed, direction]

def extend (h : ℝ) (u : ℝ → SpinVec) (p : ℂ) : Vec :=
  (slab h p.im : ℂ) • embed (u p.re)

theorem layer_transverse (G : Geometry) (φ d h : ℝ) :
    extend h (fun x => tangent (easy G) (wall G φ d x)) =
      layer h (envelope d) (transverse G φ) := by
  funext p
  rw [extend, tangent, wall_axial, wall, add_sub_cancel_right, embed_smul,
    embed_meridian, smul_smul, mul_comm, layer]

theorem layer_generator (G : Geometry) (φ d h : ℝ) :
    extend h (fun x => J (easy G) (wall G φ d x)) =
      layer h (envelope d) (rotation G φ) := by
  have hz : J (easy G) (easy G) = 0 := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    change WithLp.ofLp (J _ _) = WithLp.ofLp (0 : SpinVec)
    rw [J_apply, cross_self]
    rfl
  funext p
  simp only [extend, wall, map_add, map_smul, hz, smul_zero, add_zero, embed_smul,
    embed_rotated, smul_smul, layer]
  rw [mul_comm]


theorem sech_decay : Tendsto sech atTop (𝓝 0) := by
  have ht := ((tanh_top.pow 2).const_sub (1 : ℝ)).sqrt
  rw [one_pow, sub_self, Real.sqrt_zero] at ht
  exact ht.congr' (Eventually.of_forall fun x => by
    rw [← sech_sq, Real.sqrt_sq (sech_pos x).le])

theorem wall_ends (G : Geometry) (φ : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (wall G φ d) atBot (𝓝 (easy G)) ∧
    Tendsto (wall G φ d) atTop (𝓝 (-easy G)) := by
  have hx : Tendsto (fun x : ℝ => x / d) atTop atTop := by
    simpa only [id_eq, div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hd)
  have ht := tanh_top.comp hx
  have hs := sech_decay.comp hx
  unfold wall
  constructor
  · have hh := ((hs.comp tendsto_neg_atBot_atTop).smul
        (tendsto_const_nhds (x := meridian G φ))).add
        ((ht.comp tendsto_neg_atBot_atTop).smul (tendsto_const_nhds (x := easy G)))
    simpa [Function.comp_def, envelope, axial, neg_div, sech] using hh
  · have hh := (hs.smul (tendsto_const_nhds (x := meridian G φ))).add
        (ht.neg.smul (tendsto_const_nhds (x := easy G)))
    simpa [Function.comp_def, envelope, axial] using hh

theorem envelope_deriv (d x : ℝ) :
    HasDerivAt (envelope d) (-(tanh (x / d)) * (envelope d x / d)) x := by
  unfold envelope sech
  convert (((hasDerivAt_id' x).div_const d).cosh.inv (cosh_pos _).ne') using 1
  rw [tanh_eq_sinh_div_cosh]
  ring

theorem spin_deriv (G : Geometry) (φ d x : ℝ) :
    HasDerivAt (wall G φ d)
      ((-(tanh (x / d)) * (envelope d x / d)) • meridian G φ +
        (-charge d x) • easy G) x :=
  ((envelope_deriv d x).smul_const _).add ((wall_derivative d x).smul_const _)

theorem derivative_norm (G : Geometry) (φ : ℝ) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ‖deriv (wall G φ d) x‖ = envelope d x / d := by
  have hp : 0 < envelope d x := sech_pos _
  rw [← sq_eq_sq₀ (norm_nonneg _) (div_pos hp hd).le, (spin_deriv G φ d x).deriv,
    norm_add_sq_real, norm_smul, norm_smul, meridian_unit, easy_unit,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm, easy_orthogonal,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    mul_pow, neg_sq, neg_sq, charge, envelope]
  simp only [div_pow, sech_sq]
  ring

theorem derivative_mem (G : Geometry) (φ : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (deriv (wall G φ d)) ∧ MemLp (deriv (wall G φ d)) 2 := by
  have hm : Continuous (deriv (wall G φ d)) := by
    rw [show deriv (wall G φ d) = _ from funext fun x => (spin_deriv G φ d x).deriv]
    unfold envelope charge sech
    simp_rw [tanh_eq_sinh_div_cosh]
    fun_prop (disch := intro x; exact (cosh_pos _).ne')
  have hb : ∀ᵐ x, ‖deriv (wall G φ d) x‖ ≤ ‖envelope d x / d‖ :=
    Eventually.of_forall fun x => (derivative_norm G φ hd x).le.trans (le_abs_self _)
  have h₂ : MemLp (fun x => envelope d x / d) 2 := by
    simp only [div_eq_mul_inv]
    exact (envelope_L2 hd).mul_const _
  exact ⟨((envelope_L1 hd).div_const d).mono hm.aestronglyMeasurable hb,
    h₂.of_le hm.aestronglyMeasurable hb⟩


/-- The wall differs in L¹ and L² from any continuous unit reference
that agrees with the two end states outside a bounded interval. -/
theorem localized (G : Geometry) (φ : ℝ) {d L : ℝ} (hd : 0 < d)
    {r : ℝ → SpinVec} (hr : Continuous r) (hu : ∀ x, ‖r x‖ = 1)
    (hl : ∀ x, x < -L → r x = easy G) (ht : ∀ x, L < x → r x = -easy G)
    (hL : 0 ≤ L) :
    Integrable (wall G φ d - r) ∧ MemLp (wall G φ d - r) 2 := by
  let b := (Icc (-L) L).indicator (fun _ => (2 : ℝ))
  have ib : Integrable b := (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator
    measurableSet_Icc
  have lb : MemLp b 2 :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 2 (.inr measure_Icc_lt_top.ne)
  have hm : Continuous (wall G φ d - r) :=
    (show Continuous (wall G φ d) from continuous_iff_continuousAt.mpr fun x =>
      (spin_deriv G φ d x).continuousAt).sub hr
  have hb : ∀ᵐ x, ‖(wall G φ d - r) x‖ ≤ ‖(b + fun x => 2 * envelope d x) x‖ := by
    filter_upwards with x
    rw [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have he : 0 < envelope d x := sech_pos _
    by_cases hx : x ∈ Icc (-L) L
    · rw [show b x = 2 from indicator_of_mem hx _]
      exact (norm_sub_le _ _).trans (by rw [wall_unit, hu]; linarith)
    rw [show b x = 0 from indicator_of_notMem hx _, zero_add]
    have hs : envelope d x ^ 2 = 1 - tanh (x / d) ^ 2 := sech_sq _
    have ha : tanh (x / d) ^ 2 ≤ 1 := by nlinarith
    have hb' : |tanh (x / d)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sub_sq_real, wall_unit, hu,
      real_inner_comm]
    rcases lt_or_ge x (-L) with h | h
    · have hn : tanh (x / d) ≤ 0 := by
        rw [tanh_eq_sinh_div_cosh]
        exact div_nonpos_of_nonpos_of_nonneg
          (sinh_nonpos_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
          (cosh_pos _).le
      rw [hl _ h, wall_axial, axial]
      nlinarith [(abs_le.mp hb').1]
    · have hp : 0 ≤ tanh (x / d) := by
        rw [tanh_eq_sinh_div_cosh]
        exact div_nonneg (sinh_nonneg_iff.mpr
          (div_nonneg (hL.trans (lt_of_not_ge fun e => hx ⟨h, e⟩).le) hd.le)) (cosh_pos _).le
      rw [ht _ (lt_of_not_ge fun e => hx ⟨h, e⟩), inner_neg_left, wall_axial, axial]
      nlinarith [(abs_le.mp hb').2]
  exact ⟨(ib.add ((envelope_L1 hd).const_mul 2)).mono hm.aestronglyMeasurable hb,
    (lb.add ((envelope_L2 hd).const_mul 2)).of_le hm.aestronglyMeasurable hb⟩

end MicromagneticDynamicsLaw.FilmSharp
