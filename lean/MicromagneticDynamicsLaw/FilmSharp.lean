-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FilmSharpWall
public import MicromagneticDynamicsLaw.FilmSharpCylinder
public import MicromagneticDynamicsLaw.FilmSharpReal

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

open MicromagneticDynamicsLaw.FilmSharp.Geometry

/-! Theorem 1.2(b), uniform walls. Measurements use one lateral period L.
The zero y mode has physical coordinates (x,z) and Fourier coordinates (ξ,η).
The spin is real. The projection acts on the complexification of L². -/

/-- Signed Term I, including the material coefficient and lateral period. -/
def termI (G : Geometry) (φ : ℝ) {d : ℝ} (hd : 0 < d) (μ₀ Ms L h : ℝ) :=
  μ₀ * Ms ^ 2 * L * torque G (envelope_L1 hd) (envelope_L2 hd) φ h

/-- The actual transverse mass times the material coefficient. -/
def normalization (G : Geometry) (φ d μ₀ Ms L h : ℝ) :=
  μ₀ * Ms ^ 2 * L * h * ∫ x, 1 - ⟪easy G, wall G φ d x⟫ ^ 2

theorem normalization_eq (G : Geometry) (φ : ℝ) {d : ℝ} (hd : 0 < d) (μ₀ Ms L h : ℝ) :
    normalization G φ d μ₀ Ms L h = μ₀ * Ms ^ 2 * L * h * (2 * d) := by
  rw [normalization, wall_width G φ hd]

theorem termI_bound (G : Geometry) (φ : ℝ) {d μ₀ Ms L h : ℝ}
    (hd : 0 < d) (hμ : 0 < μ₀) (hL : 0 < L) (hh : 0 < h) :
    |termI G φ hd μ₀ Ms L h| ≤ normalization G φ d μ₀ Ms L h / 2 := by
  rw [termI, abs_mul, abs_of_nonneg (by positivity : 0 ≤ μ₀ * Ms ^ 2 * L),
    normalization_eq G φ hd]
  have he := torque_bound G (envelope_L1 hd) (envelope_L2 hd) φ hh
  rw [envelope_mass_eq hd] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ μ₀ * Ms ^ 2 * L)).trans_eq (by ring)

theorem termI_ratio (G : Geometry) (φ : ℝ) {d μ₀ Ms L h : ℝ}
    (hd : 0 < d) (hμ : 0 < μ₀) (hM : 0 < Ms) (hL : 0 < L) (hh : 0 < h) :
    |termI G φ hd μ₀ Ms L h| / normalization G φ d μ₀ Ms L h =
    |ratio G (envelope_L1 hd) (envelope_L2 hd) φ h| := by
  rw [termI, normalization_eq G φ hd, ratio, envelope_mass_eq hd, abs_div,
    abs_of_pos (by positivity : 0 < h * (2 * d)), abs_mul,
    abs_of_pos (by positivity : 0 < μ₀ * Ms ^ 2 * L)]
  field_simp

/-- Thick PMA slabs. The ratio tends to one half even when both length
scales vary, provided the aspect ratio diverges. -/
theorem pma_thick {ι : Type*} {l : Filter ι} {d h : ι → ℝ} {μ₀ Ms L : ℝ}
    (hμ : 0 < μ₀) (hM : 0 < Ms) (hL : 0 < L)
    (hd : ∀ i, 0 < d i) (hh : ∀ᶠ i in l, 0 < h i)
    (hr : Tendsto (fun i => h i / d i) l atTop) :
    Tendsto (fun i => |termI pma (π / 4) (hd i) μ₀ Ms L (h i)| /
      normalization pma (π / 4) (d i) μ₀ Ms L (h i)) l (𝓝 (1 / 2)) :=
  (wall_half pma hd hh hr).congr'
    (hh.mono fun i hi => (termI_ratio _ _ (hd i) hμ hM hL hi).symm)

/-- Thin in-plane easy-axis films. The limit uses the normal demagnetizing
entry minus the longitudinal one, with both entries at finite thickness. -/
theorem inPlane_thin {ι : Type*} {l : Filter ι} {d h : ι → ℝ} {μ₀ Ms L : ℝ}
    (hμ : 0 < μ₀) (hM : 0 < Ms) (hL : 0 < L)
    (hd : ∀ i, 0 < d i) (hh : ∀ᶠ i in l, 0 < h i)
    (hr : Tendsto (fun i => h i / d i) l (𝓝[>] 0)) :
    Tendsto (fun i => |termI inPlane (π / 4) (hd i) μ₀ Ms L (h i)| /
      normalization inPlane (π / 4) (d i) μ₀ Ms L (h i)) l (𝓝 (1 / 2)) :=
  (wall_half inPlane hd hh hr).congr'
    (hh.mono fun i hi => (termI_ratio _ _ (hd i) hμ hM hL hi).symm)

/-- Schryer–Walker velocity scale for fixed width. The spin density
is Ms/γe and γ₀ = μ₀ γe. This is a torque capacity. -/
theorem walker_scale {d μ₀ Ms L γe : ℝ}
    (hd : 0 < d) (hμ : 0 < μ₀) (hM : 0 < Ms) (hL : 0 < L) (hγ : 0 < γe) :
    Tendsto (fun h => |termI pma (π / 4) hd μ₀ Ms L h| / (2 * (L * h) * (Ms / γe)))
      atTop (𝓝 (μ₀ * γe * Ms * d / 2)) := by
  have hm : 0 < mass (envelope d) := by rw [envelope_mass_eq hd]; positivity
  have ht := (ratio_limit pma (envelope_L1 hd) (envelope_L2 hd) hm.ne' (π / 4)).abs
  rw [angle_eq, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
  rw [show μ₀ * γe * Ms * d / 2 = 1 / 2 * (μ₀ * γe * Ms * d) by ring]
  refine (ht.mul_const _).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  rw [← termI_ratio pma (π / 4) hd hμ hM hL hh, normalization_eq pma _ hd]
  field_simp


/-- This is the literal exterior L² gradient-projection pairing on a periodic cell.
The two fields are the zero extensions of the spin generator and the transverse part
by layer_generator and layer_transverse. The solution is real by maxwell_real. -/
theorem termI_periodic (G : Geometry) (φ : ℝ) {d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    (μ₀ Ms h : ℝ) :
    termI G φ hd μ₀ Ms L h = μ₀ * Ms ^ 2 *
      inner ℝ (constantY L (field h (envelope_L1 hd) (envelope_L2 hd) (rotation G φ)))
        ((periodicGradients L).starProjection
          (constantY L (field h (envelope_L1 hd) (envelope_L2 hd) (transverse G φ)))) := by
  rw [periodic_pair hL, termI, torque, mul_assoc (μ₀ * Ms ^ 2)]

/-- Three-dimensional transverse mass. The z indicator vanishes off the film. -/
theorem normalization_periodic (G : Geometry) (φ d μ₀ Ms : ℝ) {L h : ℝ}
    (hL : 0 < L) (hh : 0 < h) :
    normalization G φ d μ₀ Ms L h = μ₀ * Ms ^ 2 *
      ∫ p, (1 - ⟪easy G, wall G φ d p.2.re⟫ ^ 2) * slab h p.2.im ∂exterior L := by
  have he : (∫ z, slab h z) = h := by
    rw [slab, integral_indicator measurableSet_Icc, setIntegral_const]
    simp [Real.volume_real_Icc_of_le hh.le]
  rw [normalization, integral_fun_snd (fun p : ℂ =>
    (1 - ⟪easy G, wall G φ d p.re⟫ ^ 2) * slab h p.im), cell_length hL, smul_eq_mul,
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  change _ = μ₀ * Ms ^ 2 * (L * ∫ q : ℝ × ℝ,
    (1 - ⟪easy G, wall G φ d q.1⟫ ^ 2) * slab h q.2 ∂volume.prod volume)
  rw [integral_prod_mul (fun x => 1 - ⟪easy G, wall G φ d x⟫ ^ 2) (slab h), he]
  ring


/-- Thickness-averaged longitudinal factor. At k = 0 the volume source
is zero and the quotient is replaced by its physical limiting value. -/
def Nxx (k h : ℝ) := if k = 0 then 0 else 1 - (1 - exp (-(|k| * h))) / (|k| * h)

theorem averaged_multiplier (k : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ z in Icc 0 h, response k h z) / h = Nxx k h := by
  by_cases hk : k = 0
  · simp [hk, Nxx, response_zero]
  rw [response_integral hk hh, mul_div_cancel_left₀ _ hh.ne', Nxx, ite_eq_right hk]
  rfl

/-- Agreement with the Fourier projection, including the zero angular frequency. -/
theorem averaged_symbol (ξ : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ η, xx ξ η * power (slab h) η) / h = Nxx (2 * π * ξ) h := by
  by_cases hξ : ξ = 0
  · simp [hξ, xx, Nxx]
  rw [xx_parseval h hξ, averaged_multiplier _ hh]

/-- The physical weak equations determine the torque, without a separate
uniqueness assumption. The exterior solution exists for every such input. -/
theorem termI_from_maxwell (G : Geometry) (φ : ℝ) {d : ℝ} (hd : 0 < d)
    (μ₀ Ms L h : ℝ) (v : Fields)
    (hv : WeakMaxwell (field h (envelope_L1 hd) (envelope_L2 hd) (transverse G φ)) v) :
    termI G φ hd μ₀ Ms L h =
      μ₀ * Ms ^ 2 * L * inner ℝ (field h (envelope_L1 hd) (envelope_L2 hd) (rotation G φ)) v := by
  rw [(weakMaxwell_iff _ _).mp hv]
  rfl


/-- Classical regularity and localization in the noncompact variable.
For any C¹ reference with constant tails, the relative spin and its
derivative are in L¹ and L². The two other derivatives in the film vanish
by construction, since the spin depends only on x. -/
theorem relative_wall (G : Geometry) (φ : ℝ) {d R : ℝ} (hd : 0 < d) (hR : 0 ≤ R)
    {r : ℝ → SpinVec} (hr : ContDiff ℝ 1 r) (hu : ∀ x, ‖r x‖ = 1)
    (hl : ∀ x, x < -R → r x = easy G) (ht : ∀ x, R < x → r x = -easy G) :
    ContDiff ℝ 1 (wall G φ d - r) ∧
    Integrable (wall G φ d - r) ∧ MemLp (wall G φ d - r) 2 ∧
    Integrable (deriv (wall G φ d - r)) ∧ MemLp (deriv (wall G φ d - r)) 2 := by
  have hw : ContDiff ℝ 1 (wall G φ d) := by
    unfold wall axial envelope sech
    simp_rw [tanh_eq_sinh_div_cosh]
    fun_prop (disch := intro x; exact (cosh_pos _).ne')
  have hc : HasCompactSupport (deriv r) := by
    refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (K := Icc (-R) R) ?_
    intro x hx
    change deriv r x ≠ 0 at hx
    by_contra hn
    apply hx
    rcases lt_or_ge x (-R) with h | h
    · have he : r =ᶠ[𝓝 x] fun _ => easy G :=
        (gt_mem_nhds h).mono fun t ht' => hl t ht'
      rw [he.deriv_eq, deriv_const']
    · have he : r =ᶠ[𝓝 x] fun _ => -easy G :=
        (lt_mem_nhds (show R < x from lt_of_not_ge fun e => hn ⟨h,e⟩)).mono
          fun t ht' => ht t ht'
      rw [he.deriv_eq, deriv_const']
  have he : deriv (wall G φ d - r) = deriv (wall G φ d) - deriv r := by
    funext x
    exact ((hw.differentiable one_ne_zero x).hasDerivAt.sub
      (hr.differentiable one_ne_zero x).hasDerivAt).deriv
  obtain ⟨h₁, h₂⟩ := localized G φ hd hr.continuous hu hl ht hR
  obtain ⟨i₁, i₂⟩ := derivative_mem G φ hd
  have hcont := hr.continuous_deriv le_rfl
  rw [he]
  exact ⟨hw.sub hr, h₁, h₂, i₁.sub (hcont.integrable_of_hasCompactSupport hc),
    i₂.sub (hcont.memLp_of_hasCompactSupport hc)⟩

end MicromagneticDynamicsLaw.FilmSharp
