-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FilmSharpMaxwell
public import MicromagneticDynamicsLaw.FilmSharpSymbol

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace
open MicromagneticDynamicsLaw.Fourier

open scoped ComplexConjugate

/-- The physical field f(x) v inside the film, extended by zero.
Coordinates on the real plane are x = re p and z = im p. -/
def layer (h : ℝ) (f : ℝ → ℝ) (v : Vec) (p : ℂ) : Vec :=
  ((f p.re : ℂ) * ↑(slab h p.im)) • v

theorem layer_L1 (h : ℝ) (v : Vec) {f : ℝ → ℝ} (hi : Integrable f) :
    Integrable (layer h f v) :=
  Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable
    ((hi.ofReal.mul_prod (slab_L1 h).ofReal).smul_const v)

theorem layer_L2 (h : ℝ) (v : Vec) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    MemLp (layer h f v) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (layer_L1 h v hi).aestronglyMeasurable]
  have he : Integrable (fun x => ‖(f x : ℂ)‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hi.ofReal.aestronglyMeasurable).mp (hf.ofReal (K := ℂ))
  have he' : Integrable (fun x => ‖(slab h x : ℂ)‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (slab_L1 h).ofReal.aestronglyMeasurable).mp
      ((slab_L2 h).ofReal (K := ℂ))
  simp only [layer, norm_smul, norm_mul, mul_pow]
  exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable
    ((he.mul_prod he').mul_const (‖v‖ ^ 2))

def field (h : ℝ) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) (v : Vec) : Fields :=
  (layer_L2 h v hi hf).toLp _

theorem layer_transform (h : ℝ) (f : ℝ → ℝ) (v : Vec) (p : ℂ) :
    𝓕 (layer h f v) p = (transform f p.re * transform (slab h) p.im) • v := by
  rw [Real.fourier_eq', ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  unfold transform
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_prod_mul, ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.measurableEquivRealProd_symm_apply, layer, smul_smul, smul_eq_mul]
  rw [show -2 * π * (p.re * q.1 - p.im * -q.2) =
      -2 * π * q.1 * p.re + -2 * π * q.2 * p.im by ring, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  congr 1
  ring

theorem field_fourier (h : ℝ) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (v : Vec) :
    ⇑(𝓕 (field h hi hf v) : Fields) =ᵐ[volume]
      fun p => (transform f p.re * transform (slab h) p.im) • v := by
  exact (plane_fourier_ae (layer_L1 h v hi) (layer_L2 h v hi hf)).trans
    (Eventually.of_forall (layer_transform _ _ _))


def direction (a b c : ℝ) : Vec := !₂[(a : ℂ), (b : ℂ), (c : ℂ)]

def entry (w v : Vec) (ξ η : ℝ) :=
  inner ℝ w ((longitudinal ⟨ξ, η⟩).starProjection v)

private theorem vec_real (v w : Vec) : inner ℝ v w = (inner ℂ v w).re := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]

private theorem dir_inner (a b c d e g : ℝ) :
    inner ℂ (direction a b c) (direction d e g) = ↑(a*d + b*e + c*g) := by
  simp [direction, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

theorem entry_formula (a b c d e g ξ η : ℝ) :
    entry (direction a b c) (direction d e g) ξ η =
      (a * ξ + c * η) * (d * ξ + g * η) / (ξ ^ 2 + η ^ 2) := by
  have hn : ((‖direction ξ 0 η‖ ^ 2 : ℝ) : ℂ) = ↑(ξ ^ 2 + η ^ 2) := by
    congr 1
    rw [← real_inner_self_eq_norm_sq, vec_real, dir_inner, Complex.ofReal_re]
    ring
  unfold entry longitudinal
  rw [Submodule.starProjection_singleton, vec_real, inner_smul_right]
  change Complex.re ((inner ℂ (direction ξ 0 η) (direction d e g) /
    ↑(‖direction ξ 0 η‖ ^ 2 : ℝ)) * inner ℂ (direction a b c) (direction ξ 0 η)) = _
  rw [hn, dir_inner, dir_inner, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private theorem same_phase (p s : ℂ) (w v : Vec) :
    inner ℝ (s • w) ((longitudinal p).starProjection (s • v)) =
      ‖s‖ ^ 2 * entry w v p.re p.im := by
  rw [entry, map_smul, vec_real, vec_real,
    inner_smul_left, inner_smul_right, ← mul_assoc]
  rw [show conj s * s = ↑(‖s‖ ^ 2 : ℝ) by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem plane_plancherel (u v : Fields) :
    inner ℝ (𝓕 u) (𝓕 v) = inner ℝ u v := by
  have he := norm_add_sq_real (𝓕 u) (𝓕 v)
  rw [← FourierTransform.fourier_add, Lp.norm_fourier_eq, Lp.norm_fourier_eq,
    Lp.norm_fourier_eq, norm_add_sq_real] at he
  linarith

/-- A real physical-space pairing for an arbitrary pair of constant
directions, with the same real envelope on both sides. -/
theorem layer_pair (h : ℝ) {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (w v : Vec) :
    inner ℝ (field h hi hf w) (maxwell (field h hi hf v)) =
      ∫ ξ, power f ξ * ∫ η, entry w v ξ η * power (slab h) η := by
  let U : Fields := 𝓕 (field h hi hf w)
  let V : Fields := 𝓕 (maxwell (field h hi hf v))
  let G (p : ℂ) := power f p.re * (entry w v p.re p.im * power (slab h) p.im)
  have he : (fun p => inner ℝ (U p) (V p)) =ᵐ[volume] G := by
    filter_upwards [field_fourier h hi hf w, field_fourier h hi hf v,
      maxwell_fourier (field h hi hf v)] with p hw hv hp
    dsimp only [U, V, G]
    rw [hp, hw, hv, same_phase, norm_mul, mul_pow, power, power]
    ring
  have hg : Integrable G := (L2.integrable_inner (𝕜 := ℝ) U V).congr he
  have hp := Complex.volume_preserving_equiv_real_prod.symm
  rw [← plane_plancherel, L2.inner_def, integral_congr_ae he, ← hp.integral_comp']
  refine (integral_prod _ (hp.integrable_comp_of_integrable hg)).trans ?_
  apply integral_congr_ae
  filter_upwards with ξ
  rw [← integral_const_mul]
  rfl

end MicromagneticDynamicsLaw.FilmSharp
