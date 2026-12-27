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

open FourierTransform SchwartzMap
open scoped LineDeriv ContDiff

/-! Physical-space Maxwell tests on the real x,z plane. All derivatives
are directional derivatives, with 1 denoting x and i denoting z. -/

abbrev Test := 𝓢(ℂ, ℂ)
abbrev VectorTest := 𝓢(ℂ, Vec)

def along (v : Vec) (g : Test) : VectorTest :=
  g.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight v)

theorem along_apply (v : Vec) (g : Test) (p : ℂ) : along v g p = g p • v := rfl

theorem along_fourier (v : Vec) (g : Test) (p : ℂ) :
    𝓕 (along v g) p = 𝓕 g p • v := by
  change 𝓕 (fun q => g q • v) p = 𝓕 (g : ℂ → ℂ) p • v
  simp only [Real.fourier_eq', smul_smul, smul_eq_mul, integral_smul_const]

def dxz (v w : Vec) (g : Test) : VectorTest :=
  along v (∂_{(1 : ℂ)} g) + along w (∂_{Complex.I} g)

def linearWave (v w : Vec) (p : ℂ) : Vec := (p.re : ℂ) • v + (p.im : ℂ) • w

def phase : ℂ := 2 * π * Complex.I

theorem derivative_fourier (g : Test) (z p : ℂ) :
    𝓕 (∂_{z} g) p = phase * (inner ℝ p z : ℂ) * 𝓕 g p := by
  have h : (inner ℝ · z).HasTemperateGrowth := ((innerSL ℝ).flip z).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, smulLeftCLM_apply_apply h, phase, Complex.real_smul, smul_eq_mul,
    mul_assoc]

theorem dxz_fourier (v w : Vec) (g : Test) (p : ℂ) :
    𝓕 (dxz v w g) p = 𝓕 g p • (phase • linearWave v w p) := by
  rw [dxz, FourierTransform.fourier_add, add_apply, along_fourier, along_fourier,
    derivative_fourier, derivative_fourier]
  simp only [linearWave, smul_add, smul_smul]
  simp [Complex.inner, mul_comm, mul_assoc]

private theorem inner_local (u : Fields) {b : ℂ → Vec} (hb : Continuous b) :
    LocallyIntegrable (fun p => inner ℂ (u p) (b p)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  have hu := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  refine (hu.norm.mul_const C).mono (hu.aestronglyMeasurable.inner
    hb.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  rw [norm_mul, norm_norm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((hC p hp).trans (le_abs_self _)) (norm_nonneg _))

def vanishes (op : Test → VectorTest) (u : Fields) : Prop :=
  ∀ g, inner ℂ u ((op g).toLp 2) = 0

/-- Equivalence of the physical distributional tests and pointwise
Fourier conditions, including the converse by arbitrary compact tests. -/
theorem test_iff (op : Test → VectorTest) (u : Fields) {b : ℂ → Vec}
    (hb : Continuous b) (he : ∀ g p, 𝓕 (op g) p = 𝓕 (g : Test) p • b p) :
    vanishes op u ↔ ∀ᵐ p, inner ℂ (𝓕 u p) (b p) = 0 := by
  have hint (g : Test) : inner ℂ u ((op g).toLp 2) =
      ∫ p, 𝓕 g p * inner ℂ (𝓕 u p) (b p) := by
    rw [← Lp.inner_fourier_eq, SchwartzMap.toLp_fourier_eq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(𝓕 (op g)).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0)] with p hp
    rw [hp, he, inner_smul_right]
  constructor
  · intro ht
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (inner_local (𝓕 u) hb)
    intro f hf hc
    have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ f) := hc.comp_left rfl
    have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := by fun_prop
    let G := h₁.toSchwartzMap h₂
    have hh := ht (𝓕⁻ G)
    rw [hint, fourier_fourierInv_eq] at hh
    simpa [G, Complex.real_smul] using hh
  intro ht g
  rw [hint]
  apply integral_eq_zero_of_ae
  filter_upwards [ht] with p hp
  rw [hp, mul_zero]
  rfl


def ex := direction 1 0 0
def ey := direction 0 1 0
def ez := direction 0 0 1

def orthWave (p : ℂ) := direction (-p.im) 0 p.re

theorem linearWave_gradient (p : ℂ) : linearWave ex ez p = wave p := by
  ext i
  fin_cases i <;> simp [ex, ez, linearWave, wave, direction]

theorem linearWave_rotated (p : ℂ) : linearWave ez (-ex) p = orthWave p := by
  ext i
  fin_cases i <;> simp [ex, ez, linearWave, orthWave, direction]

theorem dxz_iff (v w : Vec) (u : Fields) :
    vanishes (dxz v w) u ↔ ∀ᵐ p, inner ℂ (𝓕 u p) (linearWave v w p) = 0 := by
  rw [test_iff (b := fun p => phase • linearWave v w p) _ _ (by unfold linearWave; fun_prop)
    (dxz_fourier v w)]
  have hp : phase ≠ 0 := by
    unfold phase
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
      Complex.I_ne_zero
  simp [inner_smul_right, hp]

theorem curl_iff {p : ℂ} (hp : p ≠ 0) (v : Vec) :
    v ∈ longitudinal p ↔ inner ℂ v (orthWave p) = 0 ∧ inner ℂ v ey = 0 := by
  rw [longitudinal, Submodule.mem_span_singleton, inner_eq_zero_symm (x := v) (y := orthWave p),
    inner_eq_zero_symm (x := v) (y := ey)]
  have he : inner ℂ (orthWave p) v = v 2 * (p.re : ℂ) - v 0 * (p.im : ℂ) := by
    simp [orthWave, direction, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
    ring
  have hy : inner ℂ ey v = v 1 := by
    simp [ey, direction, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  rw [he, hy, sub_eq_zero]
  constructor
  · rintro ⟨r, rfl⟩
    simp [wave]
    ring
  rintro ⟨hxy, hy⟩
  by_cases hx : p.re = 0
  · have hz : (p.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (fun h => hp (Complex.ext hx h))
    have hx₀ : v 0 = 0 := by
      rw [hx, Complex.ofReal_zero, mul_zero] at hxy
      exact (mul_eq_zero.mp hxy.symm).resolve_right hz
    refine ⟨v 2 / ↑p.im, ?_⟩
    ext i
    fin_cases i <;> simp [wave, hx, hx₀, hy, hz]
  have hn := Complex.ofReal_ne_zero.mpr hx
  refine ⟨v 0 / ↑p.re, ?_⟩
  ext i
  fin_cases i <;> simp [wave, hy, hn]
  field_simp
  exact hxy.symm.trans (mul_comm _ _)


/-- Weak Maxwell equations in the y-independent sector. The first test
sets div(u-v) to zero. The next two assert ∂ₓv_z-∂zv_x = 0 and v_y = 0.
The latter is the vanishing derivative of a y-independent potential. -/
def WeakMaxwell (u v : Fields) : Prop :=
  vanishes (dxz ex ez) (u - v) ∧ vanishes (dxz ez (-ex)) v ∧ vanishes (along ey) v

theorem weakMaxwell_iff (u v : Fields) : WeakMaxwell u v ↔ v = maxwell u := by
  rw [WeakMaxwell, dxz_iff, dxz_iff,
    test_iff (along ey) v (b := fun _ => ey) continuous_const (along_fourier ey)]
  simp_rw [linearWave_gradient, linearWave_rotated]
  rw [fourier_sub]
  constructor
  · rintro ⟨hd, hc, hy⟩
    apply (Lp.fourierTransformₗᵢ ℂ Vec).injective
    apply Lp.ext
    change ⇑(𝓕 v : Fields) =ᵐ[volume] ⇑(𝓕 (maxwell u) : Fields)
    filter_upwards [volume.ae_ne (0 : ℂ), hd, hc, hy, maxwell_fourier u,
      Lp.coeFn_sub (𝓕 u) (𝓕 v)] with p hp h₁ h₂ h₃ he hs
    rw [he]
    rw [hs, Pi.sub_apply] at h₁
    have hv : 𝓕 u p - 𝓕 v p ∈ (longitudinal p)ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr h₁
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((curl_iff hp _).mpr ⟨h₂, h₃⟩) ((Submodule.mem_orthogonal' _ _).mp hv)).symm
  rintro rfl
  have hc : ∀ᵐ p, inner ℂ (𝓕 (maxwell u) p) (orthWave p) = 0 ∧
      inner ℂ (𝓕 (maxwell u) p) ey = 0 := by
    filter_upwards [volume.ae_ne (0 : ℂ), maxwell_fourier u] with p hp he
    rw [he]
    exact (curl_iff hp _).mp ((longitudinal p).starProjection_apply_mem _)
  refine ⟨?_, hc.mono fun _ h => h.1, hc.mono fun _ h => h.2⟩
  filter_upwards [maxwell_fourier u, Lp.coeFn_sub (𝓕 u) (𝓕 (maxwell u))] with p he hs
  rw [hs, Pi.sub_apply, he]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
    ((longitudinal p).sub_starProjection_mem_orthogonal _)

end MicromagneticDynamicsLaw.FilmSharp
