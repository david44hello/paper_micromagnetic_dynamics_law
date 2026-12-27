-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.FilmSharp

open MeasureTheory Real Set Filter
open scoped Topology

open MeasureTheory Filter FourierTransform
open scoped FourierTransform ComplexInnerProductSpace ContDiff
open SchwartzMap

/-! The mode independent of the periodic coordinate y lives on the x,z
plane, represented by ℂ with its real inner product and Lebesgue measure.
Use the complexification of the three real field components. -/

abbrev Vec := EuclideanSpace ℂ (Fin 3)
abbrev Fields := Lp (α := ℂ) Vec 2

def wave (p : ℂ) : Vec := !₂[(p.re : ℂ), 0, (p.im : ℂ)]

def longitudinal (p : ℂ) : Submodule ℂ Vec := ℂ ∙ wave p

/-- Spectral characterization of curl-free fields, for the y-independent mode. -/
def curlFree : Submodule ℂ Fields where
  carrier := {u | ∀ᵐ p : ℂ, 𝓕 u p ∈ longitudinal p}
  zero_mem' := by
    change ∀ᵐ p : ℂ, 𝓕 (0 : Fields) p ∈ longitudinal p
    rw [FourierTransform.fourier_zero]
    filter_upwards [Lp.coeFn_zero Vec 2 (volume : Measure ℂ)] with p hp
    rw [hp]
    exact (longitudinal p).zero_mem
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ p : ℂ, 𝓕 (u + v) p ∈ longitudinal p
    rw [FourierTransform.fourier_add]
    filter_upwards [hu, hv, Lp.coeFn_add (𝓕 u) (𝓕 v)] with p hp hq he
    rw [he]
    exact (longitudinal p).add_mem hp hq
  smul_mem' := by
    intro c u hu
    change ∀ᵐ p : ℂ, 𝓕 (c • u) p ∈ longitudinal p
    rw [fourier_smul]
    filter_upwards [hu, Lp.coeFn_smul c (𝓕 u)] with p hp he
    rw [he]
    exact (longitudinal p).smul_mem c hp

abbrev gradients := curlFree.topologicalClosure

def maxwell (u : Fields) : Fields := gradients.starProjection u

theorem mode_mem (u : Fields) :
    MemLp (fun p => (longitudinal p).starProjection (𝓕 u p)) 2 := by
  refine (Lp.memLp (𝓕 u)).of_le ?_ (Eventually.of_forall fun p =>
    (longitudinal p).norm_starProjection_apply_le _)
  have hw : Continuous wave := by unfold wave; fun_prop
  have hw' := hw.aestronglyMeasurable (μ := volume)
  simp only [longitudinal, Submodule.starProjection_singleton]
  have hn : Continuous (fun p => ((‖wave p‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  simp_rw [div_eq_mul_inv]
  exact ((hw'.inner (Lp.aestronglyMeasurable (𝓕 u))).mul
    hn.measurable.inv.aestronglyMeasurable).smul hw'

/-- The global orthogonal projection solves the two Fourier Maxwell
conditions. The projected field is longitudinal and its residual transverse. -/
theorem maxwell_fourier (u : Fields) :
    ⇑(𝓕 (maxwell u) : Fields) =ᵐ[volume]
      fun p => (longitudinal p).starProjection (𝓕 u p) := by
  let v : Fields := 𝓕⁻ ((mode_mem u).toLp _)
  have he : ⇑(𝓕 v : Fields) =ᵐ[volume]
      fun p => (longitudinal p).starProjection (𝓕 u p) := by
    rw [show 𝓕 v = _ from fourier_fourierInv_eq _]
    exact (mode_mem u).coeFn_toLp
  have hm : v ∈ curlFree := by
    change ∀ᵐ p : ℂ, 𝓕 v p ∈ longitudinal p
    filter_upwards [he] with p hp
    rw [hp]
    exact (longitudinal p).starProjection_apply_mem _
  have ho : u - v ∈ gradientsᗮ := by
    rw [gradients, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    intro w hw
    rw [← Lp.inner_fourier_eq, fourier_sub, L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_sub (𝓕 u) (𝓕 v), he, hw] with p hs hp hw'
    rw [hs, Pi.sub_apply, hp]
    exact Submodule.starProjection_inner_eq_zero _ _ hw'
  have e : maxwell u = v :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (curlFree.le_topologicalClosure hm)
      ((Submodule.mem_orthogonal' _ _).mp ho)
  rwa [e]


/-- Plancherel and integral Fourier transforms agree for the vector fields
used here. Test against scalar Schwartz functions on the real plane. -/
theorem plane_fourier_ae {f : ℂ → Vec} (hi : Integrable f) (hf : MemLp f 2) :
    ⇑(𝓕 (hf.toLp f) : Fields) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi).locallyIntegrable
  intro g hgs hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hg₁.toSchwartzMap hg₂
  calc
    _ = Lp.toTemperedDistribution (𝓕 (hf.toLp f)) G := by
      simp [Lp.toTemperedDistribution_apply, G]
    _ = Lp.toTemperedDistribution (hf.toLp f) (𝓕 G) := by
      rw [← Lp.fourier_toTemperedDistribution_eq]
      rfl
    _ = ∫ x, 𝓕 (G : ℂ → ℂ) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      rfl
    _ = ∫ x, G x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (V := ℂ) (W := ℂ) (f := G) (g := f) (L := innerₗ ℂ) Real.continuous_fourierChar
        (by exact continuous_inner (𝕜 := ℝ)) G.integrable hi
    _ = _ := by simp [G]

end MicromagneticDynamicsLaw.FilmSharp
