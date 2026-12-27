-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Cutoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem moment_limit (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (χ : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (χ n))
    (hb : ∀ n x, |χ n x| ≤ 1)
    (hc : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (flux err tail : ℕ → ℝ) (A : ℝ)
    (hflux : Tendsto flux atTop (𝓝 A))
    (herr : ∀ n, |err n| ≤ tail n)
    (htail : Tendsto tail atTop (𝓝 0))
    (h : ∀ n, (∫ x, χ n x * g x ∂μ) - (∫ x, χ n x * f x ∂μ) = flux n + err n) :
    (∫ x, g x ∂μ) - (∫ x, f x ∂μ) = A := by
  have tendsto_mul : ∀ u : Ω → ℝ, Integrable u μ →
      Tendsto (fun n => ∫ x, χ n x * u x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
    intro u hu
    have hmeas' : ∀ n, AEStronglyMeasurable (fun x => χ n x * u x) μ :=
      fun n => (hmeas n).aestronglyMeasurable.mul hu.aestronglyMeasurable
    have hbound : ∀ n, ∀ᵐ x ∂μ, ‖χ n x * u x‖ ≤ ‖u x‖ := fun n =>
      Eventually.of_forall fun x => by
        calc ‖χ n x * u x‖
            = |χ n x| * ‖u x‖ := by rw [norm_mul, Real.norm_eq_abs (χ n x)]
          _ ≤ 1 * ‖u x‖ := mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg (u x))
          _ = ‖u x‖ := one_mul _
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => χ n x * u x) atTop (𝓝 (u x)) :=
      Eventually.of_forall fun x => by
        have hmul : Tendsto (fun n => χ n x * u x) atTop (𝓝 (1 * u x)) :=
          (hc x).mul tendsto_const_nhds
        rwa [one_mul] at hmul
    exact tendsto_integral_of_dominated_convergence (fun x => ‖u x‖) hmeas' hu.norm hbound hlim
  have hg_lim : Tendsto (fun n => ∫ x, χ n x * g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_mul g hg
  have hf_lim : Tendsto (fun n => ∫ x, χ n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_mul f hf
  have hlhs : Tendsto (fun n => (∫ x, χ n x * g x ∂μ) - (∫ x, χ n x * f x ∂μ))
      atTop (𝓝 ((∫ x, g x ∂μ) - (∫ x, f x ∂μ))) :=
    hg_lim.sub hf_lim
  have herr_lim : Tendsto err atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact herr n) htail
  have hrhs : Tendsto (fun n => flux n + err n) atTop (𝓝 A) := by
    have hadd : Tendsto (fun n => flux n + err n) atTop (𝓝 (A + 0)) := hflux.add herr_lim
    rwa [add_zero] at hadd
  exact tendsto_nhds_unique (hlhs.congr h) hrhs

end MicromagneticDynamicsLaw.Cutoff
