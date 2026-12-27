-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainFields

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Stress

/-! # Strong differentiation of smooth fields on a compact cell -/

variable {F : Film}

namespace Compact

/-- Dominated convergence applied to specified representatives, allowing a
different null set at each parameter. -/
theorem tendsto_zero (hk : IsCompact F.S) {l : Filter ℝ} [l.IsCountablyGenerated]
    {u : ℝ → Field F.μ} {g : Event → Vec} {M : ℝ}
    (hg : ∀ᶠ s in l, ∀ᵐ p ∂F.μ, u s p = g (s,p))
    (hb : ∀ᶠ s in l, ∀ p ∈ F.S, ‖g (s,p)‖ ≤ M)
    (ht : ∀ p ∈ F.S, Tendsto (fun s => g (s,p)) l (𝓝 0)) :
    Tendsto (fun s => ‖u s‖) l (𝓝 0) := by
  have : IsFiniteMeasure F.μ := ⟨by simpa [Film.μ] using hk.measure_lt_top (μ := volume)⟩
  have hi : Tendsto (fun s => ∫ p, ‖g (s,p)‖ ^ 2 ∂F.μ) l (𝓝 (∫ _ : Space, (0:ℝ) ∂F.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M^2) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [hg] with s hs
      exact ((Lp.aestronglyMeasurable (u s)).congr hs).norm.pow 2
    · filter_upwards [hb] with s hs
      filter_upwards [ae_restrict_mem F.measurable] with p hp
      rw [norm_pow,norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hs p hp) _
    · filter_upwards [ae_restrict_mem F.measurable] with p hp
      simpa using (ht p hp).norm.pow 2
  rw [integral_zero] at hi
  have hn : Tendsto (fun s => ‖u s‖ ^ 2) l (𝓝 0) := by
    apply hi.congr'
    filter_upwards [hg] with s hs
    rw [norm_formula]
    apply integral_congr_ae
    filter_upwards [hs] with p hp
    rw [hp]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hn.sqrt

theorem continuous_field (hk : IsCompact F.S) {u : ℝ → Field F.μ} {g : Event → Vec}
    (hc : Continuous g) (hu : ∀ s, ∀ᵐ p ∂F.μ, u s p = g (s,p)) : Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod hk).exists_bound_of_continuousOn
    hc.continuousOn
  have h₀ : t ∈ Icc (t-1) (t+1) := ⟨by linarith,by linarith⟩
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_zero hk (u := fun s => u s - u t) (g := fun q => g q - g (t,q.2)) (M := M + M)
  · filter_upwards with s
    filter_upwards [Lp.coeFn_sub (u s) (u t), hu s, hu t] with p hs h₁ h₂
    rw [hs,Pi.sub_apply,h₁,h₂]
  · filter_upwards [Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1)] with s hs
    intro p hp
    exact (norm_sub_le _ _).trans (add_le_add (hM (s,p) ⟨hs,hp⟩) (hM (t,p) ⟨h₀,hp⟩))
  · intro p _
    simpa using ((show Continuous (fun s => g (s,p)) by fun_prop).continuousAt
      (x := t)).tendsto.sub_const (g (t,p))

/-- Strong C¹ regularity from a jointly continuous pointwise derivative.
The mean value inequality dominates the slopes on a compact cylinder. -/
theorem smooth_field (hk : IsCompact F.S) {u w : ℝ → Field F.μ} {f g : Event → Vec}
    (hc : Continuous g) (hu : ∀ s, ∀ᵐ p ∂F.μ, u s p = f (s,p))
    (hw : ∀ s, ∀ᵐ p ∂F.μ, w s p = g (s,p))
    (hd : ∀ s p, HasDerivAt (fun r => f (r,p)) (g (s,p)) s) :
    ContDiff ℝ 1 u := by
  have h (t : ℝ) : HasDerivAt u (w t) t := by
    obtain ⟨M,hM⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod hk).exists_bound_of_continuousOn
      hc.continuousOn
    have h₀ : t ∈ Icc (t-1) (t+1) := ⟨by linarith,by linarith⟩
    rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_zero hk (u := fun s => slope u t s - w t)
      (g := fun q => slope (fun s => f (s,q.2)) t q.1 - g (t,q.2)) (M := M + M)
    · filter_upwards with s
      rw [slope_def_module]
      filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (u s - u t)) (w t),
        Lp.coeFn_smul (s-t)⁻¹ (u s - u t), Lp.coeFn_sub (u s) (u t),hu s,hu t,hw t]
        with p h₁ h₂ h₃ h₄ h₅ h₆
      rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,Pi.sub_apply,h₄,h₅,h₆,slope_def_module]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1)),
        self_mem_nhdsWithin] with s hs hn
      intro p hp
      apply (norm_sub_le _ _).trans
      refine add_le_add ?_ (hM (t,p) ⟨h₀,hp⟩)
      have hle := (convex_Icc (t-1) (t+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hd x p).hasDerivWithinAt) (fun x hx => hM (x,p) ⟨hx,hp⟩) h₀ hs
      rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀
        (norm_pos_iff.mpr (sub_ne_zero.mpr (show s ≠ t from hn))),mul_comm]
      exact hle
    · intro p _
      simpa using (hasDerivAt_iff_tendsto_slope.mp (hd t p)).sub_const (g (t,p))
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t => (h t).differentiableAt, (funext fun t => (h t).deriv).symm ▸
    continuous_field hk hc hw⟩

end Compact

end MicromagneticDynamicsLaw.PlaneChain
