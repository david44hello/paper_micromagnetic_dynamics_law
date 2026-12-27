-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Axis

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

open Set

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

/-- Normalized space-time integration on a window of positive length T. -/
def window (T : ℝ) (ν : Measure Y) : Measure (ℝ × Y) :=
  ENNReal.ofReal (T⁻¹) • (volume.restrict (Ioc (0 : ℝ) T)).prod ν

theorem window_integral {T : ℝ} (hT : 0 < T) {f : ℝ × Y → ℝ}
    (hf : Integrable f (window T ν)) :
    (∫ w, f w ∂window T ν) = (∫ t in (0 : ℝ)..T, ∫ y, f (t, y) ∂ν) / T := by
  unfold window at hf ⊢
  rw [integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top] at hf
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_prod f hf, intervalIntegral.integral_of_le hT.le, div_eq_inv_mul]

theorem space_time_pair {T : ℝ} (hT : 0 < T) (g p : Field (window T ν)) :
    ⟪g, p⟫ = (∫ t in (0 : ℝ)..T, ∫ y, ⟪g (t, y), p (t, y)⟫ ∂ν) / T := by
  rw [L2.inner_def]
  exact window_integral hT (L2.integrable_inner g p)

theorem power_average {T : ℝ} (hT : 0 < T) (g p : Field (window T ν))
    (E : ℝ → ℝ) (hac : AbsolutelyContinuousOnInterval E 0 T)
    (hchain : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt E (∫ y, ⟪g (t, y), p (t, y)⟫ ∂ν) t) :
    ⟪g, p⟫ = (E T - E 0) / T := by
  rw [space_time_pair hT, ← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le]
  congr 1
  apply integral_congr_ae
  filter_upwards [hchain] with t ht
  exact ht.deriv.symm

/-- The one-dimensional boundary calculation is valid with locally absolutely
continuous representatives and an integrable weak derivative. -/
theorem integrate_trace (f d : ℝ → ℝ)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ u, HasDerivAt f (d u) u) (hi : Integrable d)
    (hl : Tendsto f atBot (𝓝 1)) (hr : Tendsto f atTop (𝓝 (-1))) :
    (∫ u, d u) = -2 := by
  have he : deriv f =ᵐ[volume] d := hd.mono (fun u hu => hu.deriv)
  have hint : Integrable (deriv f) := hi.congr he.symm
  rw [← integral_congr_ae he]
  have hlim := intervalIntegral_tendsto_integral hint
    (tendsto_neg_atTop_atBot (G := ℝ)) (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  have hlim' := hr.sub (hl.comp (tendsto_neg_atTop_atBot (G := ℝ)))
  have heq := tendsto_nhds_unique hlim (hlim'.congr
    (fun t => (hac (-t) t).integral_deriv_eq_sub.symm))
  exact heq.trans (by norm_num)

/-- The longitudinal integral for a wall in a cylinder. The variable y
may include time with normalized window measure. -/
theorem wall_jump [IsFiniteMeasure ν] {q : Spin (volume.prod ν)} (a : Axis q)
    (x : Field (volume.prod ν)) (hx : q.Tangent x)
    (h : ∀ᵐ y ∂ν, ∃ f : ℝ → ℝ, (∀ᵐ u, f u = ⟪a.z, q.m (u,y)⟫) ∧
      (∀ b c, AbsolutelyContinuousOnInterval f b c) ∧
      (∀ᵐ u, HasDerivAt f ⟪a.z, x (u,y)⟫ u) ∧
      Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 (-1))) :
    ⟪a.axial, x⟫ = -(2 * ν.real univ) := by
  have hi := a.axial_integrable x hx
  rw [a.axial_pair x hx, integral_prod_symm _ hi]
  calc
    _ = ∫ _ : Y, (-2 : ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [h, hi.prod_left_ae] with y hy hyi
      obtain ⟨f, _, ha, hd, hl, hr⟩ := hy
      exact integrate_trace f _ ha hd hyi hl hr
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

end MicromagneticDynamicsLaw
