-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SwitchingAxial

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.Switching

open MeasureTheory Set
open scoped RealInnerProductSpace

open Real

/-- Physical z-axis. -/
def axis : Vec := !₂[0, 0, 1]

lemma vec_inner (a b c d e f : ℝ) :
    ⟪(!₂[a, b, c] : Vec), (!₂[d, e, f] : Vec)⟫ = a*d + b*e + c*f := by
  rw [inner_dot, Matrix.vec3_dotProduct]
  simp

lemma vec_sq (a b c : ℝ) :
    ‖(!₂[a, b, c] : Vec)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec_inner]
  ring

lemma axis_unit : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by rw [axis, vec_sq]; norm_num
  nlinarith [norm_nonneg axis]

lemma vec_deriv {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun x => (!₂[a x, b x, c x] : Vec)) (!₂[a', b', c'] : Vec) t := by
  have hv : HasDerivAt (fun x => ![a x, b x, c x]) ![a', b', c'] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hv

lemma vec_cont {a b c : ℝ → ℝ} {S : Set ℝ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (hc : ContinuousOn c S) :
    ContinuousOn (fun x => (!₂[a x, b x, c x] : Vec)) S := by
  have hv : ContinuousOn (fun x => ![a x, b x, c x]) S := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn hv

lemma integral_constant {T : ℝ} (ht : 0 < T) (c : ℝ) : (∫ _ in Ioc 0 T, c) = T * c := by
  simp [Real.volume_real_Ioc_of_le ht.le]

lemma window_memLp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (window T) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).2
  exact (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

variable {μ : Measure Vec} [IsFiniteMeasure μ]

lemma mean_uniform (hv : 0 < V μ) (z m : Vec) : mean z (uniform μ m) = ⟪z, m⟫ := by
  rw [mean_integral]
  have e : (fun x => ⟪z, uniform μ m x⟫) =ᵐ[μ] fun _ => ⟪z, m⟫ := by
    filter_upwards [uniform_ae (μ := μ) m] with x hx
    rw [hx]
  rw [integral_congr_ae e, integral_const, smul_eq_mul]
  exact mul_div_cancel_left₀ _ hv.ne'

lemma uniform_sq (m : Vec) : ‖uniform μ m‖ ^ 2 = V μ * ‖m‖ ^ 2 := by
  rw [norm_sq_integral]
  calc
    _ = ∫ _ : Vec, ‖m‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [uniform_ae (μ := μ) m] with x hx
      rw [hx]
    _ = _ := by rw [integral_const, smul_eq_mul]; rfl

/-- The exchange-only spatially constant solution associated with three curves. -/
def coherent (μ : Measure Vec) [IsFiniteMeasure μ] (m p B : ℝ → Vec) : Motion μ where
  m t := uniform μ (m t)
  p t := uniform μ (p t)
  B t := uniform μ (B t)
  h _ := 0
  E _ := 0

theorem coherent_symmetric (m p B : ℝ → Vec) {z : Vec} (hz : ‖z‖ = 1) (T : ℝ) :
    (coherent μ m p B).Symmetric hz T := by
  filter_upwards with t
  simp [SpinSymm, coherent]

theorem coherent_strong {T α γ s : ℝ} (hv : 0 < V μ) (ht : 0 < T)
    (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    {m p B : ℝ → Vec} (hd : ∀ t ∈ Icc 0 T, HasDerivAt m (p t) t)
    (hp : ContinuousOn p (Icc 0 T)) (hb : ContinuousOn B (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, ‖m t‖ = 1) (htan : ∀ t ∈ Icc 0 T, ⟪p t, m t⟫ = 0)
    (hf : ∀ t ∈ Icc 0 T, γ • perp (m t) (B t) = cross (m t) (p t) + α • p t) :
    Strong (coherent μ m p B) T α γ s := by
  let L : Vec →L[ℝ] Field μ := Lp.constL 2 μ ℝ
  have hm' : ContDiffOn ℝ 1 m (Icc 0 T) := by
    have hu := uniqueDiffOn_Icc ht
    refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨fun t h => (hd t h).differentiableAt.differentiableWithinAt, ?_⟩
    exact hp.congr (fun t h => (hd t h).hasDerivWithinAt.derivWithin (hu t h))
  have hac : AbsolutelyContinuousOnInterval m 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rwa [uIcc_of_le ht.le]
  refine ⟨ht, ha, hg, hs, hv, L.lipschitzWith.comp_absolutelyContinuousOnInterval hac, ?_,
    (window_memLp hp).continuousLinearMap_comp L, (window_memLp hb).continuousLinearMap_comp L,
    ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t h
    exact L.hasFDerivAt.comp_hasDerivAt t (hd t (Ioc_subset_Icc_self h))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t h
    have ht' := Ioc_subset_Icc_self h
    change LLG α γ (uniform μ (m t)) (uniform μ (p t)) 0 (uniform μ (B t))
    refine LLG.of_ae (uniform_unit (hm t ht')) ?_ ?_
    · filter_upwards [uniform_ae (μ := μ) (m t), uniform_ae (μ := μ) (p t)] with x hx hy
      rw [hx, hy, htan t ht']
    · filter_upwards [uniform_ae (μ := μ) (m t), uniform_ae (μ := μ) (p t),
        uniform_ae (μ := μ) (B t), Lp.coeFn_zero Vec 2 μ] with x hx hy hz h0
      simpa only [hx, hy, hz, h0, Pi.zero_apply, sub_zero] using hf t ht'
  · exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  · filter_upwards with t
    simp only [coherent, inner_zero_left, neg_zero, mul_zero]
    exact hasDerivAt_const t 0

end MicromagneticDynamicsLaw.Switching
