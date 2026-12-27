-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.CylinderField
public import MicromagneticDynamicsLaw.PoissonDepth
public import MicromagneticDynamicsLaw.PoissonWall

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether Noether.Cylinder Real Set
open PoissonDepth PoissonWall
open scoped ContDiff Matrix
namespace CylinderTest

variable {L : ℝ} [Fact (0 < L)] {h : ℝ} {q : ℝ → ℝ → ℝ}

theorem W_control (hc : Continuous (Function.uncurry q))
    (hb : ∃ C : ℝ, ∀ x s, |q x s| ≤ C) (a : ℝ) : Controlled (fun x => W a (q x)) := by
  obtain ⟨C,hC⟩ := hb
  have h0 := (abs_nonneg _).trans (hC 0 0)
  refine ⟨(continuous_W_param hc a).measurable, C * |a|, fun x z => ?_⟩
  exact (abs_W_le (q := q x) (fun s _ => hC x s) a z).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) h0)

theorem sign_bound (z : ℝ) : |Real.sign z| ≤ 1 := by
  unfold Real.sign
  split_ifs <;> norm_num

theorem T_control (hc : Continuous (Function.uncurry q))
    (hb : ∃ C : ℝ, ∀ x s, |q x s| ≤ C) (a : ℝ) : Controlled (fun x => T a (q x)) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨measurable_T_param hc a, C, fun x z => ?_⟩
  have h (w : ℝ) : abs (Real.sign w * q x |w|) ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign_bound w)).trans (hC _ _)
  rw [T, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have he := abs_sub_le (Real.sign (z+a) * q x |z+a|) 0 (Real.sign (z-a) * q x |z-a|)
  rw [sub_zero,zero_sub,abs_neg] at he
  linarith [h (z+a), h (z-a)]

theorem W_limit {l : Filter ℝ} [l.IsCountablyGenerated]
    (hc : Continuous (Function.uncurry q))
    (hb : ∃ C : ℝ, ∀ x s, |q x s| ≤ C)
    (ht : ∀ s, Tendsto (fun x => q x s) l (𝓝 0)) (a z : ℝ) :
    Tendsto (fun x => W a (q x) z) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have he (b c : ℝ) : Tendsto (fun x => ∫ s in Ioc b c, q x s) l (𝓝 0) := by
    have e := tendsto_integral_filter_of_dominated_convergence
      (F := q) (f := fun _ => (0:ℝ)) (μ := volume.restrict (Ioc b c)) (fun _ => C)
      (.of_forall fun x => (hc.uncurry_left x).aestronglyMeasurable)
      (.of_forall fun x => .of_forall fun s => (Real.norm_eq_abs _).trans_le (hC x s))
      (integrable_const _) (.of_forall ht)
    simpa using e
  simpa only [W,intervalIntegral,sub_zero,mul_zero] using
    ((he |z-a| |z+a|).sub (he |z+a| |z-a|)).const_mul (1/2:ℝ)

theorem T_limit {l : Filter ℝ} {c : ℝ}
    (ht : ∀ s, Tendsto (fun x => q x s) l (𝓝 c))
    (hh : 0 < h) {z : ℝ} (hm : z ≠ -h/2) (hp : z ≠ h/2) :
    Tendsto (fun x => T (h/2) (q x) z) l
      (𝓝 ((Ioo (-h/2) (h/2)).indicator (fun _ => c) z)) := by
  have he := (((ht |z+h/2|).const_mul (Real.sign (z+h/2))).sub
    ((ht |z-h/2|).const_mul (Real.sign (z-h/2)))).const_mul (1/2:ℝ)
  rcases lt_or_gt_of_ne hm with hl|hl
  · rw [Real.sign_of_neg (by linarith : z+h/2 < 0),
      Real.sign_of_neg (by linarith : z-h/2 < 0)] at he
    rw [indicator_of_notMem (show z ∉ Ioo (-h/2) (h/2) from fun h => (lt_asymm h.1 hl))]
    simpa only [T,Real.sign_of_neg (by linarith : z+h/2 < 0),
      Real.sign_of_neg (by linarith : z-h/2 < 0),sub_self,mul_zero] using he
  rcases lt_or_gt_of_ne hp with hr|hr
  · rw [indicator_of_mem (show z ∈ Ioo (-h/2) (h/2) from ⟨hl,hr⟩)]
    unfold T
    convert he using 2
    rw [Real.sign_of_pos (by linarith : 0 < z+h/2), Real.sign_of_neg (by linarith : z-h/2 < 0)]
    ring
  · rw [indicator_of_notMem (show z ∉ Ioo (-h/2) (h/2) from fun h => (lt_asymm h.2 hr))]
    unfold T
    convert he using 2
    rw [Real.sign_of_pos (by linarith : 0 < z+h/2), Real.sign_of_pos (by linarith : 0 < z-h/2)]
    ring

end CylinderTest

end MicromagneticDynamicsLaw.Fourier.Periodic
