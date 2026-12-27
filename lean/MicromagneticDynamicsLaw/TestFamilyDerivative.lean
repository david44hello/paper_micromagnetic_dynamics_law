-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.TestFamilySmooth

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether.TestFamily

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set
open scoped ContDiff

/-! Strong L² differentiability of the translated smooth tests.
Integrate the pointwise derivative against every L² function, using
a common compact support on each bounded parameter interval. -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Weak differentiability with continuous velocity gives strong
differentiability by integration in the Hilbert space. -/
theorem strong_derivative {f v : ℝ → E} (hc : Continuous v)
    (hd : ∀ w t, HasDerivAt (fun a => ⟪w, f a⟫) ⟪w, v t⟫ t) (a : ℝ) :
    HasDerivAt f (v a) a := by
  let P (t : ℝ) := f 0 + ∫ s in (0 : ℝ)..t, v s
  have hp (t : ℝ) : HasDerivAt P (v t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have eq (t : ℝ) : f t = P t := by
    apply ext_inner_left ℝ
    intro w
    have hz (s : ℝ) : HasDerivAt (fun r => ⟪w, f r⟫ - ⟪w, P r⟫) 0 s :=
      ((hd w s).fun_sub ((innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s (hp s))).congr_deriv
        (sub_self _)
    have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t 0
    apply sub_eq_zero.mp
    simpa only [P, intervalIntegral.integral_same, add_zero, sub_self] using h
  rw [funext eq]
  exact hp a

end Hilbert

variable {L : ℝ} {Z : Set ℝ} {ν : Measure (AddCircle L × ℝ)}
    [IsFiniteMeasureOnCompacts (cyl ν)]

namespace Test

variable (g : Test L Z)

/-- Compact set containing the supports of all negative translates by
the parameter interval [a-1,a+1]. -/
def window (v : Chart) (a : ℝ) : Set (Point L) :=
  (fun z : Point L × ℝ => z.1 - cover L ((-z.2) • v)) ''
    (tsupport g.val ×ˢ Icc (a-1) (a+1))

theorem window_compact (v : Chart) (a : ℝ) : IsCompact (g.window v a) := by
  refine IsCompact.image (IsCompact.prod g.compact isCompact_Icc) ?_
  exact continuous_fst.sub ((cover_cont L).comp
    (continuous_snd.neg.smul continuous_const))

theorem vanishes {v : Chart} {a s : ℝ} (hs : s ∈ Icc (a-1) (a+1))
    {p : Point L} (hp : p ∉ g.window v a) :
    g.val (p + cover L ((-s) • v)) = 0 := by
  by_contra h
  exact hp ⟨(p + cover L ((-s) • v),s), ⟨subset_closure h, hs⟩, add_sub_cancel_right _ _⟩

theorem bound : ∃ C : ℝ, ∀ p, ‖g.val p‖ ≤ C := by
  have hk : IsCompact (tsupport g.val) := g.compact
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn g.smooth.continuous.continuousOn
  refine ⟨max C 0, fun p => ?_⟩
  by_cases hp : p ∈ tsupport g.val
  · exact (hC p hp).trans (le_max_left ..)
  · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]
    exact le_max_right ..

def path (i : Fin 3) (a : ℝ) (p : Point L) : ℝ :=
  g.val (p + cover L ((-a) • axis i))

theorem path_meas (i : Fin 3) (a : ℝ) : Measurable (g.path i a) :=
  (g.smooth.continuous.comp (continuous_id.add continuous_const)).measurable

theorem path_deriv (i : Fin 3) (p : Point L) (a : ℝ) :
    HasDerivAt (fun s => g.path i s p) (-(g.diff i).path i a p) a :=
  g.smooth.negative _ _ _

/-- Local integrable majorant after pairing with a fixed L² test. -/
theorem majorant (i : Fin 3) (a : ℝ) (w : Scalar ν) :
    ∃ b : Point L → ℝ, Integrable b (cyl ν) ∧
      ∀ p, ∀ s ∈ Icc (a-1) (a+1), ‖⟪w p, -g.path i s p⟫‖ ≤ b p := by
  obtain ⟨C,hC⟩ := g.bound
  let K := g.window (axis i) a
  have hk : IsCompact K := g.window_compact _ _
  have hi : IntegrableOn w K (cyl ν) :=
    integrableOn_Lp_of_measure_ne_top w (by norm_num) hk.measure_lt_top.ne
  refine ⟨K.indicator (fun p => ‖w p‖ * C), ?_, ?_⟩
  · exact (integrable_indicator_iff hk.measurableSet).mpr (hi.norm.mul_const C)
  intro p s hs
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp]
    apply (norm_inner_le_norm _ _).trans
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · rw [indicator_of_notMem hp, path, g.vanishes hs hp]
    simp

theorem paired (i : Fin 3) (f v : ℝ → Scalar ν)
    (hf : ∀ a, f a =ᵐ[cyl ν] g.path i a)
    (hv : ∀ a, v a =ᵐ[cyl ν] (fun p => -(g.diff i).path i a p))
    (w : Scalar ν) (a : ℝ) :
    HasDerivAt (fun s => ⟪w, f s⟫) ⟪w, v a⟫ a := by
  let F := fun s p => ⟪w p, g.path i s p⟫
  let G := fun s p => ⟪w p, -(g.diff i).path i s p⟫
  have ef (s : ℝ) : (fun p => ⟪w p, f s p⟫) =ᵐ[cyl ν] F s := by
    filter_upwards [hf s] with p hp
    exact congrArg (fun y => ⟪w p,y⟫) hp
  have eg (s : ℝ) : (fun p => ⟪w p, v s p⟫) =ᵐ[cyl ν] G s := by
    filter_upwards [hv s] with p hp
    exact congrArg (fun y => ⟪w p,y⟫) hp
  have hi (s : ℝ) : Integrable (F s) (cyl ν) := (L2.integrable_inner _ _).congr (ef s)
  have hj : Integrable (G a) (cyl ν) := (L2.integrable_inner _ _).congr (eg a)
  obtain ⟨b,hb,he⟩ := (g.diff i).majorant i a w
  have ht : ∀ᵐ p ∂cyl ν, ∀ s ∈ Icc (a-1) (a+1),
      HasDerivAt (fun t => F t p) (G s p) s := by
    filter_upwards with p
    intro s _
    exact (innerSL ℝ (w p)).hasFDerivAt.comp_hasDerivAt s (g.path_deriv i p s)
  have hrs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (show a-1 < a by linarith) (show a < a+1 by linarith))
    (.of_forall fun s => (hi s).aestronglyMeasurable) (hi a)
    hj.aestronglyMeasurable (.of_forall he) hb ht).2
  refine (hrs.congr_deriv ?_).congr_of_eventuallyEq ?_
  · exact (integral_congr_ae (eg a)).symm
  · exact .of_forall fun s => integral_congr_ae (ef s)

theorem derivative (i : Fin 3) (f v : ℝ → Scalar ν)
    (hf : ∀ a, f a =ᵐ[cyl ν] g.path i a)
    (hv : ∀ a, v a =ᵐ[cyl ν] (fun p => -(g.diff i).path i a p))
    (hc : Continuous v) (a : ℝ) : HasDerivAt f (v a) a :=
  strong_derivative hc (g.paired i f v hf hv) a

end Test

end MicromagneticDynamicsLaw.Noether.TestFamily
