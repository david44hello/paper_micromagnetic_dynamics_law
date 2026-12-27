-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ConfocalRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set

variable (A : Axes) (C : Cut) {s : ℝ}

private theorem cut_supp_aux (hs : 0 ≤ s) (x : Vec) (hx : A.q s x < 1) :
    x ∈ body (Real.sqrt (s + A.a ^ 2)) (Real.sqrt (s + A.b ^ 2))
      (Real.sqrt (s + A.c ^ 2)) := by
  simp only [body, mem_ofPred_eq, div_pow, Real.sq_sqrt (add_nonneg hs (sq_nonneg _))]
  simpa [q, Fin.sum_univ_succ, d, add_assoc] using hx

private theorem compact_sublevel (hs : 0 ≤ s) :
    IsCompact (closure {x | A.q s x < 1}) := by
  have ha : 0 < s + A.a ^ 2 := A.denom hs 0
  have hb : 0 < s + A.b ^ 2 := A.denom hs 1
  have hc : 0 < s + A.c ^ 2 := A.denom hs 2
  apply Bornology.IsBounded.isCompact_closure
  exact (body_bounded (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
    (Real.sqrt_pos.mpr hc)).subset (fun x hx => A.cut_supp_aux hs x hx)

private theorem cut_supp (hs : 0 ≤ s) :
    HasCompactSupport (fun x => C.χ (A.q s x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (A.compact_sublevel hs)
  intro x hx
  exact subset_closure (show A.q s x < 1 from lt_of_not_ge fun h => hx (C.outside h))

theorem ρ_supp (hs : 0 ≤ s) : HasCompactSupport (A.ρ C s) :=
  (A.cut_supp C hs).mul_left (f := fun _ => A.w s)

theorem V_supp (hs : 0 ≤ s) (i : Fin 3) : HasCompactSupport (A.V C s i) :=
  (A.cut_supp C hs).mul_left (f := fun x : Vec => A.K i s * x i)

private theorem density_cont (s : ℝ) : Continuous (A.ρ C s) :=
  continuous_const.mul (C.smooth.continuous.comp (A.q_smooth s).continuous)

/-- Joint regularity on the open region where all squared axes are positive. -/
private theorem density_smooth_at (x : Vec) (hs : ∀ i, 0 < s + A.d i ^ 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Vec => A.ρ C p.1 p.2) (s, x) := by
  have haxis (i : Fin 3) :
      ContDiffAt ℝ ∞ (fun p : ℝ × Vec => axisScale (A.d i) p.1) (s, x) := by
    exact contDiffAt_const.div ((contDiffAt_fst.add contDiffAt_const).sqrt (hs i).ne')
      (Real.sqrt_pos.mpr (hs i)).ne'
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × Vec => A.q p.1 p.2) (s, x) := by
    unfold q
    apply ContDiffAt.sum
    intro i _
    exact ContDiffAt.div (by fun_prop) (by fun_prop) (hs i).ne'
  exact (((haxis 0).mul (haxis 1)).mul (haxis 2)).mul (C.smooth.contDiffAt.comp _ hq)

private def paramD (s : ℝ) (x : Vec) : ℝ :=
  fderiv ℝ (fun p : ℝ × Vec => A.ρ C p.1 p.2) (s, x) (1, 0)

private theorem density_deriv_at (x : Vec) (hs : ∀ i, 0 < s + A.d i ^ 2) :
    HasDerivAt (fun t => A.ρ C t x) (A.paramD C s x) s := by
  have hp : HasDerivAt (fun t : ℝ => (t, x)) (1, (0 : Vec)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  exact ((A.density_smooth_at C x hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hp

private theorem paramD_cont (x : Vec) (hs : ∀ i, 0 < s + A.d i ^ 2) :
    ContinuousAt (fun p : ℝ × Vec => A.paramD C p.1 p.2) (s, x) :=
  ((A.density_smooth_at C x hs).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

private theorem near_param {u : ℝ} (hs : ∀ i, 0 < s + A.d i ^ 2) (h : s < u) :
    ∀ᶠ t in 𝓝 s, (∀ i, 0 < t + A.d i ^ 2) ∧ t < u := by
  refine Eventually.and (eventually_all.mpr fun i => ?_) (gt_mem_nhds h)
  exact (continuousAt_id.add continuousAt_const).eventually (lt_mem_nhds (hs i))

private theorem paramD_vanish {u : ℝ} (hs : ∀ i, 0 < s + A.d i ^ 2) (h : s < u)
    {x : Vec} (hx : 1 ≤ A.q u x) : A.paramD C s x = 0 := by
  apply (A.density_deriv_at C x hs).unique
  apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [A.near_param hs h] with t ht
  have hq : A.q u x ≤ A.q t x := by
    apply Finset.sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_left (sq_nonneg _) (ht.1 i) (add_le_add_left ht.2.le _)
  exact (congrArg (A.w t * ·) (C.outside (hx.trans hq))).trans (mul_zero _)

/-- Differentiate the confocal pairing against a locally integrable scalar field.
The parameter neighborhood is two-sided even at the initial ellipsoid. -/
theorem deriv_pair (g : Vec → ℝ) (hg : LocallyIntegrable g volume) (hs : 0 ≤ s) :
    HasDerivAt (fun t => ∫ x, A.ρ C t x * g x) (∫ x, A.rate C s x * g x) s := by
  let K := closure {x | A.q (s + 1) x < 1}
  have hK : IsCompact K := A.compact_sublevel (by linarith)
  obtain ⟨a, b, _, hJ, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (A.near_param (A.denom hs) (lt_add_one s))
  have hc : ContinuousOn (fun p : ℝ × Vec => A.paramD C p.1 p.2) (Icc a b ×ˢ K) := by
    rintro ⟨t, x⟩ h
    exact (A.paramD_cont C x (hsub h.1).1).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  let B := K.indicator (fun x => M * ‖g x‖)
  have hB : Integrable B := (integrable_indicator_iff hK.measurableSet).mpr
    ((hg.integrableOn_isCompact hK).norm.const_mul M)
  have hbound (x : Vec) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖A.paramD C t x * g x‖ ≤ B x := by
    unfold B
    rw [norm_mul]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hM (t, x) ⟨ht, hx⟩) (norm_nonneg _)
    · have hq : 1 ≤ A.q (s + 1) x := le_of_not_gt fun h => hx (subset_closure h)
      rw [indicator_of_notMem hx, A.paramD_vanish C (hsub ht).1 (hsub ht).2 hq,
        norm_zero, zero_mul]
  have hD : Continuous (A.paramD C s) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (A.paramD_cont C x (A.denom hs)).comp (f := fun y => (s, y)) (by fun_prop)
  have he : A.paramD C s = A.rate C s := by
    funext x
    exact (A.density_deriv_at C x (A.denom hs)).unique (A.ρ_deriv C x hs)
  rw [← he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => A.ρ C t x * g x) (F' := fun t x => A.paramD C t x * g x)
    hJ (.of_forall fun t =>
      (A.density_cont C t).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (hg.integrable_smul_left_of_hasCompactSupport (A.density_cont C s) (A.ρ_supp C hs))
    (hD.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall hbound) hB (.of_forall fun x _ ht =>
      (A.density_deriv_at C x (hsub ht).1).mul_const (g x))).2

/-- The integral of the compactly supported flux divergence is zero. -/
theorem integral_rate_eq_zero (hs : 0 ≤ s) : (∫ x, A.rate C s x) = 0 := by
  have hi (i : Fin 3) : Integrable (D i (A.V C s i)) :=
    (reg i (A.V_smooth C s i)).continuous.integrable_of_hasCompactSupport
      (supp i (A.V_supp C hs i))
  have hz (i : Fin 3) : (∫ x, D i (A.V C s i) x) = 0 := by
    have he := FullSpace.by_parts (g := fun _ => (1 : ℝ))
      (A.V_smooth C s i) contDiff_const (A.V_supp C hs i) i
    have hc : D i (fun _ => (1 : ℝ)) = 0 := by
      funext x
      simp [D]
    simpa [hc] using he.symm
  unfold rate
  rw [integral_neg, integral_finsetSum _ (fun i _ => hi i)]
  simp [hz]

/-- The weight exactly compensates for the expanding ellipsoid's volume. -/
theorem mass_eq (hs : 0 ≤ s) : (∫ x, A.ρ C s x) = ∫ x, A.ρ C 0 x := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 s) :
      HasDerivAt (fun u => ∫ x, A.ρ C u x) 0 t := by
    rw [uIcc_of_le hs] at ht
    simpa [A.integral_rate_eq_zero C ht.1] using
      A.deriv_pair C (fun _ => 1) continuous_const.locallyIntegrable ht.1
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const]
  simp

/-- The squared density has total integral equal to its initial value
times the confocal weight. This follows by conserving mass for the squared cutoff. -/
theorem integral_sq_density (hs : 0 ≤ s) :
    (∫ x, A.ρ C s x ^ 2) = A.w s * ∫ x, A.ρ C 0 x ^ 2 := by
  let C₂ : Cut :=
    { χ := fun q => C.χ q * C.χ q
      r := C.r
      smooth := C.smooth.mul C.smooth
      range := fun q => ⟨mul_self_nonneg _,
        (mul_le_of_le_one_left (C.range q).1 (C.range q).2).trans (C.range q).2⟩
      inside := fun h => by rw [C.inside h, one_mul]
      outside := fun h => by rw [C.outside h, zero_mul] }
  have he (t : ℝ) : (∫ x, A.ρ C t x ^ 2) = A.w t * ∫ x, A.ρ C₂ t x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ρ, C₂]
    ring
  rw [he, he, A.mass_eq C₂ hs, A.w_zero, one_mul]

/-- Cauchy–Schwarz with the exact density norm at parameter s. -/
theorem pair_bound (g : Vec → ℝ) (hg : MemLp g 2 volume) (hs : 0 ≤ s) :
    |∫ x, A.ρ C s x * g x| ≤
      Real.sqrt (A.w s * ∫ x, A.ρ C 0 x ^ 2) * ‖hg.toLp g‖ := by
  have hρ : MemLp (A.ρ C s) 2 volume :=
    (A.density_cont C s).memLp_of_hasCompactSupport (A.ρ_supp C hs)
  have hn : ‖hρ.toLp (A.ρ C s)‖ ^ 2 = ∫ x, A.ρ C s x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hρ.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, sq]
  have he : (∫ x, A.ρ C s x * g x) = ⟪hρ.toLp (A.ρ C s), hg.toLp g⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hρ.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]
  rw [he, ← A.integral_sq_density C hs, ← hn, Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-- The expanding confocal density pairs to zero at infinity against every L² field. -/
theorem pair_limit (g : Vec → ℝ) (hg : MemLp g 2 volume) :
    Tendsto (fun s => ∫ x, A.ρ C s x * g x) atTop (𝓝 0) := by
  have hw : Tendsto A.w atTop (𝓝 0) := by
    simpa [w] using (weight_limit A.a A.b A.c).neg
  have hlim := (hw.mul_const (∫ x, A.ρ C 0 x ^ 2)).sqrt.mul_const ‖hg.toLp g‖
  rw [zero_mul, Real.sqrt_zero, zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [Real.norm_eq_abs]
  exact A.pair_bound C g hg hs

/-- A smooth cutoff equal to one for q below one half gives positive
conserved mass for every choice of positive semiaxes. -/
theorem exists_positive_mass : ∃ C : Cut, ∀ s ≥ 0, 0 < ∫ x, A.ρ C s x := by
  let C₀ : Cut :=
    { χ := fun q => Real.smoothTransition (2 * (1 - q))
      r := 1 / 2
      smooth := Real.smoothTransition.contDiff.comp (by fun_prop)
      range := fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      inside := fun h => Real.smoothTransition.one_of_one_le (by linarith)
      outside := fun h => Real.smoothTransition.zero_of_nonpos (by linarith) }
  refine ⟨C₀, fun s hs => ?_⟩
  rw [A.mass_eq C₀ hs]
  refine (A.density_cont C₀ 0).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (A.ρ_supp C₀ le_rfl) ?_ (x := 0) ?_
  · intro x
    rw [Pi.zero_apply, ρ, A.w_zero, one_mul]
    exact (C₀.range _).1
  · have hq : A.q 0 0 < C₀.r := by norm_num [q, C₀]
    rw [ρ, A.w_zero, C₀.inside hq, one_mul]
    exact one_ne_zero

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
