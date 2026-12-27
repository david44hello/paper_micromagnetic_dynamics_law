-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Cutoff
public import MicromagneticDynamicsLaw.DynamicsBox

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-! ## Scaled smooth tests and uniform gradient estimates -/

section

/-- A smooth cutoff adapted to square boxes. The plane uses the maximum norm. -/
def bump : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩

def radius (n : ℕ) : ℝ := n + 1

theorem radius_ge (n : ℕ) : 1 ≤ radius n := by unfold radius; simp
theorem radius_pos (n : ℕ) : 0 < radius n := zero_lt_one.trans_le (radius_ge n)

def cut (n : ℕ) (p : Plane) := bump ((radius n)⁻¹ • p)

theorem cut_contDiff (n : ℕ) : ContDiff ℝ 1 (cut n) :=
  bump.contDiff.comp (f := fun p : Plane => (radius n)⁻¹ • p) (by fun_prop)

theorem cut_bound (n : ℕ) (p : Plane) : |cut n p| ≤ 1 := by
  unfold cut
  rw [abs_of_nonneg bump.nonneg]
  exact bump.le_one

theorem cut_zero (n : ℕ) {p : Plane} (hp : 2 * radius n ≤ ‖p‖) : cut n p = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (radius_pos n),
    ← div_eq_inv_mul, le_div_iff₀ (radius_pos n)]
  exact hp

theorem cut_one (n : ℕ) {p : Plane} (hp : ‖p‖ ≤ radius n) : cut n p = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (radius_pos n), ← div_eq_inv_mul]
  exact (div_le_one (radius_pos n)).mpr hp

theorem cut_eventually (p : Plane) : ∀ᶠ n in atTop, ‖p‖ < radius n := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖p‖
  filter_upwards [eventually_ge_atTop N] with n hn
  exact lt_trans hN ((Nat.cast_le.mpr hn).trans_lt (lt_add_one _))

theorem cut_tendsto (p : Plane) : Tendsto (fun n => cut n p) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((cut_eventually p).mono fun n h => (cut_one n h.le).symm)

/-- The gradient vanishes off the transition annulus. -/
theorem D_cut_zero (n : ℕ) {p : Plane} (v : Plane)
    (hp : ‖p‖ < radius n ∨ 2 * radius n < ‖p‖) : D v (cut n) p = 0 := by
  unfold D
  rcases hp with hl | hr
  · have he : cut n =ᶠ[𝓝 p] fun _ => (1 : ℝ) :=
      eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hl)
        fun _ h => cut_one n (le_of_lt h)
    rw [he.fderiv_eq]
    simp
  · have he : cut n =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hr)
        fun _ h => cut_zero n (le_of_lt h)
    rw [he.fderiv_eq]
    simp

theorem D_cut (n : ℕ) (v p : Plane) :
    D v (cut n) p = (radius n)⁻¹ * D v bump ((radius n)⁻¹ • p) := by
  let L := (radius n)⁻¹ • (ContinuousLinearMap.id ℝ Plane)
  change fderiv ℝ (bump ∘ L) p v = _
  rw [fderiv_comp p (bump.contDiff (n := 1) |>.differentiable (by simp) _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ bump _ ((radius n)⁻¹ • v) = _
  rw [map_smul, smul_eq_mul]
  rfl

theorem D_cut_bound (v : Plane) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n p, |D v (cut n) p| ≤ C / radius n := by
  have hc : Continuous (D v bump) :=
    ((bump.contDiff (n := 1)).continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M, hM⟩ := (bump.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v :
    IsCompact (tsupport (D v bump))).exists_bound_of_continuousOn hc.continuousOn
  have h (p : Plane) : |D v bump p| ≤ max M 0 := by
    by_cases hp : p ∈ tsupport (D v bump)
    · rw [← Real.norm_eq_abs]
      exact (hM _ hp).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]
      exact le_max_right _ _
  refine ⟨max M 0, le_max_right _ _, fun n p => ?_⟩
  rw [D_cut, abs_mul, abs_inv, abs_of_pos (radius_pos n), ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (h _) (radius_pos n).le

/-- The weights 1, x and y have at most this growth. -/
def LinearGrowth (w : Plane → ℝ) := ∀ p, |w p| ≤ 1 + ‖p‖

theorem D_cut_weight_bound {w : Plane → ℝ} (hw : LinearGrowth w) (v : Plane) :
    ∃ C : ℝ, ∀ n p, |w p * D v (cut n) p| ≤ C := by
  obtain ⟨M,hM,h⟩ := D_cut_bound v
  refine ⟨3*M, fun n p => ?_⟩
  by_cases hp : 2 * radius n < ‖p‖
  · rw [D_cut_zero n v (.inr hp), mul_zero, abs_zero]
    positivity
  have hw' : |w p| ≤ 3 * radius n := by
    linarith [hw p, radius_ge n]
  rw [abs_mul]
  calc
    _ ≤ 3 * radius n * (M / radius n) :=
      mul_le_mul hw' (h n p) (abs_nonneg _) (by have := radius_pos n; positivity)
    _ = 3 * M := by field_simp [(radius_pos n).ne']

def square (n : ℕ) : Box where
  a := -(2 * radius n)
  b := 2 * radius n
  c := -(2 * radius n)
  d := 2 * radius n
  hx := by linarith [radius_pos n]
  hy := by linarith [radius_pos n]

theorem outside_square {n : ℕ} {p : Plane} (hp : p ∉ (square n).base) :
    2 * radius n < ‖p‖ := by
  contrapose! hp
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hp
  exact hp

end

/-! ## The compactly supported identity -/

section

theorem slab_to_square (n : ℕ) (h : ℝ) {f : Space → ℝ}
    (hf : ∀ p, 2 * radius n < ‖p.2‖ → f p = 0) :
    (∫ p in slab h, f p) = ∫ p in (square n).cell h, f p := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := (square n).cell h) (t := slab h)
    (measurableSet_Icc.prod MeasurableSet.univ)
    (fun _ hp => ⟨hp.1, mem_univ _⟩)
  exact fun p hp => hf p (outside_square (fun h' => hp.2 ⟨hp.1.1, h'⟩))

theorem cut_faceX (n : ℕ) (h : ℝ) (w : Plane → ℝ) (f : Event → ℝ) (t : ℝ) :
    (square n).jumpX h (lift (cut n * w) * f) t = 0 := by
  have ha (y : ℝ) : cut n ((square n).a,y) = 0 := by
    apply cut_zero
    rw [Prod.norm_def]
    exact le_trans (by simp [square, abs_of_pos (radius_pos n)]) (le_max_left _ _)
  have hb (y : ℝ) : cut n ((square n).b,y) = 0 := by
    apply cut_zero
    rw [Prod.norm_def]
    exact le_trans (by simp [square, abs_of_pos (radius_pos n)]) (le_max_left _ _)
  simp [Box.jumpX, lift, ha, hb]

theorem cut_faceY (n : ℕ) (h : ℝ) (w : Plane → ℝ) (f : Event → ℝ) (t : ℝ) :
    (square n).jumpY h (lift (cut n * w) * f) t = 0 := by
  have hc (x : ℝ) : cut n (x,(square n).c) = 0 := by
    apply cut_zero
    rw [Prod.norm_def]
    exact le_trans (by simp [square, abs_of_pos (radius_pos n)]) (le_max_right _ _)
  have hd (x : ℝ) : cut n (x,(square n).d) = 0 := by
    apply cut_zero
    rw [Prod.norm_def]
    exact le_trans (by simp [square, abs_of_pos (radius_pos n)]) (le_max_right _ _)
  simp [Box.jumpY, lift, hc, hd]

def Current.error (J : Current) (w : Plane → ℝ) (n : ℕ) (p : Event) :=
  (w p.2.2 * D ex (cut n) p.2.2) * J.jx p + (w p.2.2 * D ey (cut n) p.2.2) * J.jy p

theorem Current.source_cut (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w)
    (n : ℕ) (p : Event) :
    J.source (cut n * w) p = cut n p.2.2 * J.source w p + J.error w n p := by
  have hd (v q : Plane) : D v (cut n * w) q =
      cut n q * D v w q + w q * D v (cut n) q := by
    unfold D
    rw [fderiv_mul ((cut_contDiff n).differentiable (by simp) q) (hw.differentiable (by simp) q)]
    rfl
  unfold source error
  rw [hd, hd]
  ring

theorem Current.cut_source_integral (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w)
    (n : ℕ) (h t : ℝ) :
    (∫ p in slab h, J.source (cut n * w) (t,p)) =
      ∫ p in (square n).cell h, J.source (cut n * w) (t,p) := by
  apply slab_to_square
  intro p hp
  rw [J.source_cut hw, cut_zero n hp.le]
  simp [error, D_cut_zero n ex (.inr hp), D_cut_zero n ey (.inr hp)]

theorem Current.cut_law (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w)
    (n : ℕ) (h t : ℝ) :
    HasDerivAt (J.moment (volume.restrict (slab h)) (cut n * w))
      (∫ p in slab h, J.source (cut n * w) (t,p)) t := by
  have he : J.moment (volume.restrict (slab h)) (cut n * w) =
      J.moment (volume.restrict ((square n).cell h)) (cut n * w) := by
    funext r
    apply slab_to_square
    intro p hp
    simp [cut_zero n hp.le]
  rw [he, J.cut_source_integral hw]
  have hw' : ContDiff ℝ 1 (cut n * w) := (cut_contDiff n).mul hw
  simpa only [cut_faceX, cut_faceY, sub_zero] using J.cell_law (square n) h hw' t

theorem Current.cut_difference (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w)
    (n : ℕ) (h a b : ℝ) :
    J.moment (volume.restrict (slab h)) (cut n * w) b -
    J.moment (volume.restrict (slab h)) (cut n * w) a =
    ∫ t in a..b, ∫ p in slab h, J.source (cut n * w) (t,p) := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => J.cut_law hw n h t)
  simp_rw [J.cut_source_integral hw n h]
  have hw' : ContDiff ℝ 1 (cut n * w) := (cut_contDiff n).mul hw
  exact (continuous_parametric_integral_of_continuous
    (f := fun t p => J.source (cut n * w) (t,p))
    (J.source_cont hw') ((square n).compact h)).intervalIntegrable a b

end

/-! ## Removing the cutoff in space-time -/

section

abbrev window (h a b : ℝ) : Measure Event :=
  (volume.restrict (Icc a b)).prod (volume.restrict (slab h))

/-- The boundary term is supported on the transition annulus and vanishes at each fixed point. -/
theorem Current.error_zero (J : Current) (w : Plane → ℝ) (n : ℕ) (p : Event)
    (hp : ‖p.2.2‖ < radius n ∨ 2 * radius n < ‖p.2.2‖) :
    J.error w n p = 0 := by
  simp [error, D_cut_zero n ex hp, D_cut_zero n ey hp]

theorem Current.error_cont (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w)
    (n : ℕ) : Continuous (J.error w n) := by
  have hd (v : Plane) : Continuous (D v (cut n)) :=
    ((cut_contDiff n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hx := J.cx.continuous
  have hy := J.cy.continuous
  have hc := hw.continuous
  unfold error
  fun_prop

theorem Current.error_majorant (J : Current) {w : Plane → ℝ} (hg : LinearGrowth w)
    {ν : Measure Event} (hx : Integrable J.jx ν) (hy : Integrable J.jy ν) :
    ∃ g : Event → ℝ, Integrable g ν ∧ ∀ n p, ‖J.error w n p‖ ≤ g p := by
  obtain ⟨A,hA⟩ := D_cut_weight_bound hg ex
  obtain ⟨B,hB⟩ := D_cut_weight_bound hg ey
  refine ⟨_, (hx.norm.const_mul A).add (hy.norm.const_mul B), fun n p => ?_⟩
  unfold error
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Real.norm_eq_abs, Pi.add_apply, ← abs_mul (w _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (hA n _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hB n _) (abs_nonneg _))

/-- Space-time L¹ of the current alone suffices for the absolute boundary error to vanish. -/
theorem Current.error_limit (J : Current) {w : Plane → ℝ} (hw : ContDiff ℝ 1 w)
    (hg : LinearGrowth w) {ν : Measure Event} (hx : Integrable J.jx ν) (hy : Integrable J.jy ν) :
    (∀ n, Integrable (J.error w n) ν) ∧
    Tendsto (fun n => ∫ p, |J.error w n p| ∂ν) atTop (𝓝 0) := by
  obtain ⟨g,hi,hb⟩ := J.error_majorant hg hx hy
  refine ⟨fun n => hi.mono' (J.error_cont hw n).aestronglyMeasurable
    (Eventually.of_forall (hb n)), ?_⟩
  have hh (p : Event) : Tendsto (fun n => |J.error w n p|) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eventually p.2.2] with n hn
    rw [J.error_zero w n p (.inl hn), abs_zero]
  have h := tendsto_integral_of_dominated_convergence (F := fun n p => |J.error w n p|)
    (f := fun _ => (0 : ℝ)) g (fun n => (J.error_cont hw n).abs.aestronglyMeasurable) hi
    (fun n => Eventually.of_forall fun p => by simpa using hb n p) (Eventually.of_forall hh)
  simpa only [integral_zero] using h

theorem cut_integrals {ν : Measure Event} {f : Event → ℝ} (hf : Integrable f ν) :
    (∀ n, Integrable (fun p => cut n p.2.2 * f p) ν) ∧
    Tendsto (fun n => ∫ p, cut n p.2.2 * f p ∂ν) atTop (𝓝 (∫ p, f p ∂ν)) := by
  have hc (n : ℕ) : Continuous (fun p : Event => cut n p.2.2) :=
    (cut_contDiff n).continuous.comp (continuous_snd.comp continuous_snd)
  have hm (n : ℕ) : AEStronglyMeasurable (fun p => cut n p.2.2 * f p) ν :=
    (hc n).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂ν, ‖cut n p.2.2 * f p‖ ≤ ‖f p‖ := by
    filter_upwards with p
    rw [norm_mul, Real.norm_eq_abs (cut n _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_bound _ _)
  refine ⟨fun n => hf.norm.mono' (hm n) (hb n),
    tendsto_integral_of_dominated_convergence _ hm hf.norm hb ?_⟩
  filter_upwards with p
  simpa using (cut_tendsto p.2.2).mul (tendsto_const_nhds (x := f p))

theorem window_integral {h a b : ℝ} (hab : a ≤ b) {f : Event → ℝ}
    (hf : Integrable f (window h a b)) :
    (∫ p, f p ∂window h a b) = ∫ t in a..b, ∫ p in slab h, f (t,p) := by
  rw [integral_prod _ hf, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- The weighted slab identity between two times, after removal of all cutoffs. -/
theorem Current.slab_difference (J : Current) {h a b : ℝ} (hab : a ≤ b)
    {w : Plane → ℝ} (hw : ContDiff ℝ 1 w) (hg : LinearGrowth w)
    (ha : IntegrableOn (fun p => w p.2 * J.q (a,p)) (slab h))
    (hb : IntegrableOn (fun p => w p.2 * J.q (b,p)) (slab h))
    (hx : Integrable J.jx (window h a b)) (hy : Integrable J.jy (window h a b))
    (hs : Integrable (J.source w) (window h a b)) :
    J.moment (volume.restrict (slab h)) w b - J.moment (volume.restrict (slab h)) w a =
      ∫ t in a..b, ∫ p in slab h, J.source w (t,p) := by
  obtain ⟨he, hlim⟩ := J.error_limit hw hg hx hy
  obtain ⟨hf, hflux⟩ := cut_integrals hs
  rw [← window_integral hab hs]
  refine Cutoff.moment_limit _ _ ha hb (fun n p => cut n p.2)
    (fun n => (cut_contDiff n).continuous.measurable.comp measurable_snd)
    (fun n p => cut_bound n p.2) (fun p => cut_tendsto p.2) _
    (fun n => ∫ p, J.error w n p ∂window h a b) _ _ hflux
    (fun _ => abs_integral_le_integral_abs) hlim ?_
  intro n
  have hi : Integrable (J.source (cut n * w)) (window h a b) := by
    simp_rw [show J.source (cut n * w) = _ from funext (J.source_cut hw n)]
    exact (hf n).add (he n)
  have eq := J.cut_difference hw n h a b
  rw [← window_integral hab hi] at eq
  unfold moment at eq
  simp only [Pi.mul_apply, mul_assoc, J.source_cut hw n, integral_add (hf n) (he n)] at eq
  exact eq

end

end MicromagneticDynamicsLaw.Dynamics
