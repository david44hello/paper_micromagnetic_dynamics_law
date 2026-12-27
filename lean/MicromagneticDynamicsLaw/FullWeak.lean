-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Stray

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.FullSpace

open Set Real
open scoped ContDiff

abbrev Scalar := Lp (α := Vec) ℝ 2
abbrev Fields := Lp (α := Vec) Vec 2
def e (i : Fin 3) : Vec := EuclideanSpace.single i 1
def D (i : Fin 3) (g : Vec → ℝ) (x : Vec) := fderiv ℝ g x (e i)

theorem reg (i : Fin 3) {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (D i g) :=
  (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const

theorem supp (i : Fin 3) {g : Vec → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (D i g) := hg.fderiv_apply (𝕜 := ℝ) (e i)

/-- Testing after translating the test function in the normal direction. -/
theorem test_deriv (u : Scalar) {g : Vec → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (a : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, g (x + s • e 2) * u x)
      (∫ x, D 2 g (x + a • e 2) * u x) a := by
  have hr := (reg 2 hg).continuous
  have hk := supp 2 hc
  let K := (fun p : Vec × ℝ => p.1 - p.2 • e 2) ''
    (tsupport (D 2 g) ×ˢ Icc (a-1) (a+1))
  have hK : IsCompact K := (IsCompact.prod hk isCompact_Icc).image (by fun_prop)
  have hi := (Lp.memLp u).locallyIntegrable (by norm_num)
  have h1 (s : ℝ) : Integrable (fun x => g (x + s • e 2) * u x) :=
    hi.integrable_smul_left_of_hasCompactSupport (hg.continuous.comp (Homeomorph.addRight _).continuous)
      (hc.comp_homeomorph (Homeomorph.addRight _))
  have h2 : Integrable (fun x => D 2 g (x + a • e 2) * u x) :=
    hi.integrable_smul_left_of_hasCompactSupport (hr.comp (Homeomorph.addRight _).continuous)
      (hk.comp_homeomorph (Homeomorph.addRight _))
  obtain ⟨C,hC⟩ := (hk : IsCompact (tsupport (D 2 g))).exists_bound_of_continuousOn hr.continuousOn
  let b := K.indicator (fun x => max C 0 * ‖u x‖)
  have hb : Integrable b := (integrable_indicator_iff hK.measurableSet).mpr
    ((hi.integrableOn_isCompact hK).norm.const_mul _)
  have hle (x : Vec) (s : ℝ) (hs : s ∈ Icc (a-1) (a+1)) :
      ‖D 2 g (x + s • e 2) * u x‖ ≤ b x := by
    unfold b
    rw [norm_mul]
    by_cases hp : x + s • e 2 ∈ tsupport (D 2 g)
    · have hx : x ∈ K := ⟨(x+s • e 2,s),⟨hp,hs⟩,add_sub_cancel_right _ _⟩
      rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right ((hC _ hp).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hp,norm_zero,zero_mul]
      exact indicator_nonneg (fun x _ => mul_nonneg (le_max_right _ _) (norm_nonneg _)) _
  have hd (x : Vec) (s : ℝ) (_ : s ∈ Icc (a-1) (a+1)) :
      HasDerivAt (fun t : ℝ => g (x + t • e 2) * u x) (D 2 g (x + s • e 2) * u x) s := by
    have he : HasDerivAt (fun t : ℝ => x + t • e 2) (e 2) s := by
      simpa using ((hasDerivAt_id' s).smul_const (e 2)).const_add x
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s he).mul_const _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => g (x + s • e 2) * u x) (F' := fun s x => D 2 g (x + s • e 2) * u x)
    (Icc_mem_nhds (show a-1 < a by linarith) (show a < a+1 by linarith))
    (.of_forall fun s => (h1 s).aestronglyMeasurable) (h1 a)
    h2.aestronglyMeasurable (.of_forall hle) hb (.of_forall hd)).2

/-- A distributional normal derivative of zero implies translation invariance. -/
theorem test_period (u : Scalar)
    (hu : ∀ g : Vec → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∫ x, D 2 g x * u x) = 0) :
    ∀ᵐ x, u (x + e 2) = u x := by
  have mp := measurePreserving_add_right (volume : Measure Vec) (e 2)
  have hw := ((Lp.memLp u).comp_measurePreserving mp).locallyIntegrable (by norm_num)
  have hi := (Lp.memLp u).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq hw hi
  intro g hg hc
  have hd (a : ℝ) : HasDerivAt (fun s : ℝ => ∫ x, g (x + s • e 2) * u x) 0 a := by
    apply (test_deriv u hg hc a).congr_deriv
    have hs : ContDiff ℝ ∞ (fun x : Vec => g (x + a • e 2)) :=
      hg.comp (contDiff_id.add contDiff_const)
    have hD : D 2 (fun x : Vec => g (x + a • e 2)) = fun x => D 2 g (x + a • e 2) := by
      funext x
      have h := (hg.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (a • e 2))
      exact congrArg (fun A : Vec →L[ℝ] ℝ => A (e 2)) h.fderiv
    have he := hu _ hs (hc.comp_homeomorph (Homeomorph.addRight _))
    rwa [hD] at he
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) (-1) 0
  rw [← mp.integral_comp (MeasurableEquiv.addRight _).measurableEmbedding
    (fun x => g (x + (-1:ℝ) • e 2) * u x)] at he
  simpa [smul_eq_mul] using he

/-- A weakly normal-independent scalar in L² of full space vanishes. -/
theorem test_zero (u : Scalar)
    (hu : ∀ g : Vec → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∫ x, D 2 g x * u x) = 0) :
    u = 0 := by
  let d := e 2
  let F (p : Vec) := arctan (p 2) * ‖u p‖^2
  have hi : Integrable F ((volume : Measure Vec)) := by
    have hs := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    refine (hs.const_mul (π/2)).mono'
      ((continuous_arctan.measurable.comp (show Measurable (fun p : Vec => p 2) by fun_prop)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).norm.pow 2)) ?_
    filter_upwards with p
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |u p|)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (abs_lt.mpr ⟨by linarith [neg_pi_div_two_lt_arctan (p 2)], arctan_lt_pi_div_two _⟩).le
  have hj : Integrable (fun p => F (p+d)) ((volume : Measure Vec)) :=
    ((measurePreserving_add_right (volume : Measure Vec) d).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hp : ∀ᵐ p ∂(volume : Measure Vec), u (p+d) = u p := test_period u hu
  have he : ∀ᵐ p ∂(volume : Measure Vec), 0 ≤ F (p+d) - F p := by
    filter_upwards [hp] with p h
    unfold F
    rw [h, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (arctan_strictMono.monotone
      (show p 2 ≤ (p+d) 2 by simp [d,e,EuclideanSpace.single]))) (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae he (hj.sub hi)).mp (by
    rw [integral_sub hj hi]
    exact sub_eq_zero.mpr ((measurePreserving_add_right (volume : Measure Vec) d).integral_comp
      (MeasurableEquiv.addRight d).measurableEmbedding F))
  apply Lp.ext
  filter_upwards [hp, hz, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure Vec))] with p h h0 hw
  change F (p+d) - F p = 0 at h0
  have ha : arctan (p 2) < arctan ((p+d) 2) :=
    arctan_strictMono (show p 2 < (p+d) 2 by simp [d,e,EuclideanSpace.single])
  unfold F at h0
  rw [h, ← sub_mul] at h0
  rw [hw, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (sub_pos.mpr ha).ne'))

end MicromagneticDynamicsLaw.FullSpace
