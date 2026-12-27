-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressMaterial

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-! ## Compact first variations of the actual energy

The density is an ambient extension in the spin variable. Differentiation
along an affine increment with tangent velocity computes its tangent variation.
-/

variable {F : Film} {L : Flow F} {e : Density} {Q : Interaction F} {ref c B : Vec}
    {pin : Field F.μ} {t : ℝ} {η : Space → Vec}

theorem jet_add_smul {p : Space} {f : Space → Vec}
    (hf : DifferentiableAt ℝ f p) (hη : DifferentiableAt ℝ η p) (r : ℝ) :
    jet (f + r • η) p = jet f p + r • jet η p := by
  have hd (w : Space) : D w (f + r • η) p = D w f p + r • D w η p := by
    rw [D,fderiv_add hf (hη.const_smul r),fderiv_const_smul hη]
    rfl
  simp only [jet,hd,Pi.add_apply,Pi.smul_apply,Prod.mk_add_mk,Prod.smul_mk]

set_option synthInstance.maxHeartbeats 80000 in
theorem Material.affine (H : Material F.h e ref) (hS : F.S = slab F.h)
    (hd : SpatialDecay F t ref) (ht : 0 ≤ t) (hη : Admissible F.S (profile F t) η) :
    HasDerivAt (fun r : ℝ => ∫ p, density e (profile F t + r • η) p ∂F.μ)
      (∫ p, variation e (profile F t) η p ∂F.μ) 0 := by
  let f := profile F t
  let V (r : ℝ) := variation e (f + r • η) η
  obtain ⟨C,hC,hb⟩ := H.growth
  let b (p : Space) := C * (1 + (‖jet f p - base ref‖ + ‖jet η p‖)) * ‖jet η p‖
  have hJ : ContinuousOn (jet f) F.S := (profile_jet ht).snd
  have hE := jet_cont hη.regular
  have hi : Integrable b F.μ := by
    obtain ⟨R,hR⟩ := hη.bounded
    apply patch_integrable hS _ (R := R)
    · intro p hp
      simp [b,jet_zero hR hp]
    · exact (continuousOn_const.mul (continuousOn_const.add
        ((hJ.sub continuousOn_const).norm.add hE.norm))).mul hE.norm
  have hv : V 0 = variation e (profile F t) η := by simp [V,f]
  have hm : AEStronglyMeasurable (V 0) F.μ := by
    rw [hv]
    exact (H.test_integrable hS ht hη).aestronglyMeasurable
  have he (p : Space) (hp : p ∈ F.S) (r : ℝ) :
      jet (f + r • η) p = jet f p + r • jet η p :=
    jet_add_smul ((profile_regular ht hp).differentiableAt (by norm_num))
      ((hη.regular p hp).differentiableAt (by simp)) r
  have h0 : Integrable (density e (f + (0:ℝ) • η)) F.μ := by
    simpa only [zero_smul,add_zero] using H.energy hd ht
  have hc (r : ℝ) : ContinuousOn (density e (f + r • η)) F.S := by
    have hj : ContinuousOn (jet (f + r • η)) F.S := by
      apply (hJ.add ((continuousOn_const (c := r)).smul hE)).congr
      intro p hp
      exact he p hp r
    exact H.value.comp (continuousOn_fst.prodMk hj) (fun _ hp => ⟨(F.sub hp).1,mem_univ _⟩)
  have bound : ∀ᵐ p ∂F.μ, ∀ r ∈ Metric.ball (0:ℝ) 1, ‖V r p‖ ≤ b p := by
    filter_upwards [ae_restrict_mem F.measurable] with p hp r hr
    rw [Metric.mem_ball,dist_zero_right] at hr
    have hl : ‖jet (f + r • η) p - base ref‖ ≤ ‖jet f p - base ref‖ + ‖jet η p‖ := by
      rw [he p hp,add_sub_right_comm]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.le
    refine ((differential e (f + r • η) p).le_opNorm (jet η p)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (hb _ (F.sub hp).1 _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hl) hC)
  have diff : ∀ᵐ p ∂F.μ, ∀ r ∈ Metric.ball (0:ℝ) 1,
      HasDerivAt (fun a : ℝ => density e (f + a • η) p) (V r p) r := by
    filter_upwards [ae_restrict_mem F.measurable] with p hp r _
    have hj : HasDerivAt (fun a : ℝ => jet (f + a • η) p) (jet η p) r := by
      simp_rw [he p hp]
      simpa using (((hasDerivAt_id' r).smul_const (jet η p)).const_add (jet f p))
    exact (H.diff _ (F.sub hp).1 _).hasFDerivAt.comp_hasDerivAt r hj
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r : ℝ => density e (f + r • η)) (Metric.ball_mem_nhds (0:ℝ) one_pos)
    (Eventually.of_forall fun r => (hc r).aestronglyMeasurable F.measurable) h0 hm bound hi diff).2
  rw [hv] at h
  exact h

theorem excess_add_smul (hm : MemLp (deviation F t ref) 2 F.μ) (hη : MemLp η 2 F.μ) (r : ℝ) :
    excess F ref (profile F t + r • η) = excess F ref (profile F t) + r • hη.toLp _ := by
  have hu : excess F ref (profile F t) = hm.toLp _ := excess_eq hm
  have he : (hm.toLp _ + r • hη.toLp _ : Field F.μ) =ᵐ[F.μ]
      fun p => (profile F t + r • η) p - ref := by
    filter_upwards [Lp.coeFn_add (hm.toLp _) (r • hη.toLp _),
      Lp.coeFn_smul r (hη.toLp _),hm.coeFn_toLp,hη.coeFn_toLp] with p ha hs hm' hη'
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,hm',hη',Pi.add_apply,Pi.smul_apply]
    exact (add_sub_right_comm _ _ _).symm
  have h := (Lp.memLp _).ae_eq he
  rw [hu,excess_eq h]
  exact Lp.ext (h.coeFn_toLp.trans he.symm)

theorem interaction_affine (hm : MemLp (deviation F t ref) 2 F.μ)
    (hQ : Q.Regular (excess F ref (profile F t))) (hη : MemLp η 2 F.μ) :
    HasDerivAt (fun r : ℝ => Q.value (excess F ref (profile F t + r • η)))
      (∫ p, ⟪Q.source (excess F ref (profile F t)) p,η p⟫ ∂F.μ) 0 := by
  let u := excess F ref (profile F t)
  let w := hη.toLp η
  have hd : HasDerivAt (fun r : ℝ => u + r • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u)
  have he : HasFDerivAt Q.value (innerSL ℝ (Q.source u)) (u + (0:ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact hQ
  simp_rw [excess_add_smul hm hη]
  apply (he.comp_hasDerivAt (0:ℝ) hd).congr_deriv
  change ⟪Q.source u,w⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hη.coeFn_toLp] with p hp
  rw [show w p = η p from hp]

theorem reference_affine (hm : Integrable (deviation F t ref) F.μ) (c : Vec)
    (hη : Integrable η F.μ) :
    HasDerivAt (fun r : ℝ => ∫ p, ⟪c,(profile F t + r • η) p - ref⟫ ∂F.μ)
      (∫ p, ⟪c,η p⟫ ∂F.μ) 0 := by
  have he (r : ℝ) : (∫ p, ⟪c,(profile F t + r • η) p - ref⟫ ∂F.μ) =
      (∫ p, ⟪c,deviation F t ref p⟫ ∂F.μ) + r * ∫ p, ⟪c,η p⟫ ∂F.μ := by
    rw [← integral_const_mul,← integral_add (hm.const_inner c) ((hη.const_inner c).const_mul r)]
    apply integral_congr_ae
    filter_upwards with p
    rw [Pi.add_apply,Pi.smul_apply,add_sub_right_comm,inner_add_right,real_inner_smul_right]
    rfl
  simp_rw [he]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (∫ p, ⟪c,η p⟫ ∂F.μ)).const_add
    (∫ p, ⟪c,deviation F t ref p⟫ ∂F.μ))

/-- Compute the compact tangent derivative of the actual sum. The derivative
of the nondecaying linear term uses the L¹ pairing. -/
theorem energy_affine (hS : F.S = slab F.h) (ht : 0 ≤ t) (hd : SpatialDecay F t ref)
    (H : Material F.h e ref) (hQ : Q.Regular (excess F ref (profile F t)))
    (c : Vec) (hη : Admissible F.S (profile F t) η) :
    HasDerivAt (fun r : ℝ => energy F e Q ref c (profile F t + r • η))
      ((∫ p, variation e (profile F t) η p ∂F.μ) +
        ∫ p, ⟪Q.source (excess F ref (profile F t)) p + c,η p⟫ ∂F.μ) 0 := by
  obtain ⟨hi,hm⟩ := test_spaces hS hη
  have hl := H.affine hS hd ht hη
  have hq := interaction_affine (hd.toDecay.square ht) hQ hm
  have hr := reference_affine hd.excess c hi
  apply ((hl.add hq).add hr).congr_deriv
  simp_rw [inner_add_left]
  rw [integral_add (inner_integrable (Lp.memLp _) hm) (hi.const_inner c),add_assoc]

theorem first_iff (hS : F.S = slab F.h) (ht : 0 < t) (hd : SpatialDecay F t ref)
    (H : Material F.h e ref) (hQ : Q.Regular (excess F ref (profile F t)))
    (hη : Admissible F.S (profile F t) η) :
    FirstVariation L t e Q ref c B pin η ↔
      HasDerivAt (fun r : ℝ => energy F e Q ref c (profile F t + r • η))
        (∫ p, ⟪L.internalGradient B pin t p,η p⟫ ∂F.μ) 0 := by
  have he := energy_affine hS ht.le hd H hQ c hη
  exact ⟨fun h => he.congr_deriv (Eq.symm h),fun h => h.unique he⟩

open scoped ContDiff in
/-- Compact tests of the ambient energy extension along smooth tangent
increments suffice for differentiation on the noncompact translation orbit. -/
theorem translation_of_compact_derivatives (hS : F.S = slab F.h) (ht : 0 < t)
    (hd : SpatialDecay F t ref) (H : Material F.h e ref)
    (hf : ∀ p ∈ F.S, ContDiffAt ℝ ∞ (profile F t) p)
    (hi : Q.Invariant hS) (hQ : Q.Regular (excess F ref (profile F t)))
    (hw : ∀ η, Admissible F.S (profile F t) η → (∀ p ∈ F.S, ContDiffAt ℝ ∞ η p) →
      HasDerivAt (fun r : ℝ => energy F e Q ref c (profile F t + r • η))
        (∫ p, ⟪L.internalGradient B pin t p,η p⟫ ∂F.μ) 0) :
    L.Translation (energy F e Q ref c) B pin t := by
  have h : SmoothWeak L t e Q ref c B pin :=
    fun η hη hs => (first_iff hS ht hd H hQ hη).mpr (hw η hη hs)
  exact h.translation hS ht H hd hf hi hQ

end MicromagneticDynamicsLaw.Stress
