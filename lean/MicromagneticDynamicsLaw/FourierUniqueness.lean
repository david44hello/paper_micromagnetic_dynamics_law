-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierHarmonic
public import MicromagneticDynamicsLaw.FourierIdentification

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

open Metric Smooth

/-- A product approximate identity on the plane with its maximum norm. -/
def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

def bumpTest (n : ℕ) : Smooth :=
  ⟨(bump n).normed volume, (bump n).contDiff_normed, (bump n).hasCompactSupport_normed⟩

def approximate (n : ℕ) (p q : Plane) :=
  (bump n).normed volume (q.1 - p.1) * (bump n).normed volume (q.2 - p.2)

theorem bump_mass (n : ℕ) (p : Plane) : (∫ q, approximate n p q) = 1 := by
  unfold approximate
  rw [Measure.volume_eq_prod, integral_prod_mul
    (fun x => (bump n).normed volume (x - p.1)) (fun x => (bump n).normed volume (x - p.2))]
  simp only [sub_eq_add_neg, integral_add_right_eq_self, ContDiffBump.integral_normed, one_mul]

theorem bump_support (n : ℕ) (p : Plane) :
    Function.support (approximate n p) ⊆ closedBall p (bump n).rOut := by
  intro q hq
  have h := mul_ne_zero_iff.mp (Function.mem_support.mp hq)
  have h₁ : q.1 - p.1 ∈ ball 0 (bump n).rOut := by
    rw [← (bump n).support_normed_eq (μ := volume)]
    exact h.1
  have h₂ : q.2 - p.2 ∈ ball 0 (bump n).rOut := by
    rw [← (bump n).support_normed_eq (μ := volume)]
    exact h.2
  simp only [mem_ball, dist_zero_right] at h₁ h₂
  rw [mem_closedBall, Prod.dist_eq, dist_eq_norm_sub, dist_eq_norm_sub]
  exact max_le h₁.le h₂.le

theorem bump_bound (n : ℕ) (p q : Plane) :
    |approximate n p q| ≤ 4 / volume.real (closedBall p (bump n).rOut) := by
  have hr : (bump n).rOut ≤ 2 * (bump n).rIn := by simp [bump]; linarith
  have hb (x : ℝ) : (bump n).normed volume x ≤
      2 / volume.real (closedBall (0 : ℝ) (bump n).rOut) := by
    simpa using (bump n).normed_le_div_measure_closedBall_rOut volume 2 hr x
  rcases p with ⟨x,y⟩
  rw [approximate, abs_of_nonneg (mul_nonneg ((bump n).nonneg_normed _)
    ((bump n).nonneg_normed _)), ← closedBall_prod_same, Measure.volume_eq_prod,
    measureReal_prod_prod]
  simp only [Measure.addHaar_real_closedBall_center]
  refine (mul_le_mul (hb _) (hb _) ((bump n).nonneg_normed _) (by positivity)).trans_eq ?_
  rw [div_mul_div_comm]
  norm_num

theorem approximation_ae {f : Plane → ℝ} (hf : LocallyIntegrable f) :
    ∀ᵐ p ∂volume, Tendsto (fun n => ∫ q, approximate n p q * f q) atTop (𝓝 (f p)) := by
  have ht : Tendsto (fun n => (bump n).rOut) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (bump n).rOut_pos⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with p hp
  have hh := hp (fun _ : ℕ => p) _ ht (Eventually.of_forall fun n =>
    mem_closedBall_self (by simpa using (bump n).rOut_pos.le))
  exact tendsto_integral_smul_of_tendsto_average_norm_sub
    (g := fun n => approximate n p) 4 hh
    (Eventually.of_forall fun _ => hf.integrableOn_isCompact (isCompact_closedBall _ _))
    (tendsto_const_nhds.congr (fun _ => (bump_mass _ p).symm))
    (Eventually.of_forall fun n => bump_support n p) (Eventually.of_forall fun n => bump_bound n p)

/-- Distributional Liouville theorem on the plane. Products of smooth compact tests suffice. -/
theorem plane_constant {f g : Plane → ℝ} {C : ℝ}
    (hf : LocallyIntegrable f) (hh : WeakLaplace f)
    (hg : MemLp g 2) (hb : ∀ᵐ p, |f p| ≤ C + |g p|) :
    ∃ c : ℝ, ∀ᵐ p, f p = c := by
  have ht (n : ℕ) (p : Plane) :
      (∫ q, approximate n p q * f q) = smooth f (bumpTest n) (bumpTest n) 0 := by
    rw [← smooth_constant hf hh hg hb (bumpTest n) (bumpTest n) ⟨-p.1,-p.2⟩ 0]
    simp only [smooth, kern, bumpTest, approximate, sub_eq_add_neg]
  obtain ⟨r,hr⟩ := (approximation_ae hf).exists
  refine ⟨f r, ?_⟩
  filter_upwards [approximation_ae hf] with p hp
  simp_rw [ht] at hr hp
  exact tendsto_nhds_unique hp hr

/-- Move the circle coordinate outside the two Euclidean coordinates. -/
def reorder (L : ℝ) : Point L ≃ᵐ AddCircle L × Plane :=
  (cycle L).trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)

theorem reorder_mp (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (reorder L) (μ L) (volume.prod volume) := by
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  exact ((MeasurePreserving.id (volume : Measure (AddCircle L))).prod
    Measure.measurePreserving_swap).comp (cycle_mp L)

theorem plane_pair (L : ℝ) [Fact (0 < L)] (F : Plane → ℝ) :
    (∫ p, F (p.1,p.2.2) ∂μ L) = lateralLength L * ∫ p, F p := by
  have h := (reorder_mp L).integral_comp' (fun p => (fun _ : AddCircle L => (1 : ℝ)) p.1 * F p.2)
  rw [integral_prod_mul (fun _ : AddCircle L => (1 : ℝ)) F, integral_const, smul_eq_mul, mul_one] at h
  simpa only [one_mul] using! h

theorem lift_repr {u : Point L → ℝ} (hm : AEStronglyMeasurable u (μ L))
    (hy : UniformY u) : ∃ f : Plane → ℝ, Measurable f ∧
      ∀ᵐ p ∂μ L, u p = f (p.1,p.2.2) := by
  have h : UniformY (hm.mk u) := by
    intro t
    filter_upwards [hy t, hm.ae_eq_mk, (side_mp t).quasiMeasurePreserving.ae hm.ae_eq_mk]
      with p hp he hs using hs.symm.trans (hp.trans he)
  obtain ⟨g,hg,hg'⟩ := uniform_repr hm.stronglyMeasurable_mk.measurable h
  exact ⟨Function.uncurry g, hg, hm.ae_eq_mk.trans hg'⟩

theorem plane_mem {f : Plane → ℝ} (hm : Measurable f)
    (hf : MemLp (fun p => f (p.1,p.2.2)) 2 (μ L)) : MemLp f 2 volume := by
  have hi : Integrable (fun p : AddCircle L × Plane => f p.2 ^ 2)
      (volume.prod volume) :=
    ((reorder_mp L).integrable_comp_emb (reorder L).measurableEmbedding).mp hf.integrable_sq
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (Integrable.of_comp_snd hi (by exact NeZero.ne _))

/-- Scalar uniqueness input discharged on the periodic cylinder. The
constant plus L² majorant is sufficient for bounded mollifications. -/
theorem liouville (L : ℝ) [Fact (0 < L)] : Liouville L := by
  rintro u hu hy ⟨C,v,hv,hb⟩ hh
  obtain ⟨f,hf,he⟩ := lift_repr hu hy
  let g (p : Plane) := max (|f p| - |C|) 0
  have hg : MemLp g 2 volume := by
    apply plane_mem (L := L) (by unfold g; fun_prop)
    apply hv.of_le (Measurable.aestronglyMeasurable (by unfold g; fun_prop))
    filter_upwards [hb, he] with p hp hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _ : 0 ≤ g _)]
    rw [hq] at hp
    exact max_le (by linarith [le_abs_self C]) (abs_nonneg _)
  have hb' (p : Plane) : |f p| ≤ |C| + |g p| := by
    have h : |f p| - |C| ≤ g p := le_max_left _ _
    linarith [le_abs_self (g p)]
  have hi : LocallyIntegrable f := by
    have hg' := hg.norm.locallyIntegrable (by norm_num)
    refine ((continuous_const (y := |C|)).locallyIntegrable.add hg').mono
      hf.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    exact (hb' p).trans (le_abs_self _)
  have hw : WeakLaplace f := by
    intro φ ψ
    let T (p : Plane) := (deriv (deriv φ.val) p.1 * ψ.val p.2 +
      φ.val p.1 * deriv (deriv ψ.val) p.2) * f p
    have h : lateralLength L * (∫ p, T p) = 0 := by
      rw [← plane_pair]
      refine Eq.trans ?_ (hh φ ψ)
      apply integral_congr_ae
      filter_upwards [he] with p hp
      rw [hp]
      rfl
    exact (mul_eq_zero.mp h).resolve_left measureReal_univ_ne_zero
  obtain ⟨c,hc⟩ := plane_constant hi hw hg (Eventually.of_forall hb')
  have he' : ∀ᵐ p ∂(volume : Measure (AddCircle L)).prod (volume : Measure Plane), f p.2 = c :=
    Measure.quasiMeasurePreserving_snd.ae hc
  refine ⟨c, ?_⟩
  filter_upwards [he, (reorder_mp L).quasiMeasurePreserving.ae he'] with p hp hq using hp.trans hq

end Periodic

end MicromagneticDynamicsLaw.Fourier
