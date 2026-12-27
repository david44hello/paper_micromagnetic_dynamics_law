-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FourierTests
public import MicromagneticDynamicsLaw.Stray

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether Noether.Cylinder
open Noether.TestFamily (axis cover cover_add)
open Real Set
open scoped ContDiff

variable {L : ℝ} [Fact (0 < L)]

/-- A test shifted in the normal direction, in the entire exterior cylinder. -/
def liftZ (g : Test L) (s : ℝ) : Test L where
  val p := g.val (p + cover L ((-s) • axis 2))
  smooth := by
    have hc : ContDiff ℝ ∞ (g.val ∘ cover L) := g.smooth
    exact hc.comp (contDiff_id.add (contDiff_const (c := (-s) • axis 2)))
  compact := g.compact.comp_homeomorph (Homeomorph.addRight _)
  inside _ _ := mem_univ _

omit [Fact (0 < L)] in
theorem liftZ_diff (g : Test L) (s : ℝ) (p : Point L) :
    ((liftZ g s).diff 2).val p = (g.diff 2).path 2 s p := by
  change deriv (fun t : ℝ => g.val ((p + cover L (t • axis 2)) + cover L ((-s) • axis 2))) 0 =
    deriv (fun t : ℝ => g.val ((p + cover L ((-s) • axis 2)) + cover L (t • axis 2))) 0
  congr 1
  funext t
  rw [add_right_comm]

/-- A weakly z-independent L² scalar is invariant under unit translation. -/
theorem vertical_period (u : Scalar (transverse L))
    (hu : ∀ g : Test L, ⟪u, (g.diff 2).elem (transverse L)⟫ = 0) :
    ∀ᵐ p ∂μ L, u (p + cover L (axis 2)) = u p := by
  let mp := right_mp (cover L (axis 2))
  let w := Lp.compMeasurePreserving _ mp u
  have he : w = u := by
    apply (TestFamily.exterior L).separate
    intro φ hφ
    obtain ⟨g, rfl⟩ := TestFamily.mem_exterior.mp hφ
    let f := fun s => slide 2 s (g.elem (transverse L))
    have hd (s : ℝ) : HasDerivAt (fun t => ⟪u, f t⟫) 0 s := by
      have h := g.paired 2 f (fun t => -((liftZ g t).diff 2).elem (transverse L))
        (fun t => slide_ae _ t g) (by
          intro t
          filter_upwards [Lp.coeFn_neg (((liftZ g t).diff 2).elem (transverse L)),
            ((liftZ g t).diff 2).elem_ae (transverse L)] with p hp hq
          rw [hp, Pi.neg_apply, hq, liftZ_diff]) u s
      rwa [inner_neg_right, hu, neg_zero] at h
    have hf : f 0 = g.elem (transverse L) := by
      apply Lp.ext
      exact (slide_ae _ _ _).trans (by
        unfold TestFamily.Test.path
        simp only [neg_zero, zero_smul, TestFamily.cover_zero, add_zero]
        exact (g.elem_ae _).symm)
    have hi := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) 1 0
    rw [hf] at hi
    refine Eq.trans ?_ hi
    change ⟪w, g.elem (transverse L)⟫ = ⟪u, f 1⟫
    rw [L2.inner_def, L2.inner_def]
    rw [← mp.integral_comp (MeasurableEquiv.addRight _).measurableEmbedding
      (fun p => ⟪u p, f 1 p⟫)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving u mp,
      mp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving (g.elem (transverse L))
        (right_mp (cover L ((-(1:ℝ)) • axis 2))))] with p hp hq
    change w p = _ at hp
    change f 1 (p + cover L (axis 2)) = _ at hq
    rw [hp, hq]
    simp [add_assoc, ← cover_add]
  have hw : w =ᵐ[μ L] fun p => u (p + cover L (axis 2)) := Lp.coeFn_compMeasurePreserving _ mp
  rw [he] at hw
  exact hw.symm

/-- The infinite normal extent of the cylinder excludes a nonzero
z-independent L² component. A bounded, strictly increasing weight
makes the equality test strict at every finite z. -/
theorem vertical_zero (u : Scalar (transverse L))
    (hu : ∀ g : Test L, ⟪u, (g.diff 2).elem (transverse L)⟫ = 0) : u = 0 := by
  let d := cover L (axis 2)
  let F (p : Point L) := arctan p.2.2 * ‖u p‖^2
  have hi : Integrable F (μ L) := by
    have hs := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    refine (hs.const_mul (π/2)).mono'
      ((continuous_arctan.measurable.comp measurable_snd.snd).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).norm.pow 2)) ?_
    filter_upwards with p
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |u p|)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (abs_lt.mpr ⟨by linarith [neg_pi_div_two_lt_arctan p.2.2], arctan_lt_pi_div_two _⟩).le
  have hj : Integrable (fun p => F (p+d)) (μ L) :=
    ((right_mp d).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hp : ∀ᵐ p ∂μ L, u (p+d) = u p := vertical_period u hu
  have he : ∀ᵐ p ∂μ L, 0 ≤ F (p+d) - F p := by
    filter_upwards [hp] with p h
    unfold F
    rw [h, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (arctan_strictMono.monotone
      (show p.2.2 ≤ p.2.2+1 by linarith))) (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae he (hj.sub hi)).mp (by
    rw [integral_sub hj hi]
    exact sub_eq_zero.mpr ((right_mp d).integral_comp
      (MeasurableEquiv.addRight d).measurableEmbedding F))
  apply Lp.ext
  filter_upwards [hp, hz, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ L)] with p h h0 hw
  change F (p+d) - F p = 0 at h0
  have ha : arctan p.2.2 < arctan (p+d).2.2 :=
    arctan_strictMono (show p.2.2 < p.2.2 + 1 by linarith)
  unfold F at h0
  rw [h, ← sub_mul] at h0
  rw [hw, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (sub_pos.mpr ha).ne'))

open Noether.TestSpace (test test_eq)

/-- Vanishing normal component forces every component of an L² gradient
to be independent of z, by equality of mixed partials on the test functions. -/
theorem no_planar (L : ℝ) [Fact (0 < L)] :
    Disjoint (gradients L) (component (ν := transverse L) 2).ker := by
  rw [Submodule.disjoint_def]
  intro u hu hz
  change component 2 u = 0 at hz
  have hzero (i : Fin 3) : component i u = 0 := by
    apply vertical_zero
    intro g
    let A := test i ((g.diff 2).elem (transverse L)) - test 2 ((g.diff i).elem (transverse L))
    have hle : gradients L ≤ A.ker := by
      apply generated A.isClosed_ker
      intro w hw
      obtain ⟨f,rfl⟩ := (gen_iff w).mp hw
      change test _ _ _ - test _ _ _ = (0:ℝ)
      rw [test_eq, test_eq, TestFamily.Test.gradient_component, TestFamily.Test.gradient_component,
        test_ibp, test_ibp 2 f (g.diff i)]
      have hm : ((g.diff 2).diff i).elem (transverse L) = ((g.diff i).diff 2).elem _ := by
        apply Lp.ext
        exact (((g.diff 2).diff i).elem_ae _).trans
          ((EventuallyEq.of_eq (g.mixed 2 i)).trans (((g.diff i).diff 2).elem_ae _).symm)
      rw [hm, sub_self]
    have h : test i ((g.diff 2).elem _) u - test 2 ((g.diff i).elem _) u = 0 := hle hu
    simpa only [test_eq, hz, inner_zero_left, sub_zero] using h
  apply Lp.ext
  have he (i : Fin 3) : ∀ᵐ p ∂μ L, u p i = 0 := by
    have h := component_ae i u
    rw [hzero] at h
    filter_upwards [h, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ L)] with p ha hb
    exact ha.symm.trans hb
  filter_upwards [ae_all_iff.mpr he,Lp.coeFn_zero (E := Noether.Spin) (p := 2) (μ := μ L)]
    with p h hz'
  rw [hz']
  ext i
  exact h i

end MicromagneticDynamicsLaw.Fourier.Periodic
