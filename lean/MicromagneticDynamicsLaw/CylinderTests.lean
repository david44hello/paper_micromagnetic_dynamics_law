-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FourierPoissonData

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Periodic

open Noether Noether.Cylinder
open Real Set
open scoped ContDiff Matrix

namespace CylinderTest
variable {L : ℝ}

theorem x_deriv (g : Test L) (s : AddCircle L × ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => g.val (t,s)) ((g.diff 0).val (x,s)) x := by
  simpa only [TestFamily.chart_x,shift_apply,zero_add,TestFamily.Test.diff] using
    g.smooth.deriv_at (TestFamily.axis 0) (0,s) x

theorem z_deriv (g : Test L) (x t : ℝ) (y : AddCircle L) :
    HasDerivAt (fun z : ℝ => g.val (x,y,z)) ((g.diff 2).val (x,y,t)) t := by
  have he (b : ℝ) : (x,y,(0:ℝ)) + TestFamily.cover L (b • TestFamily.axis 2) = (x,y,b) := by
    ext <;> simp [TestFamily.cover,TestFamily.axis]
  simpa only [he,TestFamily.Test.diff] using g.smooth.deriv_at (TestFamily.axis 2) (x,y,0) t

theorem z_reg (g : Test L) (x : ℝ) (y : AddCircle L) :
    ContDiff ℝ 1 (fun t : ℝ => g.val (x,y,t)) := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective y
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (x,u,t)) := by fun_prop
  exact (ContDiff.comp g.smooth hc).of_le (by simp)

theorem z_supp (g : Test L) (x : ℝ) (y : AddCircle L) :
    HasCompactSupport (fun t : ℝ => g.val (x,y,t)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport g.val) from g.compact).image
      (continuous_snd.snd : Continuous (fun p : Point L => p.2.2))) ?_
  exact fun z hz => ⟨(x,y,z),subset_tsupport g.val hz,rfl⟩

theorem x_supp (g : Test L) (s : AddCircle L × ℝ) :
    HasCompactSupport (fun t : ℝ => g.val (t,s)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport g.val) from g.compact).image continuous_fst) ?_
  exact fun z hz => ⟨(z,s),subset_tsupport g.val hz,rfl⟩

theorem x_parts {f v : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (v x) x) (hv : Continuous v)
    (g : Test L) (s : AddCircle L × ℝ) :
    (∫ x, f x * (g.diff 0).val (x,s)) = -(∫ x, v x * g.val (x,s)) := by
  let k := fun t : ℝ => g.val (t,s)
  have hk : Continuous k := g.smooth.continuous.comp (by fun_prop)
  have hd : Continuous (fun t : ℝ => (g.diff 0).val (t,s)) :=
    (g.diff 0).smooth.continuous.comp (by fun_prop)
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have he (x : ℝ) : fderiv ℝ f x 1 = v x := (hf x).deriv
  have he' (x : ℝ) : fderiv ℝ k x 1 = (g.diff 0).val (x,s) := by
    exact (x_deriv g s x).deriv
  have hi : Integrable (fun x => fderiv ℝ f x 1 * k x) := by
    simp_rw [he]
    exact (hv.mul hk).integrable_of_hasCompactSupport ((x_supp g s).mul_left)
  have hj : Integrable (fun x => f x * fderiv ℝ k x 1) := by
    simp_rw [he']
    exact (hc.mul hd).integrable_of_hasCompactSupport ((x_supp (g.diff 0) s).mul_left)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj
    ((hc.mul hk).integrable_of_hasCompactSupport ((x_supp g s).mul_left))
    (fun x _ => (hf x).differentiableAt) (fun x _ => (x_deriv g s x).differentiableAt)
  simp_rw [he,he'] at h
  exact h

variable [Fact (0 < L)]

abbrev line (u : ℝ → ℝ → ℝ) (p : Point L) : ℝ := u p.1 p.2.2

def Local (L : ℝ) [Fact (0 < L)] (u : ℝ → ℝ → ℝ) :=
  LocallyIntegrable (line u) (μ L)

theorem paired {u : ℝ → ℝ → ℝ} (hu : Local L u) (g : Test L) :
    Integrable (fun p => line u p * g.val p) (μ L) :=
  LocallyIntegrable.integrable_smul_right_of_hasCompactSupport hu g.smooth.continuous g.compact

theorem parts {u v : ℝ → ℝ → ℝ} (hu : Local L u) (hv : Local L v)
    (he : ∀ z x, HasDerivAt (fun r => u r z) (v x z) x)
    (hc : ∀ z, Continuous (fun x => v x z)) (g : Test L) :
    (∫ p, line u p * (g.diff 0).val p ∂μ L) = -(∫ p, line v p * g.val p ∂μ L) := by
  rw [integral_prod_symm _ (paired hu _),integral_prod_symm _ (paired hv _),← integral_neg]
  exact integral_congr_ae (.of_forall fun s => x_parts (he s.2) (hc s.2) g s)

theorem depth {u v : ℝ → ℝ → ℝ} (hu : Local L u) (hv : Local L v)
    (he : ∀ x (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ z, u x z * deriv g z) = -(∫ z, v x z * g z)) (g : Test L) :
    (∫ p, line u p * (g.diff 2).val p ∂μ L) = -(∫ p, line v p * g.val p ∂μ L) := by
  have h₁ := paired hu (g.diff 2)
  have h₂ := paired hv g
  rw [integral_prod _ h₁,integral_prod _ h₂,← integral_neg]
  apply integral_congr_ae
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with x hx hy
  rw [integral_prod _ hx,integral_prod _ hy,← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  have h := he x _ (z_reg g x y) (z_supp g x y)
  have hd (z : ℝ) := (z_deriv g x z y).deriv
  simp_rw [hd] at h
  exact h

end CylinderTest

end MicromagneticDynamicsLaw.Fourier.Periodic
