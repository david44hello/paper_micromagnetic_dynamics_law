-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierTests
public import MicromagneticDynamicsLaw.FourierDecay

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-- Reorder the Noether cylinder (x,y,z) as (y,z,x) for the sheet integral. -/
def cycle (L : ℝ) : Point L ≃ᵐ AddCircle L × ℝ × ℝ :=
  (MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc

theorem cycle_mp (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving (cycle L) (μ L)
      ((volume : Measure (AddCircle L)).prod (volume.prod volume)) :=
  (measurePreserving_prodAssoc _ _ _).comp Measure.measurePreserving_swap

theorem lifted_mem (L : ℝ) [Fact (0 < L)] {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : Contrast q) :
    MemLp (fun p => (sheetField a (deriv q) p.2.2 p.1).re) 2 (μ L) := by
  have hm := field_L2 ha hq
  rw [Measure.volume_eq_prod] at hm
  have hf : MemLp (fun p : AddCircle L × ℝ × ℝ => sheetField a (deriv q) p.2.1 p.2.2)
      2 ((volume : Measure (AddCircle L)).prod (volume.prod volume)) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable.comp_snd).mpr
      (hm.norm.integrable_sq.comp_snd _)
  exact (hf.comp_measurePreserving (cycle_mp L)).re

/-- A weak product test for the Laplace equation on y-independent fields. -/
def testValue (φ ψ : Probe) (p : Point L) :=
  tensor (deriv (deriv φ.val)) ψ.val p + tensor φ.val (deriv (deriv ψ.val)) p

theorem test_mem (L : ℝ) [Fact (0 < L)] (φ ψ : Probe) :
    MemLp (testValue φ ψ) 2 (μ L) :=
  (tensor_mem L φ.first.dmem ψ.axis.mem).add (tensor_mem L φ.axis.mem ψ.first.dmem)

def lateralLength (L : ℝ) [Fact (0 < L)] := (volume : Measure (AddCircle L)).real univ

theorem sheet_equation (L : ℝ) [Fact (0 < L)] {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : Contrast q) (φ ψ : Probe) :
    (∫ p, testValue φ ψ p * (sheetField a (deriv q) p.2.2 p.1).re ∂μ L) =
      lateralLength L * ((ψ.val (-a) - ψ.val a) * ∫ x, φ.val x * deriv q x) := by
  let F (p : ℝ × ℝ) :=
    (φ.val p.2 * deriv (deriv ψ.val) p.1 + deriv (deriv φ.val) p.2 * ψ.val p.1) *
      (sheetField a (deriv q) p.1 p.2).re
  have H (p : Point L) :
      testValue φ ψ p * (sheetField a (deriv q) p.2.2 p.1).re = F (cycle L p).2 := by
    unfold testValue tensor
    rw [add_comm]
    rfl
  have hi : Integrable ((fun p => F p.2) ∘ cycle L) (μ L) := by
    exact ((test_mem L φ ψ).integrable_mul (lifted_mem L ha hq)).congr
      (Eventually.of_forall H)
  have hF : Integrable (fun p => F p.2) ((volume : Measure (AddCircle L)).prod
      (volume.prod volume)) :=
    (cycle_mp L).integrable_comp_emb (cycle L).measurableEmbedding |>.mp hi
  have hf : Integrable F (volume.prod volume) :=
    Integrable.of_comp_snd hF (by exact NeZero.ne _)
  rw [integral_congr_ae (Eventually.of_forall H), (cycle_mp L).integral_comp' (fun p => F p.2),
    integral_prod _ hF]
  dsimp only
  rw [integral_const, smul_eq_mul, integral_prod _ hf, ← sheetField_weak ha hq.d1 hq.d2
    (φ.reg.of_le (by simp)) φ.supp (ψ.reg.of_le (by simp)) ψ.supp]
  rfl

/-- Actual normal source, with the indicator of the open film. -/
def normalSource (a : ℝ) (q : ℝ → ℝ) (p : Point L) : Spin :=
  !₂[0,0, q p.1 * (Ioo (-a) a).indicator (fun _ => (1 : ℝ)) p.2.2]

theorem normal_moveY {a : ℝ} {q : ℝ → ℝ} {u : Ext L}
    (hu : ⇑u =ᵐ[μ L] normalSource a q) (t : ℝ) :
    moveY L t ((gradients L).starProjection u) = (gradients L).starProjection u := by
  rw [← moveY_commute]
  congr 1
  apply Lp.ext
  filter_upwards [moveY_ae t u, hu, (side_mp t).quasiMeasurePreserving.ae hu] with p h h₁ h₂
  rw [h, h₁, h₂]
  rfl

theorem Contrast.ibp {q : ℝ → ℝ} (hq : Contrast q) (φ : Probe) :
    (∫ x, deriv φ.val x * q x) = -(∫ x, φ.val x * deriv q x) := by
  change (∫ x, deriv φ.axis.val x * q x) = -(∫ x, φ.axis.val x * deriv q x)
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (φ.axis.reg.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hq.reg.differentiable one_ne_zero x).hasDerivAt)
    (φ.axis.mem.integrable_mul hq.d2) (φ.axis.dmem.integrable_mul hq.l2)
    (φ.axis.mem.integrable_mul hq.l2), neg_neg]

theorem source_test {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (hq : Contrast q)
    {u : Ext L} (hu : ⇑u =ᵐ[μ L] normalSource a q) (φ ψ : Probe) :
    (∫ p, tensor (deriv φ.val) (deriv ψ.val) p * u p 2 ∂μ L) =
      lateralLength L * ((ψ.val (-a) - ψ.val a) * ∫ x, φ.val x * deriv q x) := by
  let g := (Ioo (-a) a).indicator (deriv ψ.val)
  have hg : (∫ z, g z) = ψ.val a - ψ.val (-a) := by
    have hc : ContDiff ℝ 1 ψ.val := ψ.reg.of_le (by simp)
    unfold g
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hc.differentiable one_ne_zero x).hasDerivAt)
      ((hc.continuous_deriv le_rfl).intervalIntegrable _ _)
  calc
    _ = (∫ x, deriv φ.val x * q x) * ((∫ _ : AddCircle L, (1 : ℝ)) * ∫ z, g z) := by
      rw [← factor_pair (fun x => deriv φ.val x * q x) g (fun _ : AddCircle L => 1)]
      apply integral_congr_ae
      filter_upwards [hu] with p hp
      rw [hp]
      simp [normalSource, tensor, g, indicator]
      split <;> ring
    _ = _ := by rw [hq.ibp, hg, integral_const, smul_eq_mul, lateralLength]; ring

theorem projection_equation {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ} (hq : Contrast q)
    {u : Ext L} (hu : ⇑u =ᵐ[μ L] normalSource a q) (φ ψ : Probe) :
    (∫ p, testValue φ ψ p * (gradients L).starProjection u p 0 ∂μ L) =
      lateralLength L * ((ψ.val (-a) - ψ.val a) * ∫ x, φ.val x * deriv q x) := by
  let w := (gradients L).starProjection u
  have hz : (∫ p, tensor (deriv (deriv φ.val)) ψ.val p * u p 0 ∂μ L) = 0 := by
    refine Eq.trans ?_ (show (∫ _p, (0 : ℝ) ∂μ L) = 0 by simp)
    apply integral_congr_ae
    filter_upwards [hu] with p hp
    rw [hp]
    simp [normalSource]
  simp only [testValue, add_mul]
  refine (integral_add (cut_pair φ.first.dmem ψ.axis.mem w 0)
    (cut_pair φ.axis.mem ψ.first.dmem w 0)).trans ?_
  have he := projected_test φ ψ u
  rw [hz, zero_add] at he
  refine he.trans ?_
  exact source_test ha hq hu φ ψ

end Periodic

end MicromagneticDynamicsLaw.Fourier
