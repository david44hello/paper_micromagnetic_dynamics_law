-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.FourierEquation
public import MicromagneticDynamicsLaw.FourierWall

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

open scoped ENNReal

/-- Translation invariance in y is an equality of a.e. classes, separately
for each lateral shift. -/
def UniformY (u : Point L → ℝ) : Prop :=
  ∀ t : ℝ, ∀ᵐ p ∂μ L, u (side L t p) = u p

/-- Scalar Liouville uniqueness for harmonic distributions of bounded
plus L² growth, tested on products in the two nonperiodic coordinates.
Invariance in the circular coordinate makes the zero mode sufficient. -/
def Liouville (L : ℝ) [Fact (0 < L)] : Prop :=
  ∀ u : Point L → ℝ, AEStronglyMeasurable u (μ L) → UniformY u →
    (∃ C : ℝ, ∃ v : Point L → ℝ, MemLp v 2 (μ L) ∧
      ∀ᵐ p ∂μ L, |u p| ≤ C + |v p|) →
    (∀ φ ψ : Probe, (∫ p, testValue φ ψ p * u p ∂μ L) = 0) →
    ∃ c : ℝ, ∀ᵐ p ∂μ L, u p = c

theorem infinite_cylinder (L : ℝ) [Fact (0 < L)] : μ L univ = ∞ := by
  unfold μ cyl transverse
  rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ (α := AddCircle L) (β := ℝ),
    Measure.prod_prod, AddCircle.measure_univ, Real.volume_univ]
  have hp : 0 < L := Fact.out
  simp [ENNReal.mul_top, hp.not_ge]

theorem L2_constant {c : ℝ} (h : MemLp (fun _ : Point L => c) 2 (μ L)) : c = 0 := by
  by_contra hc
  have hI := (memLp_const_iff (by simp : (2 : ℝ≥0∞) ≠ ∞)).mp h
  exact (hI.resolve_left hc).ne (infinite_cylinder L)

theorem unique_L2 (hl : Liouville L) {u : Point L → ℝ}
    (hu : MemLp u 2 (μ L)) (hy : UniformY u)
    (hh : ∀ φ ψ : Probe, (∫ p, testValue φ ψ p * u p ∂μ L) = 0) :
    ∀ᵐ p ∂μ L, u p = 0 := by
  obtain ⟨c, hc⟩ := hl u hu.aestronglyMeasurable hy
    ⟨0, u, hu, Eventually.of_forall fun p => by simp⟩ hh
  have he := L2_constant (c := c) (hu.ae_eq hc)
  rwa [he] at hc

/-- Identification for every finite-energy longitudinal contrast. -/
theorem identify_x (hl : Liouville L) {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq : Contrast q) {u : Ext L} (hu : ⇑u =ᵐ[μ L] normalSource a q) :
    ∀ᵐ p ∂μ L, (gradients L).starProjection u p 0 = (sheetField a (deriv q) p.2.2 p.1).re := by
  let w := (gradients L).starProjection u
  let v (p : Point L) := (sheetField a (deriv q) p.2.2 p.1).re
  have hw := (Lp.memLp w).eval_piLp 0
  have hv : MemLp v 2 (μ L) := lifted_mem L ha hq
  have he : ∀ᵐ p ∂μ L, w p 0 - v p = 0 := by
    apply unique_L2 hl (hw.sub hv)
    · intro t
      have hm := moveY_ae t w
      rw [show moveY L t w = w from normal_moveY hu t] at hm
      filter_upwards [hm] with p hp
      change w (side L t p) 0 - v p = w p 0 - v p
      rw [← hp]
    intro φ ψ
    have ht := test_mem L φ ψ
    simp only [Pi.sub_apply, mul_sub]
    refine (integral_sub (ht.integrable_mul hw) (ht.integrable_mul hv)).trans ?_
    exact sub_eq_zero.mpr ((projection_equation ha hq hu φ ψ).trans
      (sheet_equation L ha hq φ ψ).symm)
  exact he.mono fun p hp => sub_eq_zero.mp hp

theorem uniform_repr {u : Point L → ℝ} (hm : Measurable u) (hy : UniformY u) :
    ∃ g : ℝ → ℝ → ℝ, Measurable (Function.uncurry g) ∧
      ∀ᵐ p ∂μ L, u p = g p.1 p.2.2 := by
  let F (x z : ℝ) (y : AddCircle L) := u (x,y,z)
  refine ⟨fun x z => (∫ y, F x z y) / lateralLength L, ?_, ?_⟩
  · have hf : Measurable (fun p : (ℝ × ℝ) × AddCircle L => F p.1.1 p.1.2 p.2) :=
      hm.comp (by fun_prop)
    exact hf.stronglyMeasurable.integral_prod_right'.measurable.div_const _
  let T (y : AddCircle L) (p : Point L) := u (p.1, p.2.1 + y, p.2.2)
  have ht : ∀ᵐ y ∂(volume : Measure (AddCircle L)), ∀ᵐ p ∂μ L, T y p = u p := by
    apply Eventually.of_forall
    intro y
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hy s
  have hs : MeasurableSet {q : AddCircle L × Point L | T q.1 q.2 = u q.2} :=
    measurableSet_eq_fun (hm.comp (by fun_prop)) (hm.comp measurable_snd)
  filter_upwards [(Measure.ae_ae_comm (p := fun y p => T y p = u p) hs).mp ht] with p hp
  have he := integral_congr_ae (show (fun y => T y p) =ᵐ[volume] (fun _ => u p) from hp)
  change (∫ y : AddCircle L, F p.1 p.2.2 (p.2.1 + y)) = _ at he
  rw [integral_add_left_eq_self, integral_const, smul_eq_mul] at he
  rw [he, lateralLength, mul_div_cancel_left₀ _ measureReal_univ_ne_zero]

theorem projected_uniform {u : Ext L} (hu : ∀ t, moveY L t u = u) (i : Fin 3) :
    UniformY (fun p => u p i) := by
  intro t
  have hm := moveY_ae t u
  rw [hu t] at hm
  filter_upwards [hm] with p hp
  rw [← hp]

theorem uniform_grad_y_zero {w : Ext L} (hw : w ∈ gradients L)
    (hy : ∀ t, moveY L t w = w) : ∀ᵐ p ∂μ L, w p 1 = 0 := by
  have hm := (Lp.memLp w).eval_piLp 1
  have hme : Measurable (fun p => w p 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable w)).measurable
  obtain ⟨g, _, hg⟩ := uniform_repr hme (projected_uniform hy 1)
  let f (p : Point L) : Spin := !₂[0, w p 1, 0]
  have hf : MemLp f 2 (μ L) := by
    apply memLp_piLp_iff.mpr
    intro i
    fin_cases i <;> simp [f, hm]
  let v := hf.toLp _
  have hv : ∀ᵐ p ∂μ L, v p = !₂[0, g p.1 p.2.2, 0] := by
    filter_upwards [hg, hf.coeFn_toLp] with p hp he
    exact he.trans (by simp [f, hp])
  have hz : ⟪v, w⟫ = 0 :=
    generated (V := (innerSL ℝ v).ker) (innerSL ℝ v).isClosed_ker
      (uniform_y_orthogonal v g hv) hw
  have h : ⟪v,v⟫ = ⟪v,w⟫ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with p he
    change v p = _ at he
    rw [he]
    simp only [PiLp.inner_apply]
    simp [Fin.sum_univ_succ, f]
    ring
  have hz' : v = 0 := inner_self_eq_zero.mp (h.trans hz)
  have he := hf.coeFn_toLp
  change ⇑v =ᵐ[μ L] f at he
  rw [hz'] at he
  filter_upwards [he, Lp.coeFn_zero Spin 2 (μ L)] with p h₁ h₂
  have hc := congrArg (fun s : Spin => s 1) (h₁.symm.trans h₂)
  simpa [f] using hc

end Periodic

end MicromagneticDynamicsLaw.Fourier
