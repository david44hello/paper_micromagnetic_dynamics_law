-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherDMI
public import MicromagneticDynamicsLaw.NoetherSobolev

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! The W¹,¹ difference quotient for the planar products follows from
ordinary directional L¹ and L² differences of the magnetization. -/

open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

namespace Motion

/-- A directional displacement lies in L² even though the two walls
being subtracted need not belong to that space. -/
def Difference (Y : Motion ν) (m : ℝ × S → Spin) (v : Field ν) : Prop :=
  ∃ d : ℝ → Field ν, d 0 = 0 ∧ HasDerivAt d v 0 ∧
    ∀ a, ∀ᵐ p ∂cyl ν, d a p = m (Y.map a p) - m p

def pull (Y : Motion ν) (a : ℝ) :
    Lp ℝ 1 (cyl ν) →ₗᵢ[ℝ] Lp ℝ 1 (cyl ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (Y.mp a)

theorem pull_ae (Y : Motion ν) (a : ℝ) (u : Lp ℝ 1 (cyl ν)) :
    ∀ᵐ p ∂cyl ν, Y.pull a u p = u (Y.map a p) :=
  Lp.coeFn_compMeasurePreserving u (Y.mp a)

def multiply (μ : Measure (ℝ × S)) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple p q 1] : Lp ℝ p μ →L[ℝ] Lp ℝ q μ →L[ℝ] Lp ℝ 1 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ p q 1

theorem multiply_ae {μ : Measure (ℝ × S)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderTriple p q 1] (u : Lp ℝ p μ) (w : Lp ℝ q μ) :
    ∀ᵐ x ∂μ, multiply μ p q u w x = u x * w x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 1) u w

/-- Product differentiation in L¹ by splitting off the bounded
z component at the base wall. The other term is a genuine
L² times L² Hölder product along the whole path. -/
theorem product {Y : Motion ν} {m : ℝ × S → Spin} {v : Field ν}
    (h : Y.Difference m v) (j : Fin 3) (z : Lp ℝ ∞ (cyl ν)) (x : Scalar ν)
    (hz : ∀ᵐ p ∂cyl ν, z p = m p 2) (hx : ∀ᵐ p ∂cyl ν, x p = m p j)
    (hj : Y.L1Derivative (fun p => m p j) (fun p => v p j)) :
    Y.L1Derivative (fun p => m p 2 * m p j)
      (fun p => m p 2 * v p j + m p j * v p 2) := by
  obtain ⟨d, hd₀, hd, he⟩ := h
  obtain ⟨u, w, hu, hw, hd₁⟩ := hj
  let A := multiply (cyl ν) ∞ 1 z
  let B := multiply (cyl ν) 2 2
  have hf : ∀ᵐ p ∂cyl ν, A u p = m p 2 * m p j := by
    filter_upwards [multiply_ae z u, hz, hu] with p h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· * ·) h₂ h₃)
  refine ⟨A u, A w + B (component 2 v) x, hf, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (A w) (B (component 2 v) x), multiply_ae z w,
      multiply_ae (component 2 v) x, hz, hw, component_ae 2 v, hx] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change A w p = _ at h₂
    change B (component 2 v) x p = _ at h₃
    rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅, h₆, h₇, mul_comm (v p 2)]
  have h₁ : HasDerivAt (fun a => A (Y.pull a u)) (A w) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 hd₁
  have h₂ := (B.hasFDerivAt.comp_hasDerivAt 0 (deriv_component 2 hd)).clm_apply
    ((deriv_component j hd).const_add x)
  have h₃ : HasDerivAt (fun a => B (component 2 (d a)) (x + component j (d a)))
      (B (component 2 v) x) 0 := by
    refine h₂.congr_deriv ?_
    simp [hd₀]
  apply (h₁.add h₃).congr_of_eventuallyEq
  filter_upwards with a
  change Y.pull a (A u) = A (Y.pull a u) + B (component 2 (d a)) (x + component j (d a))
  apply Lp.ext
  filter_upwards [Y.pull_ae a (A u), (Y.mp a).quasiMeasurePreserving.ae hf,
    Lp.coeFn_add (A (Y.pull a u)) (B (component 2 (d a)) (x + component j (d a))),
    multiply_ae z (Y.pull a u), multiply_ae (component 2 (d a)) (x + component j (d a)),
    Lp.coeFn_add x (component j (d a)), Y.pull_ae a u, (Y.mp a).quasiMeasurePreserving.ae hu,
    component_ae 2 (d a), component_ae j (d a), he a, hx, hz] with p h₄ h₅ h₆ h₇ h₈ h₉
      h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
  change A (Y.pull a u) p = _ at h₇
  change B (component 2 (d a)) (x + component j (d a)) p = _ at h₈
  rw [h₄, h₅, h₆, Pi.add_apply, h₇, h₈, h₉, Pi.add_apply, h₁₀, h₁₁,
    h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, PiLp.sub_apply, PiLp.sub_apply]
  ring

end Motion

variable [SigmaFinite ν] {R : Reference ν}

/-- The directional inputs concern only the components of m. -/
theorem planar_of_differences (T : Tails R)
    {u : Field ν} {g : Gradient ν} {Y : Motion ν}
    (hs : OnSphere R u) (h₂ : (longitudinal ν).Difference (R.wall u) (g 0))
    (hy : Y.Difference (R.wall u) (g 1))
    (h1 : ∀ i j : Fin 3, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      (if i = 0 then longitudinal ν else Y).L1Derivative
        (fun p => R.wall u p j) (fun p => g i p j)) :
    PlanarProducts Y R u g := by
  have hm : MemLp (fun p => R.wall u p 2) ∞ (cyl ν) := by
    have he : AEStronglyMeasurable (R.wall u) (cyl ν) := T.meas.add (Lp.aestronglyMeasurable u)
    refine memLp_top_of_bound ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_aestronglyMeasurable he)
      1 ?_
    filter_upwards [hs] with p hp
    exact (PiLp.norm_apply_le _ 2).trans_eq hp
  intro i j hi hj
  have hd : (if i = 0 then longitudinal ν else Y).Difference (R.wall u) (g i) := by
    rcases hi with rfl | rfl
    · simpa using h₂
    · simpa using hy
  exact Motion.product hd j (hm.toLp _) (T.transverse j u) hm.coeFn_toLp
    (T.transverse_ae j hj u) (h1 i j hi hj)

end MicromagneticDynamicsLaw.Noether
