-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherLaw

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Recover longitudinal H¹ difference quotients from weak derivatives
using a separating family of compactly supported smooth tests. -/

open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]

/-- Strong continuity from the topology and regularity of the cylinder.
The subsequent theorems can also take strong continuity directly. -/
theorem continuous_translate [TopologicalSpace S] [R1Space S] [BorelSpace S]
    [SecondCountableTopology S] [(cyl ν).InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure (cyl ν)] (v : Field ν) : Continuous (fun a => translate ν a v) := by
  let f (a : ℝ) : C(ℝ × S, ℝ × S) := ⟨fun p => (p.1 + a, p.2), by fun_prop⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × (ℝ × S) => (p.2.1 + p.1, p.2.2))
    fun_prop
  have hm (a : ℝ) : MeasurePreserving (f a) (cyl ν) (cyl ν) := shift_mp ν a
  exact (continuous_const (y := v)).compMeasurePreservingLp hf hm (by simp)

theorem translate_inner (a : ℝ) (u w : Scalar ν) :
    ⟪translate ν a u, w⟫ = ⟪u, translate ν (-a) w⟫ := by
  have h := (translate ν a).inner_map_map u (translate ν (-a) w)
  simpa only [translate_add, add_neg_cancel, translate_zero] using h

/-- Test functions are represented by their L² value and their three
L² first derivatives. The mixed derivative rule concerns the test
family alone. -/
structure TestSpace (ν : Measure S) [SigmaFinite ν] where
  jets : Set (Scalar ν × (Fin 3 → Scalar ν))
  separate : ∀ f g : Scalar ν, (∀ φ ∈ jets, ⟪f, φ.1⟫ = ⟪g, φ.1⟫) → f = g
  stable : ∀ φ ∈ jets, ∀ a, (translate ν a φ.1, fun i => translate ν a (φ.2 i)) ∈ jets
  smooth : ∀ φ ∈ jets, HasDerivAt (fun a => translate ν (-a) φ.1) (-(φ.2 0)) 0
  cutoff : ∀ φ ∈ jets, ∃ B : Set (ℝ × S), MeasurableSet B ∧ cyl ν B ≠ ∞ ∧
    (∀ᶠ a in 𝓝 (0 : ℝ), ∀ᵐ p ∂cyl ν, p ∉ B → translate ν (-a) φ.1 p = 0) ∧
    (∀ᵐ p ∂cyl ν, p ∉ B → φ.2 0 p = 0)
  mixed : ∀ φ ∈ jets, ∀ i, ∃ ψ ∈ jets, ∃ χ ∈ jets,
    ψ.1 = φ.2 0 ∧ χ.1 = φ.2 i ∧ ψ.2 i = χ.2 0

namespace TestSpace

variable (J : TestSpace ν)

def test (j : Fin 3) (φ : Scalar ν) : Field ν →L[ℝ] ℝ :=
  (innerSL ℝ φ).comp (component j)

omit [SigmaFinite ν] in
theorem test_eq (j : Fin 3) (φ : Scalar ν) (u : Field ν) :
    test j φ u = ⟪component j u, φ⟫ := by
  change ⟪φ, component j u⟫ = _
  exact real_inner_comm _ _

theorem separates (u v : Field ν)
    (h : ∀ φ ∈ J.jets, ∀ j, test j φ.1 u = test j φ.1 v) : u = v := by
  have e (j : Fin 3) : component j u = component j v := by
    apply J.separate
    intro φ hφ
    simpa only [test_eq] using h φ hφ j
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun j => component_ae j u),
    ae_all_iff.mpr (fun j => component_ae j v)] with p h₁ h₂
  ext j
  rw [← h₁ j, ← h₂ j, e]

theorem test_translate (j : Fin 3) (φ : Scalar ν) (a : ℝ) (u : Field ν) :
    test j φ (translate ν a u) = test j (translate ν (-a) φ) u := by
  rw [test_eq, component_shift, translate_inner, test_eq]

/-- Strong derivative from a continuous velocity and differentiation
against the separating scalar tests. -/
theorem strong_of_test {f v : ℝ → Field ν} (hc : Continuous v)
    (hd : ∀ φ ∈ J.jets, ∀ j a, HasDerivAt (fun s => test j φ.1 (f s)) (test j φ.1 (v a)) a) :
    HasDerivAt f (v 0) 0 := by
  let P (a : ℝ) := f 0 + ∫ s in (0 : ℝ)..a, v s
  have dP (a : ℝ) : HasDerivAt P (v a) a :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 a)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _
  have e (a : ℝ) : f a = P a := by
    apply J.separates
    intro φ hφ j
    let L := test j φ.1
    have hz (s : ℝ) : HasDerivAt (fun x => L (f x) - L (P x)) 0 s :=
      ((hd φ hφ j s).fun_sub (L.hasFDerivAt.comp_hasDerivAt s (dP s))).congr_deriv
        (sub_self _)
    have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) a 0
    apply sub_eq_zero.mp
    simpa only [P, intervalIntegral.integral_same, add_zero, sub_self] using he
  rw [funext e]
  exact dP 0

/-- An affine orbit whose distributional derivative is v equals the
integral of the translates of v up to its initial value. This promotes
weak differentiation on tests to strong L² differentiation. -/
theorem strong {f : ℝ → Field ν} {v : Field ν}
    (hc : Continuous (fun a => translate ν a v))
    (hcoc : ∀ a b, f (a+b) = translate ν a (f b) + (f a - translate ν a (f 0)))
    (hd : ∀ φ ∈ J.jets, ∀ j, HasDerivAt (fun b => test j φ.1 (f b)) (test j φ.1 v) 0) :
    HasDerivAt f v 0 := by
  have he : HasDerivAt f (translate ν 0 v) 0 := by
    apply J.strong_of_test hc
    intro φ hφ j s
    let L := test j φ.1
    have h := hd _ (J.stable φ hφ (-s)) j
    have h' := h.add_const (L (f s - translate ν s (f 0)))
    have h'' := HasDerivAt.comp_sub_const s s (by simpa only [sub_self] using h' :
      HasDerivAt _ _ (s - s))
    refine (h''.congr_deriv ?_).congr_of_eventuallyEq ?_
    · exact (test_translate j φ.1 s v).symm
    · filter_upwards with x
      have hx := hcoc s (x - s)
      rw [add_sub_cancel] at hx
      dsimp only [L]
      rw [hx, map_add, test_translate]
  simpa using he

/-- Distributional first derivatives of the physical magnetization.
Its components need not themselves be in L². -/
def WeakGradient (m : ℝ × S → Spin) (G : Gradient ν) : Prop :=
  ∀ φ ∈ J.jets, ∀ i j,
    Integrable (fun p => m p j * φ.2 i p) (cyl ν) ∧
    (∫ p, m p j * φ.2 i p ∂cyl ν) = -⟪component j (G i), φ.1⟫

theorem mixed_gradient {m : ℝ × S → Spin} {G k : Gradient ν}
    (hG : J.WeakGradient m G) (hk : H1 J.jets (G 0) k)
    (φ) (hφ : φ ∈ J.jets) (i j : Fin 3) :
    ⟪component j (G i), φ.2 0⟫ = -⟪component j (k i), φ.1⟫ := by
  obtain ⟨ψ, hψ, χ, hχ, hx, hi, hm⟩ := J.mixed φ hφ i
  have e := (hG ψ hψ i j).2
  rw [hm, (hG χ hχ 0 j).2, hx, hi, hk φ hφ i j] at e
  exact (neg_injective e).symm

theorem strong_gradient {m : ℝ × S → Spin} {G k : Gradient ν}
    (hc : ∀ w : Field ν, Continuous (fun a => translate ν a w))
    (hG : J.WeakGradient m G) (hk : H1 J.jets (G 0) k) (i : Fin 3) :
    HasDerivAt (fun a => translate ν a (G i)) (k i) 0 := by
  apply J.strong (hc _)
  · intro a b
    simp [translate_add]
  intro φ hφ j
  have h := (hasDerivAt_const (0 : ℝ) (component j (G i))).inner ℝ (J.smooth φ hφ)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [inner_neg_right, inner_zero_left, add_zero, J.mixed_gradient hG hk φ hφ i j,
      neg_neg, test_eq]
  · filter_upwards with b
    rw [test_translate, test_eq]


omit [SigmaFinite ν] in
theorem cut_field {f : ℝ × S → Spin} (hf : AEStronglyMeasurable f (cyl ν))
    (hu : ∀ᵐ p ∂cyl ν, ‖f p‖ = 1) {B : Set (ℝ × S)}
    (hB : MeasurableSet B) (hb : cyl ν B ≠ ∞) (j : Fin 3) :
    ∃ w : Scalar ν, ∀ z : Scalar ν, (∀ᵐ p ∂cyl ν, p ∉ B → z p = 0) →
      Integrable (fun p => f p j * z p) (cyl ν) ∧
      (∫ p, f p j * z p ∂cyl ν) = ⟪w, z⟫ := by
  have hmeas : AEStronglyMeasurable (fun p => f p j) (cyl ν) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hf
  have hmem : MemLp (B.indicator fun p => f p j) 2 (cyl ν) := by
    refine (memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℝ)
      (.inr hb)).of_le (hmeas.indicator hB) ?_
    filter_upwards [hu] with p hp
    by_cases h : p ∈ B
    · simp only [Set.indicator_of_mem h, norm_one]
      exact (PiLp.norm_apply_le (f p) j).trans_eq hp
    · simp [h]
  let w := hmem.toLp _
  refine ⟨w, fun z hz => ?_⟩
  have e : (fun p => ⟪w p, z p⟫) =ᵐ[cyl ν] (fun p => f p j * z p) := by
    filter_upwards [hmem.coeFn_toLp, hz] with p h k
    change w p = _ at h
    rw [h, Real.inner_apply]
    by_cases hp : p ∈ B
    · simp [hp, mul_comm]
    · simp [k hp]
  exact ⟨(L2.integrable_inner _ _).congr e, integral_congr_ae e.symm⟩

variable {R : Reference ν}

/-- For a bounded wall the dual translation formula uses a finite
cutoff around the support of each test. It never integrates the full
wall against an arbitrary L² function. -/
theorem weak_wall (T : Tails R) {u : Field ν} {G : Gradient ν}
    (hs : OnSphere R u) (hG : J.WeakGradient (R.wall u) G)
    (φ) (hφ : φ ∈ J.jets) (j : Fin 3) :
    HasDerivAt (fun b => test j φ.1 (R.move b u)) (test j φ.1 (G 0)) 0 := by
  obtain ⟨B, hB, hb, hshift, hx⟩ := J.cutoff φ hφ
  have h₀ : ∀ᵐ p ∂cyl ν, p ∉ B → φ.1 p = 0 := by
    simpa using hshift.self_of_nhds
  obtain ⟨w, hw⟩ := cut_field (f := R.wall u) (T.meas.add (Lp.aestronglyMeasurable u))
    hs hB hb j
  obtain ⟨r, hr⟩ := cut_field T.meas T.unit hB hb j
  have h := ((hasDerivAt_const (0 : ℝ) w).inner ℝ (J.smooth φ hφ)).sub_const ⟪r, φ.1⟫
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [inner_neg_right, inner_zero_left, add_zero, ← (hw _ hx).2, (hG φ hφ 0 j).2, neg_neg, test_eq]
  filter_upwards [hshift] with a ha
  have hi := (hw _ ha).1
  have hi' := ((shift_mp ν a).integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [test_eq, L2.inner_def, ← (hw _ ha).2, ← (hr _ h₀).2,
    ← integral_shift ν a (fun p => R.wall u p j * translate ν (-a) φ.1 p)]
  have ha' : Integrable (fun p => R.wall u (shift a p) j *
      translate ν (-a) φ.1 (shift a p)) (cyl ν) := hi'
  rw [← integral_sub ha' (hr _ h₀).1]
  apply integral_congr_ae
  filter_upwards [component_ae j (R.move a u), R.move_ae a u,
    (shift_mp ν a).quasiMeasurePreserving.ae (translate_ae (-a) φ.1)] with p h₁ h₂ h₃
  have eq : shift (-a) (shift a p) = p := by simp
  rw [h₁, ← h₂, h₃, eq, Real.inner_apply]
  simp only [Reference.wall, PiLp.add_apply]
  ring

theorem strong_wall (T : Tails R) {u : Field ν} {G k : Gradient ν}
    (hc : ∀ w : Field ν, Continuous (fun a => translate ν a w))
    (hs : OnSphere R u) (hG : J.WeakGradient (R.wall u) G)
    (hk : H1 J.jets (G 0) k) :
    StrongDerivative (fun a => R.move a u) (fun a => moveGrad a G) (G 0) k 0 := by
  refine ⟨J.strong (hc _) ?_ (J.weak_wall T hs hG), J.strong_gradient hc hG hk⟩
  intro a b
  rw [← R.move_add, R.move_zero]
  change translate ν a (R.move b u) + R.step a =
    translate ν a (R.move b u) + (translate ν a u + R.step a - translate ν a u)
  abel

/-- Translations transport the actual weak gradient. -/
theorem weakGradient_move {u : Field ν} {G : Gradient ν}
    (hG : J.WeakGradient (R.wall u) G) (a : ℝ) :
    J.WeakGradient (R.wall (R.move a u)) (moveGrad a G) := by
  intro φ hφ i j
  obtain ⟨hi, he⟩ := hG _ (J.stable φ hφ (-a)) i j
  have h : (fun p => R.wall (R.move a u) p j * φ.2 i p) =ᵐ[cyl ν]
      (fun p => R.wall u (shift a p) j * translate ν (-a) (φ.2 i) (shift a p)) := by
    filter_upwards [R.move_ae a u,
      (shift_mp ν a).quasiMeasurePreserving.ae (translate_ae (-a) (φ.2 i))] with p hp hq
    rw [hp, hq, show shift (-a) (shift a p) = p by simp]
  refine ⟨(((shift_mp ν a).integrable_comp hi.aestronglyMeasurable).mpr hi).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_shift ν a
    (fun p => R.wall u p j * translate ν (-a) (φ.2 i) p)]
  unfold moveGrad
  rw [component_shift, translate_inner]
  exact he

end TestSpace

end MicromagneticDynamicsLaw.Noether
