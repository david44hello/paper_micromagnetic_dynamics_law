-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.TestFamilySpace

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether.TestFamily

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set
open scoped ContDiff

/-! The weak gradient equations in terms of ordinary integrals against
smooth scalar tests. The test gradients have concrete L² representatives. -/

open Cylinder

variable {L : ℝ} {Z : Set ℝ} {ν : Measure (AddCircle L × ℝ)}
  [IsFiniteMeasureOnCompacts (cyl ν)]

namespace Test

variable (g : Test L Z)

/-- Pointwise spatial gradient in the order x,y,z. -/
def vector (p : Point L) : Spin := WithLp.toLp 2 (fun i => (g.diff i).val p)

theorem vector_cont : Continuous g.vector := by
  unfold vector
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => (g.diff i).smooth.continuous)

theorem vector_support : tsupport g.vector ⊆ tsupport g.val := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra h
  apply hp
  ext i
  change (g.diff i).val p = 0
  exact image_eq_zero_of_notMem_tsupport
    (show p ∉ tsupport (g.diff i).val from fun he => h (support_partial _ _ he))

variable (ν) in
def gradient : Field ν :=
  (g.vector_cont.memLp_of_hasCompactSupport
    (IsCompact.of_isClosed_subset g.compact (isClosed_tsupport _) g.vector_support)).toLp _

theorem gradient_ae : g.gradient ν =ᵐ[cyl ν] g.vector :=
  MemLp.coeFn_toLp _

theorem gradient_component (i : Fin 3) :
    component i (g.gradient ν) = (g.diff i).elem ν := by
  apply Lp.ext
  filter_upwards [component_ae i (g.gradient ν), g.gradient_ae (ν := ν),
    (g.diff i).elem_ae ν] with p hp hq hr
  rw [hp, hq, hr]
  rfl

theorem pair (v : Field ν) (j : Fin 3) :
    Integrable (fun p => v p j * g.val p) (cyl ν) ∧
    ⟪component j v, g.elem ν⟫ = ∫ p, v p j * g.val p ∂cyl ν := by
  have e : (fun p => ⟪component j v p, g.elem ν p⟫) =ᵐ[cyl ν]
      (fun p => v p j * g.val p) := by
    filter_upwards [component_ae j v, g.elem_ae ν] with p h k
    rw [h, k, Real.inner_apply, mul_comm]
  exact ⟨(L2.integrable_inner _ _).congr e, integral_congr_ae e⟩

end Test

/-- Distributional gradient against smooth periodic scalar functions
compactly supported in the allowed depth range. No trace condition on
the field m enters this definition. -/
def distributional (Z : Set ℝ) (m : Point L → Spin) (G : Gradient ν) : Prop :=
  ∀ g : Test L Z, ∀ i j, Integrable (fun p => m p j * (g.diff i).val p) (cyl ν) ∧
    (∫ p, m p j * (g.diff i).val p ∂cyl ν) = -(∫ p, G i p j * g.val p ∂cyl ν)

theorem distributional_unique [Fact (0 < L)] (hZ : IsOpen Z) (hν : ν = cross L Z)
    {m : Point L → Spin} {G G' : Gradient ν}
    (h : distributional Z m G) (h' : distributional Z m G') : G = G' := by
  funext i
  have he (j : Fin 3) : component j (G i) = component j (G' i) := by
    apply separate hZ hν
    rintro _ ⟨g, rfl⟩
    change ⟪_, g.elem ν⟫ = ⟪_, g.elem ν⟫
    rw [(g.pair _ _).2, (g.pair _ _).2]
    exact neg_injective ((h g i j).2.symm.trans (h' g i j).2)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun j => component_ae j (G i)),
    ae_all_iff.mpr (fun j => component_ae j (G' i))] with p hp hq
  ext j
  rw [← hp j, ← hq j, he]

section Graph

variable [SigmaFinite ν] {J : TestSpace ν}
  (jets : J.jets = Set.range (fun g : Test L Z => g.jet ν))

include jets

/-- Every vector in the test gradient family is the L² realization
of the ordinary derivative of a smooth periodic scalar test. -/
theorem gradients_eq : J.gradients = Set.range (fun g : Test L Z => g.gradient ν) := by
  ext w
  constructor
  · rintro ⟨φ, hφ, h⟩
    rw [jets] at hφ
    obtain ⟨g,rfl⟩ := hφ
    refine ⟨g, ?_⟩
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr (fun i => component_ae i (g.gradient ν)),
      ae_all_iff.mpr (fun i => component_ae i w)] with p hp hq
    ext j
    rw [← hp j, ← hq j, g.gradient_component, h]
    rfl
  · rintro ⟨g, rfl⟩
    refine ⟨g.jet ν, ?_, fun i => g.gradient_component i⟩
    rw [jets]
    exact ⟨g, rfl⟩

theorem weak_iff (m : Point L → Spin) (G : Gradient ν) :
    J.WeakGradient m G ↔ distributional Z m G := by
  have e (g : Test L Z) (i j : Fin 3) :
      (fun p => m p j * (g.diff i).elem ν p) =ᵐ[cyl ν]
        (fun p => m p j * (g.diff i).val p) := by
    filter_upwards [(g.diff i).elem_ae ν] with p hp
    rw [hp]
  unfold TestSpace.WeakGradient
  rw [jets]
  constructor
  · intro h g i j
    obtain ⟨hi,he⟩ := h _ ⟨g,rfl⟩ i j
    exact ⟨hi.congr (e g i j), (integral_congr_ae (e g i j)).symm.trans
      (he.trans (congrArg Neg.neg (g.pair _ _).2))⟩
  · rintro h _ ⟨g,rfl⟩ i j
    obtain ⟨hi,he⟩ := h g i j
    exact ⟨hi.congr (e g i j).symm, (integral_congr_ae (e g i j)).trans
      (he.trans (congrArg Neg.neg (g.pair _ _).2.symm))⟩

theorem h1_iff (v : Field ν) (k : Gradient ν) :
    H1 J.jets v k ↔ distributional Z v k := by
  unfold H1
  rw [jets]
  constructor
  · intro h g i j
    exact ⟨((g.diff i).pair v j).1, ((g.diff i).pair v j).2.symm.trans
      ((h _ ⟨g,rfl⟩ i j).trans (congrArg Neg.neg (g.pair (k i) j).2))⟩
  · rintro h _ ⟨g,rfl⟩ i j
    exact ((g.diff i).pair v j).2.trans
      ((h g i j).2.trans (congrArg Neg.neg (g.pair (k i) j).2.symm))

end Graph

/-- For bounded fields the integrability clause follows from compact
support and continuity of the smooth derivative. -/
theorem distributional_of_bounded {m : Point L → Spin} {G : Gradient ν}
    (hm : AEStronglyMeasurable m (cyl ν)) {C : ℝ} (hb : ∀ᵐ p ∂cyl ν, ‖m p‖ ≤ C)
    (h : ∀ g : Test L Z, ∀ i j, (∫ p, m p j * (g.diff i).val p ∂cyl ν) =
      -(∫ p, G i p j * g.val p ∂cyl ν)) : distributional Z m G := by
  intro g i j
  refine ⟨?_, h g i j⟩
  have hi : Integrable (g.diff i).val (cyl ν) :=
    (g.diff i).smooth.continuous.integrable_of_hasCompactSupport (g.diff i).compact
  apply hi.bdd_mul (c := C)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hm)
  filter_upwards [hb] with p hp
  exact (PiLp.norm_apply_le _ j).trans hp

end MicromagneticDynamicsLaw.Noether.TestFamily
