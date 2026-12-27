-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.NoetherSlab

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Noether

open Real
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]

/-- Orient the infinite coordinate along the normal. A unit translation
cannot fix a nonzero square-integrable field. -/
theorem invariant_L2_zero (u : Field ν) (hu : translate ν 1 u = u) : u = 0 := by
  let F (p : ℝ × Y) := arctan p.1 * ‖u p‖^2
  have hi : Integrable F (cyl ν) := by
    have hs := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    refine (hs.const_mul (π/2)).mono'
      ((continuous_arctan.measurable.comp measurable_fst).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).norm.pow 2)) ?_
    filter_upwards with p
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u p‖)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (abs_lt.mpr ⟨by linarith [neg_pi_div_two_lt_arctan p.1], arctan_lt_pi_div_two _⟩).le
  have hi' : Integrable (fun p => F (shift 1 p)) (cyl ν) := (shift_mp ν 1).integrable_comp hi.aestronglyMeasurable |>.mpr hi
  have hper : ∀ᵐ p ∂cyl ν, u (shift 1 p) = u p := by
    have h := translate_ae 1 u
    rw [hu] at h
    exact h.mono fun _ hp => hp.symm
  have hnon : ∀ᵐ p ∂cyl ν, 0 ≤ F (shift 1 p) - F p := by
    filter_upwards [hper] with p hp
    unfold F
    rw [hp, shift_apply, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (arctan_strictMono.monotone (show p.1 ≤ p.1+1 by linarith))) (sq_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hnon (hi'.sub hi)).mp
    (by rw [integral_sub hi' hi]; exact sub_eq_zero.mpr (integral_shift ν 1 F))
  apply Lp.ext
  filter_upwards [he, hper, Lp.coeFn_zero (E := Spin) (p := 2) (μ := cyl ν)] with p hp hv hz
  change F (shift 1 p) - F p = 0 at hp
  have ha := arctan_strictMono (show p.1 < p.1 + 1 by linarith)
  unfold F at hp
  rw [hv, shift_apply, ← sub_mul] at hp
  rw [hz, Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left (sub_pos.mpr ha).ne'))

namespace TestSpace

variable (X : TestSpace ν)

/-- Integration by parts on the scalar test family alone. -/
def ByParts : Prop := ∀ φ ∈ X.jets, ∀ ψ ∈ X.jets, ∀ i,
  ⟪φ.2 i, ψ.1⟫ = -⟪φ.1, ψ.2 i⟫

theorem weak_curl (h : X.ByParts) (u : Field ν) (hu : u ∈ X.gradientSpace)
    (φ) (hφ : φ ∈ X.jets) (i : Fin 3) :
    ⟪component i u, φ.2 0⟫ = ⟪component 0 u, φ.2 i⟫ := by
  let L := test i (φ.2 0) - test 0 (φ.2 i)
  have hh : X.gradientSpace ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
    refine Submodule.span_le.mpr ?_
    rintro w ⟨v,hv,he⟩
    obtain ⟨ψ,hψ,χ,hχ,h1,h2,h3⟩ := X.mixed φ hφ i
    change test i (φ.2 0) w - test 0 (φ.2 i) w = 0
    rw [test_eq, test_eq, he, he, ← h1, ← h2, h v hv ψ hψ i, h v hv χ hχ 0, h3, sub_self]
  have hz : test i (φ.2 0) u - test 0 (φ.2 i) u = 0 := hh hu
  simpa only [test_eq, sub_eq_zero] using hz

/-- There is no nonzero horizontal gradient in full space. -/
theorem no_horizontal (h : X.ByParts) :
    Disjoint X.gradientSpace (component (ν := ν) 0).ker := by
  rw [Submodule.disjoint_def]
  intro u hu hz
  change component 0 u = 0 at hz
  have hd : HasDerivAt (fun a => translate ν a u) 0 0 := by
    refine X.strong (by simp [continuous_const]) ?_ ?_
    · intro a b
      simp [translate_add]
    intro φ hφ j
    have hf := (hasDerivAt_const (0:ℝ) (component j u)).inner ℝ (X.smooth φ hφ)
    refine (hf.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [inner_neg_right, X.weak_curl h u hu φ hφ j, hz, inner_zero_left,
        inner_zero_left, map_zero, neg_zero, add_zero]
    · filter_upwards with b
      rw [test_translate, test_eq]
  have ht (a : ℝ) : HasDerivAt (fun b => translate ν b u) 0 a := by
    have ha := (translate ν a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    have hb := HasDerivAt.comp_sub_const a a
      (by simpa only [sub_self] using! ha :
        HasDerivAt (fun x => translate ν a (translate ν x u)) (translate ν a 0) (a-a))
    refine (hb.congr_deriv (map_zero _)).congr_of_eventuallyEq ?_
    filter_upwards with b
    rw [translate_add, add_sub_cancel]
  apply invariant_L2_zero
  simpa using is_const_of_deriv_eq_zero (fun a => (ht a).differentiableAt)
    (fun a => (ht a).deriv) 1 0
end TestSpace

end MicromagneticDynamicsLaw.Noether
