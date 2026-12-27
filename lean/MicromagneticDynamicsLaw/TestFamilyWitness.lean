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

/-! Nonzero tests on a period of arbitrary length. A smooth cutoff
times a linear function has all three derivatives equal to one at
an assigned point of the open period. -/

open Cylinder

variable {L : ℝ} [Fact (0 < L)] {Z : Set ℝ}

def affine (x y : Chart) : ℝ :=
  (y.1 - x.1) + (y.2.1 - x.2.1) + (y.2.2 - x.2.2)

theorem affine_line (x : Chart) (i : Fin 3) (t : ℝ) :
    affine x (x + t • axis i) = t := by
  fin_cases i <;> simp [affine, axis]

/-- An actual smooth test with nonzero differential in every direction
at a prescribed point. -/
theorem prescribed (hZ : IsOpen Z) {x : Chart} (hx : x ∈ strip L Z) :
    ∃ g : Test L Z, ∀ i, (g.diff i).val (cover L x) = 1 := by
  obtain ⟨b, hs, hk, hb, _, h1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) ((strip_open hZ).mem_nhds hx)
  let f (y : Chart) := b y * affine x y
  have hm : ContDiff ℝ ∞ f := by
    unfold f
    apply hb.mul
    unfold affine
    fun_prop
  have hsub : tsupport f ⊆ tsupport b := tsupport_mul_subset_left
  have hcompact : HasCompactSupport f :=
    IsCompact.of_isClosed_subset hk (isClosed_tsupport _) hsub
  let g := descended f hm hcompact (hsub.trans hs)
  refine ⟨g, fun i => ?_⟩
  let β (t : ℝ) := x + t • axis i
  have hβ : Continuous β := by unfold β; fun_prop
  have h0 : β 0 = x := by simp [β]
  have e : (fun t : ℝ => g.val (cover L x + cover L (t • axis i))) =ᶠ[𝓝 0]
      fun t => b (β t) * t := by
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), β t ∈ strip L Z :=
      (hβ.tendsto 0).eventually ((strip_open hZ).mem_nhds (h0.symm ▸ hx))
    filter_upwards [ht] with t h
    change wrap f (cover L (β t)) = _
    rw [wrap_cover f (Ioo_subset_Ioc_self h.1)]
    exact congrArg (b (β t) * ·) (affine_line x i t)
  have hd : DifferentiableAt ℝ (fun t => b (β t)) 0 := by
    apply (hb.differentiable (by simp) _).comp
    unfold β
    fun_prop
  have hd' := (hd.hasDerivAt.fun_mul (hasDerivAt_id' (0 : ℝ))).deriv
  change deriv (fun t : ℝ => g.val (cover L x + cover L (t • axis i))) 0 = 1
  rw [e.deriv_eq]
  simpa [h0, h1] using hd'

theorem nonzero_jet {ν : Measure (AddCircle L × ℝ)} [IsFiniteMeasureOnCompacts (cyl ν)]
    (hZ : IsOpen Z) (hν : ν = cross L Z) (h0 : (0 : ℝ) ∈ Z) :
    ∃ g : Test L Z, g.elem ν ≠ 0 ∧ ∀ i, (g.diff i).elem ν ≠ 0 := by
  have hL : 0 < L := Fact.out
  let x : Chart := (0, L/2, 0)
  have hx : x ∈ strip L Z := ⟨⟨half_pos hL, by simp [x]; linarith⟩, h0⟩
  obtain ⟨g,hg⟩ := prescribed hZ hx
  refine ⟨g, ?_, ?_⟩
  · intro he
    have hz := elem_zero hZ hν he
    have h := hg 0
    change partialD (axis 0) g.val (cover L x) = 1 at h
    simp [hz, partialD] at h
  · intro i he
    have hz := elem_zero hZ hν he
    have h := hg i
    rw [hz, Pi.zero_apply] at h
    exact zero_ne_one h

theorem interior_nonzero (L : ℝ) [Fact (0 < L)] {h : ℝ} (hh : 0 < h) :
    ∃ φ ∈ (interior L h).jets, φ.1 ≠ 0 ∧ ∀ i, φ.2 i ≠ 0 := by
  obtain ⟨g, hg⟩ := nonzero_jet (Z := depth h) isOpen_Ioo (inside_eq L h)
    (by constructor <;> linarith)
  exact ⟨g.jet _, mem_interior.mpr ⟨g,rfl⟩, hg⟩

theorem exterior_nonzero (L : ℝ) [Fact (0 < L)] :
    ∃ φ ∈ (exterior L).jets, φ.1 ≠ 0 ∧ ∀ i, φ.2 i ≠ 0 := by
  obtain ⟨g, hg⟩ := nonzero_jet (L := L) (ν := transverse L) isOpen_univ
    (by simp [cross, transverse]) (mem_univ _)
  exact ⟨g.jet _, mem_exterior.mpr ⟨g,rfl⟩, hg⟩

end MicromagneticDynamicsLaw.Noether.TestFamily
