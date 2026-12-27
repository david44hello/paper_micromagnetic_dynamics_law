-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainSobolev

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Stress

/-! # The H¹ graph on the infinite slab -/

variable {F : Film} {ref B : Vec}

/-- The graph norm completion of smooth localized profiles. Integrability
is required of the excess and the three actual spatial derivatives. -/
def slabGraph (F : Film) (ref : Vec) : Submodule ℝ (JetSpace F) :=
  (Submodule.span ℝ ((jets F ref).encode '' {m : Space → Vec |
    (∀ p ∈ slab F.h, ContDiffAt ℝ 1 m p) ∧
    MemLp (fun p => m p - ref) 2 F.μ ∧
    MemLp (D (planeDir ex) m) 2 F.μ ∧ MemLp (D (planeDir ey) m) 2 F.μ ∧
    MemLp (D normal m) 2 F.μ})).topologicalClosure

def localized (F : Film) (ref : Vec) := (jets F ref).restrict (slabGraph F ref)

/-- The x and y bounds are already part of the film. Only the thickness
column of the paper's spatial H¹ assumption is supplied separately. -/
theorem jets_in_slab (hs : F.S = slab F.h) (hl : Localization F B ref)
    (hz : ∀ t, 0 ≤ t → MemLp (partialField F.m t (0,normal)) 2 F.μ) :
    (jets F ref).LiesIn (slabGraph F ref) := by
  intro t ht v a
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  have he : shift F.m t v a = fun q => F.m (t,q + planeDir (a • v)) := by
    funext q
    rw [move_shift]
    exact congrArg (fun p => F.m (t,p)) (Prod.ext (add_zero _).symm rfl)
  have hd (d : Space) (hm : MemLp (partialField F.m t (0,d)) 2 F.μ) :
      MemLp (D d (shift F.m t v a)) 2 F.μ := by
    apply (hm.comp_measurePreserving (move_mp hs (a • v))).ae_eq
    filter_upwards [ae_restrict_mem F.measurable] with p hp
    have hp' := move_mem (F.sub hp) (a • v)
    have he' : p + planeDir (a • v) = move (a • v) p := Prod.ext (add_zero _) rfl
    rw [he,show D d (fun q => F.m (t,q + planeDir (a • v))) p =
        D d (fun q => F.m (t,q)) (p + planeDir (a • v)) from
          DFunLike.congr_fun (fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => F.m (t,q))
            (x := p) (planeDir (a • v))) d,he',
        Compact.column_shift ((F.regular ht hp').differentiableAt (by norm_num))]
    rfl
  refine ⟨shift F.m t v a,⟨?_,?_,hd _ (F.mem ht (v := X) (by simp)),
    hd _ (F.mem ht (v := Y) (by simp)),hd _ (hz t ht)⟩,rfl⟩
  · intro p hp
    rw [he]
    have hp' : p + planeDir (a • v) ∈ slab F.h := by simpa [slab,planeDir] using hp
    have hc : ContDiffAt ℝ 1 F.m (t,p + planeDir (a • v)) :=
      (F.regular ht hp').of_le (by norm_num)
    exact hc.comp p
      (f := fun q => (t,q + planeDir (a • v))) (by fun_prop)
  · simp_rw [move_shift]
    exact (deviation_mem hl ht).comp_measurePreserving (move_mp hs _)

theorem localized_represents (hs : F.S = slab F.h) (hl : Localization F B ref)
    (hz : ∀ t, 0 ≤ t → MemLp (partialField F.m t (0,normal)) 2 F.μ) :
    (localized F ref).Represents ref :=
  (jets_in_slab hs hl hz).represents (jets_represents hl)

theorem localized_motion (hs : F.S = slab F.h) (hl : Localization F B ref)
    (hz : ∀ t, 0 ≤ t → MemLp (partialField F.m t (0,normal)) 2 F.μ)
    (hm : (jets F ref).Motion) : (localized F ref).Motion :=
  (jets_in_slab hs hl hz).motion (Submodule.isClosed_topologicalClosure _) hm

end MicromagneticDynamicsLaw.PlaneChain
