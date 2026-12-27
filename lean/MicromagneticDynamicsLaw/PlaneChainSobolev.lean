-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainCell

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Stress

/-! # Closed graphs as configuration spaces

Taking derivatives in a closed subspace ensures that Robin tests are compatible
jets, with no variation of gradient columns independently of the field.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Film} {ref : Vec} {t : ℝ}

namespace Chart

def restrict (C : Chart F E) (S : Submodule ℝ E) : Chart F S where
  encode m := by
    classical
    exact if h : C.encode m ∈ S then ⟨C.encode m,h⟩ else 0
  value := C.value.comp S.subtypeL

def LiesIn (C : Chart F E) (S : Submodule ℝ E) : Prop :=
  ∀ t, 0 ≤ t → ∀ v a, C.orbit t v a ∈ S

variable {C : Chart F E} {S : Submodule ℝ E}

theorem LiesIn.orbit (h : C.LiesIn S) (ht : 0 ≤ t) (v : Dynamics.Plane) (a : ℝ) :
    ((C.restrict S).orbit t v a : E) = C.orbit t v a := by
  have he : C.encode (shift F.m t v a) ∈ S := h t ht v a
  simp [Chart.orbit,restrict,he]

theorem LiesIn.path (h : C.LiesIn S) (ht : 0 ≤ t) :
    ((C.restrict S).path t : E) = C.path t := by
  simpa only [orbit_zero] using h.orbit ht ex 0

theorem LiesIn.represents (h : C.LiesIn S) (hr : C.Represents ref) :
    (C.restrict S).Represents ref := by
  intro t ht v a
  change ∀ᵐ p ∂F.μ, C.value ((C.restrict S).orbit t v a : E) p = _
  rw [h.orbit ht.le]
  exact hr t ht v a

theorem differentiable_restrict (hs : IsClosed (S : Set E)) {u : ℝ → S} {f : ℝ → E}
    (he : ∀ᶠ s in 𝓝 t, (u s : E) = f s) (hd : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ u t := by
  have hv : HasDerivAt (fun s => (u s : E)) (deriv f t) t :=
    hd.hasDerivAt.congr_of_eventuallyEq he
  have hl := hasDerivAt_iff_tendsto_slope.mp hv
  have hm : deriv f t ∈ S := by
    apply hs.mem_of_tendsto hl
    filter_upwards with s
    rw [slope_def_module]
    exact S.smul_mem _ (S.sub_mem (u s).property (u t).property)
  suffices HasDerivAt u (⟨deriv f t,hm⟩ : S) t from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope,tendsto_subtype_rng]
  apply hl.congr
  intro s
  simp only [slope_def_module,Submodule.coe_smul,Submodule.coe_sub]

theorem LiesIn.motion (h : C.LiesIn S) (hs : IsClosed (S : Set E)) (hm : C.Motion) :
    (C.restrict S).Motion := by
  constructor
  · intro t ht v hv
    exact differentiable_restrict hs (.of_forall (h.orbit ht.le v)) (hm.spatial t ht v hv)
  · filter_upwards [hm.temporal] with t hd ht
    apply differentiable_restrict hs _ (hd ht)
    filter_upwards [lt_mem_nhds ht] with s h₁ using h.path h₁.le
  · intro r hr
    have ha : AbsolutelyContinuousOnInterval (fun s => ((C.restrict S).path s : E)) 0 r := by
      apply (hm.ac r hr).congr
      rw [uIcc_of_le hr.le]
      exact fun _ h₁ => (h.path h₁.1).symm
    exact ha

end Chart

abbrev JetSpace (F : Film) := ((Field F.μ × Field F.μ) × Field F.μ) × Field F.μ

/-- H¹ graph defined by completion of C¹ periodic fields in the first jet norm.
Only the field coordinate is reference-subtracted, with a constant reference. -/
def periodicGraph (F : Film) (A : Box) (ref : Vec) : Submodule ℝ (JetSpace F) :=
  (Submodule.span ℝ ((jets F ref).encode '' {m : Space → Vec |
    (∀ p ∈ slab F.h, ContDiffAt ℝ 1 m p) ∧ PeriodicCell (fun p => m p.2) A})).topologicalClosure

def periodic (F : Film) (A : Box) (ref : Vec) := (jets F ref).restrict (periodicGraph F A ref)

theorem jets_in_graph {A : Box} (hp : PeriodicCell F.m A) (ref : Vec) :
    (jets F ref).LiesIn (periodicGraph F A ref) := by
  intro t ht v a
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨shift F.m t v a,⟨?_,hp.width,hp.height,?_,?_⟩,rfl⟩
  · intro p h
    have he : (t,p) + a • axis v = (t,move (a • v) p) := by
      simp [axis,Prod.mk_add_mk,Prod.smul_mk]
      exact Prod.ext (add_zero _) rfl
    have hc : ContDiffAt ℝ 1 F.m ((t,p) + a • axis v) := by
      rw [he]
      exact (F.regular ht (move_mem h _)).of_le (by norm_num)
    exact hc.comp p (f := fun q => (t,q) + a • axis v) (by fun_prop)
  · rintro ⟨s,z,x,y⟩
    rcases v with ⟨vx,vy⟩
    simpa [shift,axis,Prod.mk_add_mk,Prod.smul_mk,add_right_comm] using
      hp.x ((t,z,x,y) + a • axis (vx,vy))
  · rintro ⟨s,z,x,y⟩
    rcases v with ⟨vx,vy⟩
    simpa [shift,axis,Prod.mk_add_mk,Prod.smul_mk,add_right_comm] using
      hp.y ((t,z,x,y) + a • axis (vx,vy))

theorem periodic_represents {A : Box} (hs : F.S = A.cell F.h) (hp : PeriodicCell F.m A)
    (ref : Vec) : (periodic F A ref).Represents ref :=
  (jets_in_graph hp ref).represents (jets_represents (Localization.periodic hs 0 ref))

theorem periodic_motion {A : Box} (hs : F.S = A.cell F.h) (hp : PeriodicCell F.m A)
    (ref : Vec) : (periodic F A ref).Motion :=
  (jets_in_graph hp ref).motion (Submodule.isClosed_topologicalClosure _) (jets_motion_cell hs ref)

end MicromagneticDynamicsLaw.PlaneChain
