-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressEnergy

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

open scoped Matrix ContDiff

/-! ## The three-dimensional magnetostatic quadratic form

The exterior is all of space. The planar translations commute with zero
extension and the projection onto the closed span of compact test gradients.
-/

namespace Demag

abbrev Outer := Field (volume : Measure Space)

def restrict (F : Film) : Outer →L[ℝ] Field F.μ := LpToLpRestrictCLM Space Vec ℝ volume 2 F.S
def extend (F : Film) : Field F.μ →L[ℝ] Outer := (restrict F).adjoint

variable {F : Film}

theorem restrict_ae (F : Film) (w : Outer) : restrict F w =ᵐ[F.μ] w :=
  LpToLpRestrictCLM_coeFn ℝ F.S w

theorem extend_ae (u : Field F.μ) : extend F u =ᵐ[volume] F.S.indicator u := by
  have hi : MemLp (F.S.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict F.measurable.nullMeasurableSet).mpr (Lp.memLp u)
  suffices h : extend F u = hi.toLp _ by rw [h]; exact hi.coeFn_toLp
  apply ext_inner_right ℝ
  intro w
  rw [extend,ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def]
  have he (f : Space → ℝ) : (∫ p, f p ∂F.μ) = ∫ p, F.S.indicator f p := by
    rw [integral_indicator F.measurable]
  rw [he]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp,(ae_restrict_iff' F.measurable).mp (restrict_ae F w)]
    with p hp hw
  rw [hp]
  by_cases h : p ∈ F.S
  · rw [indicator_of_mem h,indicator_of_mem h,hw h]
  · simp [h]

theorem outer_mp (a : Dynamics.Plane) :
    MeasurePreserving (move a) (volume : Measure Space) volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id _).prod (measurePreserving_add_right (volume : Measure Dynamics.Plane) a)

def slide (a : Dynamics.Plane) : Outer →ₗᵢ[ℝ] Outer :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (outer_mp a)

theorem slide_ae (a : Dynamics.Plane) (u : Outer) :
    ∀ᵐ p ∂volume, slide a u p = u (move a p) :=
  Lp.coeFn_compMeasurePreserving u (outer_mp a)

theorem slide_inv (a : Dynamics.Plane) (u : Outer) : slide a (slide (-a) u) = u := by
  apply Lp.ext
  filter_upwards [slide_ae a (slide (-a) u),
    (outer_mp a).quasiMeasurePreserving.ae (slide_ae (-a) u)] with p hp hq
  rw [hp,hq]
  simp

theorem extend_pull (hS : F.S = slab F.h) (a : Dynamics.Plane) (u : Field F.μ) :
    extend F (pull hS a u) = slide a (extend F u) := by
  apply Lp.ext
  filter_upwards [extend_ae (pull hS a u),slide_ae a (extend F u),
    (outer_mp a).quasiMeasurePreserving.ae (extend_ae u),
    (ae_restrict_iff' F.measurable).mp (pull_ae hS a u)] with p hp hs he ht
  have hm : move a p ∈ F.S ↔ p ∈ F.S := by
    rw [hS]
    simp [slab]
  rw [hp,hs,he]
  by_cases h : p ∈ F.S
  · rw [indicator_of_mem h,indicator_of_mem (hm.mpr h),ht h]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt hm.mp h)]

/-- The Cartesian gradient of a scalar potential in physical x, y, z order. -/
def grad (φ : Space → ℝ) (p : Space) : Vec :=
  WithLp.toLp 2 ![D (planeDir ex) φ p,D (planeDir ey) φ p,D normal φ p]

theorem grad_square {φ : Space → ℝ} (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    MemLp (grad φ) 2 volume := by
  let pack (l : Space →L[ℝ] ℝ) : Vec :=
    WithLp.toLp 2 ![l (planeDir ex),l (planeDir ey),l normal]
  have hp : Continuous pack := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (show Continuous (fun l : Space →L[ℝ] ℝ =>
        ![l (planeDir ex),l (planeDir ey),l normal]) from ?_)
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hz : pack 0 = 0 := by
    ext i
    fin_cases i <;> simp [pack]
  exact (hp.comp (hc.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
    ((hk.fderiv (𝕜 := ℝ)).comp_left hz)

def gradients : Set Outer :=
  {w | ∃ φ : Space → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ w =ᵐ[volume] grad φ}

def potentialSpace : Submodule ℝ Outer := (Submodule.span ℝ gradients).topologicalClosure

theorem slide_gradient (a : Dynamics.Plane) (w : Outer) (hw : w ∈ gradients) :
    slide a w ∈ gradients := by
  obtain ⟨φ,hφ,hk,he⟩ := hw
  let ψ (p : Space) := φ (p + planeDir a)
  have hψ : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport φ) from hk).image (continuous_id.sub (continuous_const (y := planeDir a))))
    intro p hp
    exact ⟨p + planeDir a,subset_closure (show p + planeDir a ∈ Function.support φ from hp),
      add_sub_cancel_right _ _⟩
  refine ⟨ψ,hφ.comp (f := fun p => p + planeDir a) (by fun_prop),hψ,?_⟩
  filter_upwards [slide_ae a w,(outer_mp a).quasiMeasurePreserving.ae he] with p hp hq
  rw [hp,hq,show move a p = p + planeDir a from Prod.ext (add_zero _).symm rfl]
  simp only [grad,D,ψ,fderiv_comp_add_right]

theorem stable (a : Dynamics.Plane) (w : Outer) (hw : w ∈ potentialSpace) :
    slide a w ∈ potentialSpace := by
  let V := potentialSpace.comap (slide a).toLinearMap
  have hV : IsClosed (V : Set Outer) :=
    (Submodule.isClosed_topologicalClosure _).preimage (slide a).continuous
  have h : potentialSpace ≤ V := by
    apply Submodule.topologicalClosure_minimal _ _ hV
    apply Submodule.span_le.mpr
    intro u hu
    exact (Submodule.span ℝ gradients).le_topologicalClosure
      (Submodule.subset_span (slide_gradient a u hu))
  exact h hw

instance : potentialSpace.HasOrthogonalProjection := by unfold potentialSpace; infer_instance

/-- Helmholtz gradient projection. -/
def P := potentialSpace.starProjection

theorem project_slide (a : Dynamics.Plane) (w : Outer) :
    P (slide a w) = slide a (P w) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (stable a _ (potentialSpace.orthogonalProjectionOnto w).property)
  intro u hu
  rw [← map_sub,← slide_inv a u,LinearIsometry.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _ (stable (-a) u hu)


/-- The physical quadratic term, with k equal to the permeability times
the squared saturation magnetization. The linear reference term is separate. -/
def interaction (F : Film) (k : ℝ) : Interaction F where
  value u := k / 2 * ⟪P (extend F u),extend F u⟫
  source u := k • restrict F (P (extend F u))

theorem value (k : ℝ) (u : Field F.μ) :
    (interaction F k).value u = k / 2 * ‖P (extend F u)‖ ^ 2 := by
  have h := Submodule.starProjection_inner_eq_zero (extend F u) _
    (potentialSpace.orthogonalProjectionOnto (extend F u)).property
  change ⟪extend F u - P (extend F u),P (extend F u)⟫ = 0 at h
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  change k / 2 * ⟪P (extend F u),extend F u⟫ = _
  rw [real_inner_comm,sub_eq_zero.mp h]

theorem regular (k : ℝ) (u : Field F.μ) : (interaction F k).Regular u := by
  let Z := extend F
  have hd := ((P.comp Z).hasFDerivAt (x := u)).inner ℝ Z.hasFDerivAt
  apply (hd.const_mul (k / 2)).congr_fderiv
  ext w
  change k / 2 * (⟪P (Z u),Z w⟫ + ⟪P (Z w),Z u⟫) =
    ⟪k • restrict F (P (Z u)),w⟫
  have hsym : ⟪P (Z w),Z u⟫ = ⟪P (Z u),Z w⟫ := by
    rw [P,Submodule.inner_starProjection_left_eq_right,real_inner_comm]
  have hr : ⟪P (Z u),Z w⟫ = ⟪restrict F (P (Z u)),w⟫ :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [hsym,hr,real_inner_smul_left]
  ring

theorem invariant (hS : F.S = slab F.h) (k : ℝ) : (interaction F k).Invariant hS := by
  intro a u
  rw [value,value,extend_pull hS,project_slide,LinearIsometry.norm_map]

/-- The source is the restriction of the exterior projected zero extension. -/
theorem source_ae (k : ℝ) (u : Field F.μ) :
    ∀ᵐ p ∂F.μ, (interaction F k).source u p = k • P (extend F u) p := by
  filter_upwards [Lp.coeFn_smul k (restrict F (P (extend F u))),
    restrict_ae F (P (extend F u))] with p h e
  change (k • restrict F (P (extend F u)) : Field F.μ) p = _
  rw [h,Pi.smul_apply,e]

/-- Translation of the actual projection energy on the infinite slab.
No hypothesis on the action of translations on the demagnetizing field is needed. -/
theorem translation {L : Flow F} {t k : ℝ} {e : Density} {ref c B : Vec} {pin : Field F.μ}
    (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t))
    (hn : Natural F e (profile F t) (remainder L (interaction F k) ref c B pin t)) :
    L.Translation (energy F e (interaction F k) ref c) B pin t :=
  Stress.translation hS ht hd he (invariant hS k) (regular k _) hn

end Demag

end MicromagneticDynamicsLaw.Stress
