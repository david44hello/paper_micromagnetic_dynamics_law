-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressDemag
public import MicromagneticDynamicsLaw.StressMaterial

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-! ## A localized texture with a nonzero pointwise translation pairing -/

namespace Example

open Wave

def ref : Vec := polar 0 0
def B : Vec := vec 1 0 0

/-- A compact planar meridional perturbation of the north pole. -/
def m (p : Event) := polar (cut 0 p.2.2 * p.2.2.1) 0

theorem smooth : ContDiff ℝ 2 m := by
  have hc : ContDiff ℝ 2 (cut 0) :=
    bump.contDiff.comp (f := fun x : Dynamics.Plane => (radius 0)⁻¹ • x) (by fun_prop)
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> simp [m,polar,vec] <;> fun_prop

theorem outside {p : Event} (hp : 2 * radius 0 < ‖p.2.2‖) : m p = ref := by
  rw [m,cut_zero 0 hp.le,zero_mul]
  rfl

theorem D_outside (v : Event) {p : Event} (hp : 2 * radius 0 < ‖p.2.2‖) :
    D v m p = 0 := by
  have h : m =ᶠ[𝓝 p] fun _ => ref :=
    eventually_of_mem ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd).norm).mem_nhds hp)
      (fun _ hq => outside hq)
  rw [D,h.fderiv_eq]
  simp

theorem static (t : ℝ) (p : Space) : D T m (t,p) = 0 := by
  have h : HasDerivAt (fun s => m (s,p)) (D T m (t,p)) t :=
    ((smooth.differentiable (by norm_num)) (t,p)).hasFDerivAt.comp_hasDerivAt t
      (l := m) (l' := fderiv ℝ m (t,p)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))
  exact h.unique (hasDerivAt_const t (m (t,p)))

theorem center (t : ℝ) : ⟪B,D X m (t,0,0,0)⟫ = 1 := by
  have h : HasDerivAt (fun s => m (t,0,s,0)) (D X m (t,0,0,0)) 0 :=
    ((smooth.differentiable (by norm_num)) (t,0,0,0)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (l := m) (l' := fderiv ℝ m (t,0,0,0))
      ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_const 0 0).prodMk
        ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 0))))
  have hg : HasDerivAt (fun s : ℝ => cut 0 (s,0) * s) 1 0 := by
    apply (hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (radius_pos 0)] with s hs
    have hs' : ‖((s,0) : Dynamics.Plane)‖ ≤ radius 0 := by
      rw [Metric.mem_ball,dist_zero_right] at hs
      simpa [Prod.norm_def] using hs.le
    rw [cut_one 0 hs',one_mul]
  rw [h.unique (polar_latitude 0 hg),spin_dot]
  simp [W,B,vec]

theorem spatial_integral {E : Type*} [NormedAddCommGroup E] {f : Space → E} (hc : Continuous f)
    (h : ∀ p, 2 * radius 0 < ‖p.2‖ → f p = 0) : IntegrableOn f (slab 1) := by
  apply (hc.continuousOn.integrableOn_compact ((square 0).compact 1)).of_forall_sdiff_eq_zero
    (slab_measurable _)
  intro p hp
  exact h p (outside_square (fun h' => hp.2 ⟨hp.1.1,h'⟩))

theorem cont (v : Event) : Continuous (D v m) := (smooth_D smooth v).continuous

theorem spatial_square (v : Event) (t : ℝ) :
    MemLp (fun p => D v m (t,p)) 2 (volume.restrict (slab 1)) := by
  have hc : Continuous (fun p => D v m (t,p)) := (cont v).comp (by fun_prop)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact spatial_integral (hc.norm.pow 2) fun p hp => by
    simp [D_outside v (p := (t,p)) hp]

theorem window_square (v : Event) (r : ℝ) : MemLp (D v m) 2 (window 1 0 r) := by
  rw [memLp_two_iff_integrable_sq_norm (cont v).aestronglyMeasurable,window,Measure.prod_restrict]
  have hi := ((cont v).norm.pow 2).continuousOn.integrableOn_compact
    ((show IsCompact (Icc 0 r) from isCompact_Icc).prod ((square 0).compact 1)) (μ := volume)
  apply hi.of_forall_sdiff_eq_zero (measurableSet_Icc.prod (slab_measurable _))
  intro p hp
  have h := outside_square (n := 0) (p := p.2.2)
    (fun h' => hp.2 ⟨hp.1.1,hp.1.2.1,h'⟩)
  simp [D_outside v (p := p) h]

theorem finite {r : ℝ} (hr : 0 < r) : FiniteEnergy m 1 0 r := by
  refine ⟨hr.le,window_square X _,window_square Y _,window_square T _,
    fun t _ => spatial_square X t,fun t _ => spatial_square Y t,?_⟩
  intro t _
  have h := (smooth_area smooth X Y).continuous
  apply spatial_integral
  · unfold radial
    fun_prop
  intro p hp
  simp [area,triple,D_outside X (p := (t,p)) hp]

def film : Film where
  m := m
  h := 1
  S := slab 1
  smooth _ hr := ⟨one_pos,hr,fun _ _ => smooth.contDiffAt,fun _ _ => polar_unit _ _⟩
  domain := .inl ⟨rfl,fun _ hr => ⟨finite hr,fun t _ => spatial_square T t⟩⟩


theorem support_integral (t : ℝ) (v : Event) :
    Integrable (partialField film.m t v) film.μ :=
  spatial_integral ((cont v).comp (show Continuous (fun p : Space => (t,p)) by fun_prop))
    (fun p hp => D_outside v (p := (t,p)) hp)

theorem decay (t : ℝ) : Decay film t ref := by
  refine ⟨?_,support_integral t X,support_integral t Y⟩
  apply spatial_integral (f := fun p => m (t,p) - ref)
  · exact (smooth.continuous.comp (by fun_prop)).sub continuous_const
  intro p hp
  rw [outside (p := (t,p)) hp,sub_self]

/-- Linear spin energy balanced by the applied field. -/
def linear : Jet →L[ℝ] ℝ := (innerSL ℝ B).comp (ContinuousLinearMap.fst _ _ _)
def localDensity : Density := fun _ j => linear j - linear (base ref)

theorem diff (z : ℝ) (j : Jet) : HasFDerivAt (localDensity z) linear j :=
  linear.hasFDerivAt.sub_const _

set_option synthInstance.maxHeartbeats 80000 in
theorem linear_derivative (z : ℝ) (j : Jet) : fderiv ℝ (localDensity z) j = linear :=
  (diff z j).fderiv

theorem material : Material film.h localDensity ref := by
  refine ⟨?_,?_,fun z _ j => (diff z j).differentiableAt,fun _ _ => sub_self _,
    ‖linear‖,norm_nonneg _,?_⟩
  · exact (linear.continuous.comp continuous_snd).continuousOn.sub continuousOn_const
  · simp_rw [linear_derivative]
    exact continuousOn_const
  intro z _ j
  rw [linear_derivative]
  exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))

def flow : Flow film where
  s := 1
  γ := 1
  α := 1
  β := 0
  u := 0
  pol := B
  d := 0
  hd := MemLp.zero
  H := 0
  equation t _ := by
    filter_upwards with p
    simp [film,Gilbert,static]

/-- The pinning variation counterbalances the projected magnetostatic source.
This makes the zero effective field consistent with the stationary texture. -/
def source (t : ℝ) := (Demag.interaction film 1).source (excess film ref (profile film t))
def pin (t : ℝ) := (film.spin t).turn ((film.spin t).turn (source t))

theorem remainder_eq {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p ∂film.μ, remainder flow (Demag.interaction film 1) ref 0 B (pin t) t p =
      tangent (m (t,p)) B := by
  let q := film.spin t
  filter_upwards [q.turn_ae (q.turn (source t)),q.turn_ae (source t),q.unit]
    with p h1 h2 hu
  have hp : pin t p = -tangent (m (t,p)) (source t p) := by
    change q.turn (q.turn (source t)) p = _
    rw [h1,h2,J_sq _ _ hu]
    simp [q,Film.spin,clock_eq ht.le,film]
  have he : flow.effectiveVariation t p = 0 := by
    simp [Flow.effectiveVariation,flow,tangent]
  rw [remainder,Flow.internalGradient,he,hp,projected,add_zero]
  change 0 - -tangent (m (t,p)) (source t p) + tangent (m (t,p)) B -
    tangent (m (t,p)) (source t p) = _
  abel

theorem natural {t : ℝ} (ht : 0 < t) :
    Natural film localDensity (profile film t)
      (remainder flow (Demag.interaction film 1) ref 0 B (pin t) t) := by
  intro η hη
  refine ⟨material.test_integrable rfl ht.le hη,?_⟩
  apply integral_congr_ae
  filter_upwards [remainder_eq ht,ae_restrict_mem film.measurable] with p hp h
  rw [hp,tangent_pair _ _ _ (show ⟪m (t,p),η p⟫ = 0 from hη.tangent p h),
    variation,differential,linear_derivative]
  rfl

theorem spatial_decay {t : ℝ} (ht : 0 ≤ t) : SpatialDecay film t ref := by
  have he : partialField film.m t (0,normal) =ᵐ[film.μ] D normal (profile film t) := by
    filter_upwards [ae_restrict_mem film.measurable] with p hp
    exact (profile_partial ht hp normal).symm
  exact ⟨decay t,(support_integral t _).congr he,(spatial_square (0,normal) t).ae_eq he⟩

theorem translation {t : ℝ} (ht : 0 < t) :
    flow.Translation (energy film localDensity (Demag.interaction film 1) ref 0) B (pin t) t :=
  Demag.translation rfl ht (decay t) (material.localData (spatial_decay ht.le) ht.le)
    (natural ht)

/-- The local x-pairing equals one at the origin but integrates to zero. -/
theorem nontrivial {t : ℝ} (ht : 0 < t) :
    ⟪tangent (m (t,0,0,0)) B,D X m (t,0,0,0)⟫ = 1 ∧
    (∫ p, ⟪tangent (m (t,p)) B,D X m (t,p)⟫ ∂film.μ) = 0 := by
  constructor
  · rw [tangent_pair _ _ _ (tangent_D (smooth.differentiable (by norm_num))
      (fun _ => polar_unit _ _) _ _)]
    exact center t
  · refine Eq.trans ?_ (remainder_test rfl ht (decay t)
      (material.localData (spatial_decay ht.le) ht.le) (natural ht).cutoffs (v := ex) (by simp))
    apply integral_congr_ae
    filter_upwards [remainder_eq ht] with p hp
    rw [hp]
    rfl

end Example

end MicromagneticDynamicsLaw.Stress
