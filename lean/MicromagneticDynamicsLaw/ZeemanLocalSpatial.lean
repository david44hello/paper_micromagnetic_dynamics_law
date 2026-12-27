-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsTorus
public import MicromagneticDynamicsLaw.ZeemanLocalTime

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ZeemanLocal
open MeasureTheory Filter Topology Set MicromagneticDynamicsLaw.Dynamics
open scoped RealInnerProductSpace

variable {m : Event → Spin} {h R : ℝ} {B ref : Spin}

/-! ## Spatial cancellation and compact cells -/

def axis (v : Plane) : Event := (0,0,v)

def shift (m : Event → Spin) (t : ℝ) (v : Plane) (r : ℝ) (p : Space) : Spin :=
  m ((t,p) + r • axis v)

theorem shift_derivative (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R) (v : Plane) {p : Space}
    (hp : p ∈ slab h) :
    HasDerivAt (fun r => shift m t v r p) (D (axis v) m (t,p)) 0 := by
  let l := fun r : ℝ => (t,p) + r • axis v
  have h0 : l 0 = (t,p) := by simp [l]
  have hl : HasDerivAt l (axis v) 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const (axis v)).const_add (t,p))
  have hf : DifferentiableAt ℝ m (l 0) := h0.symm ▸
    (H.smooth _ ⟨ht,hp⟩).differentiableAt (by norm_num)
  have he := hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  rw [h0] at he
  exact he

theorem line_projection (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R) {z : ℝ} (hz : z ∈ layer h)
    (B ref : Spin) (v x : Plane) :
    HasLineDerivAt ℝ (fun y => projection m B ref t (z,y))
      (work m B (axis v) t (z,x)) x v := by
  have he := shift_derivative H ht v (p := (z,x)) ⟨hz,mem_univ _⟩
  have hd := (hasDerivAt_const (0:ℝ) B).inner ℝ (he.sub_const ref)
  simpa [HasLineDerivAt, projection, work, shift, axis, Prod.mk_add_mk, Prod.smul_mk] using hd

/-- Integration by parts against one gives zero planar force for a uniform field. -/
theorem spatial_slab (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R) (B ref : Spin) (v : Plane)
    (hf : Integrable (projection m B ref t) (volume.restrict (slab h)))
    (hg : Integrable (work m B (axis v) t) (volume.restrict (slab h))) :
    (∫ p in slab h, work m B (axis v) t p) = 0 := by
  have he : volume.restrict (slab h) =
      (volume.restrict (layer h)).prod (volume : Measure Plane) := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [he] at hf hg ⊢
  rw [integral_prod _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (layer h) from measurableSet_Icc),
    hf.prod_right_ae, hg.prod_right_ae] with z hz h1 h2
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Plane))
    (f := fun _ => (1:ℝ)) (f' := fun _ => 0)
    (g := fun y => projection m B ref t (z,y)) (g' := fun y => work m B (axis v) t (z,y))
    (v := v) (by simp) (by simpa using h2) (by simpa using h1)
    (fun x _ => hasDerivAt_const (0:ℝ) (1:ℝ)) (fun x _ => line_projection H ht hz B ref v x)
  simpa using e

/-- Only equality on the paired faces at the test time is required. -/
structure Faces (m : Event → Spin) (C : Box) (h t : ℝ) : Prop where
  x : ∀ z ∈ layer h, ∀ y ∈ Icc C.c C.d, m (t,z,C.b,y) = m (t,z,C.a,y)
  y : ∀ z ∈ layer h, ∀ x ∈ Icc C.a C.b, m (t,z,x,C.d) = m (t,z,x,C.c)

variable {C : Box}

/-- Periods of the spatial slice alone imply the matching of the faces. -/
theorem faces_of_periods {t : ℝ}
    (hx : Function.Periodic (fun p : Space => m (t,p)) (0,C.b-C.a,0))
    (hy : Function.Periodic (fun p : Space => m (t,p)) (0,0,C.d-C.c)) :
    Faces m C h t where
  x z _ y _ := by simpa [Prod.mk_add_mk] using hx (z,C.a,y)
  y z _ x _ := by simpa [Prod.mk_add_mk] using hy (z,x,C.c)

theorem faces_of_periodic (hp : PeriodicCell m C) (h t : ℝ) : Faces m C h t := by
  apply faces_of_periods
  · intro p
    simpa [Prod.mk_add_mk] using hp.x (t,p)
  · intro p
    simpa [Prod.mk_add_mk] using hp.y (t,p)

/-- Opposite faces cancel without imposing periods on any continuation. -/
theorem spatial_cell (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    (B : Spin) (hp : Faces m C h t) :
    (∫ p in C.cell h, work m B X t p) = 0 ∧ (∫ p in C.cell h, work m B Y t p) = 0 := by
  obtain ⟨u,he⟩ := H.extension
  let f := fun q : Event => ⟪B,u.m q⟫
  have hf : ContDiff ℝ 1 f := contDiff_const.inner ℝ (u.smooth.of_le (by norm_num))
  have eq (v : Event) : (∫ p in C.cell h, work m B v t p) =
      ∫ p in C.cell h, D v f (t,p) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (C.compact h).measurableSet] with p hmem
    have hpt : (t,p) ∈ cylinder h 0 R := ⟨ht,C.subset_slab _ hmem⟩
    rw [work, ← H.agree_D he v hpt]
    unfold D f
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (u.smooth.differentiable (by norm_num) _) v]
    simp
  have ef {z : ℝ} (hz : z ∈ layer h) (x y : ℝ) : f (t,z,x,y) = ⟪B,m (t,z,x,y)⟫ :=
    congrArg (fun w => ⟪B,w⟫) (he (show (t,z,x,y) ∈ cylinder h 0 R from ⟨ht,hz,mem_univ _⟩))
  rw [eq X,eq Y,C.integral_X h hf t,C.integral_Y h hf t]
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (layer h) from measurableSet_Icc)] with z hz
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [ef hz,ef hz,hp.x z hz y hy,sub_self,Pi.zero_apply]
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (layer h) from measurableSet_Icc)] with z hz
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [ef hz,ef hz,hp.y z hz x hx,sub_self,Pi.zero_apply]

/-- All directional derivative pairings, including time work, exist on a compact
cell for any field value at the test time. -/
theorem work_cell (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    (C : Box) (B : Spin) (v : Event) :
    IntegrableOn (work m B v t) (C.cell h) := by
  have hc : ContinuousOn (fun p => D v m (t,p)) (C.cell h) := fun p hp =>
    ((partial_cont (H.smooth (t,p) ⟨ht,C.subset_slab h hp⟩) v).comp
      (f := fun p => (t,p)) (by fun_prop)).continuousWithinAt
  exact (hc.integrableOn_compact (μ := volume) (C.compact h)).const_inner B

theorem projection_cell (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    (C : Box) (B ref : Spin) : IntegrableOn (projection m B ref t) (C.cell h) := by
  have hc : ContinuousOn (fun p => m (t,p) - ref) (C.cell h) := fun p hp =>
    (((H.smooth (t,p) ⟨ht,C.subset_slab h hp⟩).continuousAt.comp (f := fun p => (t,p))
      (by fun_prop)).sub continuousAt_const).continuousWithinAt
  exact (hc.integrableOn_compact (μ := volume) (C.compact h)).const_inner B

theorem velocity_cell (H : SmoothSlab m h 0 R) (C : Box) :
    Integrable (D T m) (measure (C.cell h) R) := by
  rw [measure,Measure.prod_restrict]
  have hc : ContinuousOn (D T m) (Icc 0 R ×ˢ C.cell h) :=
    fun q hq => (partial_cont (H.smooth q ⟨hq.1,C.subset_slab h hq.2⟩) T).continuousWithinAt
  exact hc.integrableOn_compact (isCompact_Icc.prod (C.compact h))

/-- Compactness allows differentiation even at the endpoints under the ambient
smoothness in `SmoothSlab`. The common neighborhood is obtained from the slice. -/
theorem derivative_cell (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    (C : Box) (B ref : Spin) :
    HasDerivAt (energy m (C.cell h) B ref) (-power m (C.cell h) B t) t := by
  have hsub : {t} ×ˢ C.cell h ⊆ good m := by
    rintro ⟨s,p⟩ ⟨hs,hp⟩
    have e : s = t := hs
    subst s
    exact H.subset_good ⟨ht,C.subset_slab h hp⟩
  obtain ⟨U,V,hU,_,htU,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (C.compact h) (good_open m) hsub
  obtain ⟨a,b,_,hab,hI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hU.mem_nhds (htU (mem_singleton t)))
  have smooth (s : ℝ) (hs : s ∈ Icc a b) (p : Space) (hp : p ∈ C.cell h) :
      ContDiffAt ℝ 2 m (s,p) := (hUV (show (s,p) ∈ U ×ˢ V from ⟨hI hs,hV hp⟩)).1
  have hc : ContinuousOn (rate m B) (Icc a b ×ˢ C.cell h) :=
    fun q hq => (continuousAt_const.inner
      (partial_cont (smooth q.1 hq.1 q.2 hq.2) T)).continuousWithinAt
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod (C.compact h)).exists_bound_of_continuousOn hc
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => L)
    (F := projection m B ref) (F' := work m B T) hab ?_
    (projection_cell H ht C B ref) (work_cell H ht C B T).aestronglyMeasurable ?_
    (integrableOn_const (C.compact h).measure_lt_top.ne) ?_).2.neg
  · filter_upwards [hab] with s hs
    have hf : ContinuousOn (projection m B ref s) (C.cell h) := fun p hp =>
      (continuousAt_const.inner (((smooth s hs p hp).continuousAt.comp
        (f := fun p => (s,p)) (by fun_prop)).sub continuousAt_const)).continuousWithinAt
    exact hf.aestronglyMeasurable (C.compact h).measurableSet
  · filter_upwards [ae_restrict_mem (C.compact h).measurableSet] with p hp s hs
    exact hL (s,p) ⟨hs,hp⟩
  · filter_upwards [ae_restrict_mem (C.compact h).measurableSet] with p hp s hs
    have hd : HasDerivAt (fun r => m (r,p)) (D T m (s,p)) s :=
      ((smooth s hs p hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
        (l := m) (l' := fderiv ℝ m (s,p))
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s p))
    simpa only [projection,work,inner_zero_left,add_zero] using
      (hasDerivAt_const s B).inner ℝ (hd.sub_const ref)

end MicromagneticDynamicsLaw.ZeemanLocal
