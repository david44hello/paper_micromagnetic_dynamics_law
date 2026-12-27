-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.RotateHallLaws
public import MicromagneticDynamicsLaw.DynamicsBridgeHall

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.RotateHall

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics hiding Plane Spin
open Dynamics.Bridge Skyrmion

/-- A time in a single smooth finite window. Either the full planar slab
with the spatial energy bounds or a fixed rectangular periodic cell is used.
The time derivative is needed in L² only at the evaluation time in addition
to the space-time bounds. -/
structure Slice where
  m : Event → Vec
  h : ℝ
  R : ℝ
  t : ℝ
  S : Set Space
  smooth : SmoothSlab m h 0 R
  time : t ∈ Icc 0 R
  domain : (S = slab h ∧ FiniteEnergy m h 0 R ∧
    MemLp (partialField m t T) 2 (volume.restrict S)) ∨
    ∃ B : Box, S = B.cell h ∧ PeriodicCell m B

namespace Slice

variable (F : Slice)

abbrev μ := volume.restrict F.S
def Q := number F.m F.μ F.h 0
def guiding := velocity F.m F.μ F.h F.Q F.t

theorem measurable : MeasurableSet F.S := by
  rcases F.domain with ⟨e,_⟩|⟨B,e,_⟩
  · exact e.symm ▸ slab_measurable F.h
  · exact e.symm ▸ (B.compact F.h).measurableSet

theorem sub : F.S ⊆ slab F.h := by
  rcases F.domain with ⟨e,_⟩|⟨B,e,_⟩
  · exact e.subset
  · exact e.subset.trans (B.subset_slab _)

theorem regular {p : Space} (hp : p ∈ slab F.h) :
    ContDiffAt ℝ 2 F.m (F.t,p) := F.smooth.smooth _ ⟨F.time,hp⟩

theorem tangent {p : Space} (hp : p ∈ slab F.h) (v : Event) :
    ⟪F.m (F.t,p), D v F.m (F.t,p)⟫ = 0 := by
  obtain ⟨u,he⟩ := F.smooth.extension
  have h : (F.t,p) ∈ cylinder F.h 0 F.R := ⟨F.time,hp⟩
  rw [← F.smooth.agree_D he v h, ← he h]
  exact tangent_D (u.smooth.differentiable (by norm_num)) u.unit _ _

theorem charge : number F.m F.μ F.h F.t = F.Q := by
  unfold Q μ
  rcases F.domain with ⟨e,hf,_⟩|⟨B,e,P⟩
  · rw [e]; exact F.smooth.conserved hf F.time
  · rw [e]; exact F.smooth.periodic_conserved P F.time

theorem mem {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    MemLp (partialField F.m F.t v) 2 F.μ := by
  unfold μ
  rcases F.domain with ⟨e,A,hT⟩|⟨B,e,_⟩
  · simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · rw [e]; exact A.sliceX _ F.time
    · rw [e]; exact A.sliceY _ F.time
    · exact hT
  · rw [e]
    apply square_compact (B.compact _)
    intro p hp
    exact ((continuous_partial (F.regular (B.subset_slab _ hp)) v).comp
      (show ContinuousAt (fun p => (F.t,p)) p by fun_prop)).continuousWithinAt

def spin : MicromagneticDynamicsLaw.Spin F.μ where
  m p := F.m (F.t,p)
  meas := by
    have hc : ContinuousOn (fun p => F.m (F.t,p)) F.S :=
      fun p hp => ((F.regular (F.sub hp)).continuousAt.comp
        (show ContinuousAt (fun p => (F.t,p)) p by fun_prop)).continuousWithinAt
    exact hc.aestronglyMeasurable F.measurable
  unit := ae_restrict_of_forall_mem F.measurable fun _ hp =>
    F.smooth.unit _ ⟨F.time,F.sub hp⟩

def field (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) : Field F.μ :=
  (F.mem hv).toLp (partialField F.m F.t v)

theorem coe (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) :
    ∀ᵐ p ∂F.μ, F.field v hv p = D v F.m (F.t,p) :=
  (F.mem hv).coeFn_toLp

theorem tangent_field (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) :
    F.spin.Tangent (F.field v hv) := by
  filter_upwards [F.coe v hv, ae_restrict_mem F.measurable] with p he hp
  rw [he]
  exact F.tangent (F.sub hp) v

abbrev x := F.field X (by simp)
abbrev y := F.field Y (by simp)
abbrev p := F.field T (by simp)

def instant : Instant F.μ where
  q := F.spin
  x := F.x
  y := F.y
  p := F.p
  g := 0
  tx := F.tangent_field _ _
  ty := F.tangent_field _ _

def frame := F.instant.frame
def gram := F.frame.gram F.p

theorem pairing {v w : Event}
    (hv : v ∈ ({X,Y,T} : Set Event)) (hw : w ∈ ({X,Y,T} : Set Event)) :
    ⟪F.spin.turn (F.field v hv), F.field w hw⟫ =
      ∫ p, triple (F.m (F.t,p)) (D v F.m (F.t,p)) (D w F.m (F.t,p)) ∂F.μ := by
  rw [MicromagneticDynamicsLaw.Spin.turn_inner]
  apply integral_congr_ae
  filter_upwards [F.coe v hv, F.coe w hw] with p e₁ e₂
  rw [e₁,e₂,real_inner_comm]
  rfl

theorem gyro_eq : F.frame.g = gyro F.Q F.h := by
  rw [← F.charge]
  change ⟪F.spin.turn F.x, F.y⟫ = _
  unfold x y
  rw [F.pairing]
  unfold gyro number area
  rw [integral_const_mul]
  field_simp [F.smooth.thickness.ne']

theorem P_eq : F.gram.P = Ptop F.m F.μ F.t :=
  Prod.ext (F.pairing (v := X) (w := T) (by simp) (by simp))
    (F.pairing (v := Y) (w := T) (by simp) (by simp))

theorem flux (hQ : F.Q ≠ 0) : F.gram.Flux F.guiding := by
  have he := F.smooth.guiding F.measurable F.sub hQ F.time
  rw [Gram.Flux, F.P_eq, he]
  change _ = -F.frame.g • eps F.guiding
  rw [F.gyro_eq]
  ext <;> simp [gyro, guiding, eps, smul_eq_mul]


/-- Infinitesimal rigid translation on the actual spatial domain. -/
def Rigid (v : Plane) : Prop := ∀ᵐ p ∂F.μ,
  D T F.m (F.t,p) = -(v.1 • D X F.m (F.t,p) + v.2 • D Y F.m (F.t,p))

theorem rigid {v : Plane} (H : F.Rigid v) : F.p = F.frame.rigid v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_neg (v.1 • F.x + v.2 • F.y),
    Lp.coeFn_add (v.1 • F.x) (v.2 • F.y), Lp.coeFn_smul v.1 F.x, Lp.coeFn_smul v.2 F.y,
    F.coe X (by simp), F.coe Y (by simp), F.coe T (by simp), H]
    with p hn ha h1 h2 hx hy hp he
  change F.p p = (-(v.1 • F.x + v.2 • F.y) : Field F.μ) p
  rw [hn, Pi.neg_apply, ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply]
  simpa only [Slice.x, Slice.y, Slice.p, hx, hy, hp] using he

theorem rigid_velocity {v : Plane} (H : F.Rigid v) (hq : F.Q ≠ 0) :
    F.guiding = v := by
  have hg : F.frame.g ≠ 0 := F.gyro_eq.symm ▸ gyro_ne hq F.smooth.thickness
  rw [← (F.flux hq).velocity_eq hg, gram, F.rigid H]
  exact F.frame.rigid_velocity v hg

theorem shift_derivative (v : Dynamics.Plane) {p : Space}
    (hp : p ∈ slab F.h) :
    HasDerivAt (fun r => shift F.m F.t v r p) (D (axis v) F.m (F.t,p)) 0 := by
  let l := fun r : ℝ => (F.t,p) + r • axis v
  have h0 : l 0 = (F.t,p) := by simp [l]
  have hl : HasDerivAt l (axis v) 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const (axis v)).const_add (F.t,p))
  have hf : DifferentiableAt ℝ F.m (l 0) := h0.symm ▸
    (F.regular hp).differentiableAt (by norm_num)
  have he := hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  rw [h0] at he
  exact he

def projection (B ref : Vec) (p : Space) := ⟪B,F.m (F.t,p) - ref⟫
def work (B : Vec) (v : Event) (p : Space) := ⟪B,D v F.m (F.t,p)⟫

theorem line_projection {z : ℝ} (hz : z ∈ layer F.h)
    (B ref : Vec) (v x : Dynamics.Plane) :
    HasLineDerivAt ℝ (fun y => F.projection B ref (z,y))
      (F.work B (axis v) (z,x)) x v := by
  have he := F.shift_derivative v (p := (z,x)) ⟨hz,mem_univ _⟩
  have hd := (hasDerivAt_const (0:ℝ) B).inner ℝ (he.sub_const ref)
  simpa [HasLineDerivAt, projection, work, shift, axis, Prod.mk_add_mk, Prod.smul_mk] using hd

theorem spatial_slab (B ref : Vec) (v : Dynamics.Plane)
    (hS : F.S = slab F.h)
    (hf : Integrable (F.projection B ref) F.μ)
    (hg : Integrable (F.work B (axis v)) F.μ) :
    (∫ p, F.work B (axis v) p ∂F.μ) = 0 := by
  have he : F.μ = (volume.restrict (layer F.h)).prod (volume : Measure Dynamics.Plane) := by
    rw [μ, hS, slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [he] at hf hg ⊢
  rw [integral_prod _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (layer F.h) from measurableSet_Icc),
    hf.prod_right_ae, hg.prod_right_ae] with z hz h1 h2
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Dynamics.Plane))
    (f := fun _ => (1:ℝ)) (f' := fun _ => 0)
    (g := fun y => F.projection B ref (z,y)) (g' := fun y => F.work B (axis v) (z,y))
    (v := v) (by simp) (by simpa using h2) (by simpa using h1)
    (fun x _ => hasDerivAt_const (0:ℝ) (1:ℝ)) (fun x _ => F.line_projection hz B ref v x)
  simpa using e

theorem spatial_cell (B : Vec) {C : Box}
    (hS : F.S = C.cell F.h) (hp : PeriodicCell F.m C) :
    (∫ p, F.work B X p ∂F.μ) = 0 ∧ (∫ p, F.work B Y p ∂F.μ) = 0 := by
  have H := F.smooth
  obtain ⟨u,he,hu⟩ := H.periodic_extension hp
  let f := fun q : Event => ⟪B,u.m q⟫
  have hf : ContDiff ℝ 1 f := contDiff_const.inner ℝ (u.smooth.of_le (by norm_num))
  have eq (v : Event) : (∫ p, F.work B v p ∂F.μ) =
      ∫ p in C.cell F.h, D v f (F.t,p) := by
    rw [μ,hS]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (C.compact F.h).measurableSet] with p h
    have hpt : (F.t,p) ∈ cylinder F.h 0 F.R := ⟨F.time,C.subset_slab _ h⟩
    rw [work, ← H.agree_D he v hpt]
    unfold D f
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (u.smooth.differentiable (by norm_num) _) v]
    simp
  rw [eq X,eq Y,C.integral_X F.h hf F.t,C.integral_Y F.h hf F.t]
  have hx (z y : ℝ) : u.m (F.t,z,C.b,y) = u.m (F.t,z,C.a,y) := by
    simpa [Prod.mk_add_mk] using hu.x (F.t,z,C.a,y)
  have hy (z x : ℝ) : u.m (F.t,z,x,C.d) = u.m (F.t,z,x,C.c) := by
    simpa [Prod.mk_add_mk] using hu.y (F.t,z,x,C.c)
  simp [Box.jumpX,Box.jumpY,f,hx,hy]


/-- Only spatial integrability at the time of the test is needed for the
uniform-field cancellation. On a periodic cell compactness suffices. -/
structure Control (B ref : Vec) : Prop where
  projection : Integrable (F.projection B ref) F.μ
  dx : Integrable (F.work B X) F.μ
  dy : Integrable (F.work B Y) F.μ

theorem control_of_decay (B ref : Vec)
    (hm : Integrable (fun p => F.m (F.t,p) - ref) F.μ)
    (hx : Integrable (partialField F.m F.t X) F.μ)
    (hy : Integrable (partialField F.m F.t Y) F.μ) : F.Control B ref :=
  ⟨hm.const_inner B, hx.const_inner B, hy.const_inner B⟩

theorem control_cell {C : Box} (hS : F.S = C.cell F.h) (B ref : Vec) : F.Control B ref := by
  have hfin : IsFiniteMeasure F.μ := by
    rw [μ,hS]
    exact ⟨by simpa using (C.compact F.h).measure_lt_top (μ := volume)⟩
  apply F.control_of_decay
  · have hc : ContinuousOn (fun p => F.m (F.t,p) - ref) F.S :=
      fun p hp => (((F.regular (F.sub hp)).continuousAt.comp (f := fun p => (F.t,p))
        (by fun_prop)).sub continuousAt_const).continuousWithinAt
    exact hc.integrableOn_compact (hS ▸ C.compact F.h)
  · exact (F.mem (v := X) (by simp)).integrable (by norm_num)
  · exact (F.mem (v := Y) (by simp)).integrable (by norm_num)

theorem field_cancellation {B ref : Vec} (C : F.Control B ref) :
    (∫ p, F.work B X p ∂F.μ) = 0 ∧ (∫ p, F.work B Y p ∂F.μ) = 0 := by
  rcases F.domain with ⟨e,_⟩|⟨B',e,hp⟩
  · exact ⟨F.spatial_slab B ref ex e C.projection C.dx,
      F.spatial_slab B ref ey e C.projection C.dy⟩
  · exact F.spatial_cell B e hp

end Slice

end MicromagneticDynamicsLaw.RotateHall
