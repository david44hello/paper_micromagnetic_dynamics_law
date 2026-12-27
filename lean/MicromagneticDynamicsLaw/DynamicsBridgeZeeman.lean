-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Dynamics
public import MicromagneticDynamicsLaw.Planar
public import MicromagneticDynamicsLaw.Skyrmion
public import MicromagneticDynamicsLaw.DynamicsBridgeFields

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

namespace Bridge
open Skyrmion

/-! ## Translation curves and uniform-field cancellation -/

section

def axis (v : Dynamics.Plane) : Event := (0,0,v)

def shift (m : Event → Vec) (t : ℝ) (v : Dynamics.Plane) (r : ℝ) (p : Space) : Vec :=
  m ((t,p) + r • axis v)

namespace Film
variable (F : Film)

theorem shift_derivative {t : ℝ} (ht : 0 ≤ t) (v : Dynamics.Plane) {p : Space}
    (hp : p ∈ slab F.h) :
    HasDerivAt (fun r => shift F.m t v r p) (D (axis v) F.m (t,p)) 0 := by
  let l := fun r : ℝ => (t,p) + r • axis v
  have h0 : l 0 = (t,p) := by simp [l]
  have hl : HasDerivAt l (axis v) 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const (axis v)).const_add (t,p))
  have hf : DifferentiableAt ℝ F.m (l 0) := h0.symm ▸
    (F.regular ht hp).differentiableAt (by norm_num)
  have he := hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  rw [h0] at he
  exact he

def projection (B ref : Vec) (t : ℝ) (p : Space) := ⟪B,F.m (t,p) - ref⟫
def work (B : Vec) (v : Event) (t : ℝ) (p : Space) := ⟪B,D v F.m (t,p)⟫

theorem line_projection {t : ℝ} (ht : 0 ≤ t) {z : ℝ} (hz : z ∈ layer F.h)
    (B ref : Vec) (v x : Dynamics.Plane) :
    HasLineDerivAt ℝ (fun y => F.projection B ref t (z,y))
      (F.work B (axis v) t (z,x)) x v := by
  have he := F.shift_derivative ht v (p := (z,x)) ⟨hz,mem_univ _⟩
  have hd := (hasDerivAt_const (0:ℝ) B).inner ℝ (he.sub_const ref)
  simpa [HasLineDerivAt, projection, work, shift, axis, Prod.mk_add_mk, Prod.smul_mk] using hd

theorem spatial_slab {t : ℝ} (ht : 0 ≤ t) (B ref : Vec) (v : Dynamics.Plane)
    (hS : F.S = slab F.h)
    (hf : Integrable (F.projection B ref t) F.μ)
    (hg : Integrable (F.work B (axis v) t) F.μ) :
    (∫ p, F.work B (axis v) t p ∂F.μ) = 0 := by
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
    (g := fun y => F.projection B ref t (z,y)) (g' := fun y => F.work B (axis v) t (z,y))
    (v := v) (by simp) (by simpa using h2) (by simpa using h1)
    (fun x _ => hasDerivAt_const (0:ℝ) (1:ℝ)) (fun x _ => F.line_projection ht hz B ref v x)
  simpa using e

theorem spatial_cell {t : ℝ} (ht : 0 ≤ t) (B : Vec) {C : Box}
    (hS : F.S = C.cell F.h) (hp : PeriodicCell F.m C) :
    (∫ p, F.work B X t p ∂F.μ) = 0 ∧ (∫ p, F.work B Y t p ∂F.μ) = 0 := by
  have H := F.smooth (t+1) (by linarith)
  obtain ⟨u,he,hu⟩ := H.periodic_extension hp
  let f := fun q : Event => ⟪B,u.m q⟫
  have hf : ContDiff ℝ 1 f := contDiff_const.inner ℝ (u.smooth.of_le (by norm_num))
  have eq (v : Event) : (∫ p, F.work B v t p ∂F.μ) =
      ∫ p in C.cell F.h, D v f (t,p) := by
    rw [μ,hS]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (C.compact F.h).measurableSet] with p h
    have hpt : (t,p) ∈ cylinder F.h 0 (t+1) := ⟨⟨ht,by linarith⟩,C.subset_slab _ h⟩
    rw [work, ← H.agree_D he v hpt]
    unfold D f
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (u.smooth.differentiable (by norm_num) _) v]
    simp
  rw [eq X,eq Y,C.integral_X F.h hf t,C.integral_Y F.h hf t]
  have hx (z y : ℝ) : u.m (t,z,C.b,y) = u.m (t,z,C.a,y) := by
    simpa [Prod.mk_add_mk] using hu.x (t,z,C.a,y)
  have hy (z x : ℝ) : u.m (t,z,x,C.d) = u.m (t,z,x,C.c) := by
    simpa [Prod.mk_add_mk] using hu.y (t,z,x,C.c)
  simp [Box.jumpX,Box.jumpY,f,hx,hy]

end Film

end

/-! ## Static Zeeman power on an infinite or periodic slab -/

section

namespace Film
variable (F : Film)

/-- B includes the constant field prefactor. The reference is fixed in space and time. -/
def zeeman (B ref : Vec) (t : ℝ) := -(∫ p, F.projection B ref t p ∂F.μ)

def power (B : Vec) (t : ℝ) := ∫ p, F.work B T t p ∂F.μ

abbrev spaceTimeMeasure (r : ℝ) := (volume.restrict (Icc 0 r)).prod F.μ

def rate (B : Vec) (p : Event) := ⟪B,D T F.m p⟫

theorem time_derivative {t : ℝ} (ht : 0 ≤ t) {p : Space} (hp : p ∈ F.S) :
    HasDerivAt (fun r => F.m (r,p)) (D T F.m (t,p)) t :=
  ((F.regular ht (F.sub hp)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (l := F.m) (l' := fderiv ℝ F.m (t,p))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))

theorem projection_derivative (B ref : Vec) {t : ℝ} (ht : 0 ≤ t) {p : Space}
    (hp : p ∈ F.S) :
    HasDerivAt (fun s => F.projection B ref s p) (F.rate B (t,p)) t := by
  simpa only [projection,rate,inner_zero_left,add_zero] using
    (hasDerivAt_const t B).inner ℝ ((F.time_derivative ht hp).sub_const ref)

theorem rate_cont (B : Vec) {t : ℝ} (ht : 0 ≤ t) {p : Space} (hp : p ∈ F.S) :
    ContinuousAt (F.rate B) (t,p) :=
  continuousAt_const.inner (continuous_partial (F.regular ht (F.sub hp)) T)

theorem rate_integral (B ref : Vec) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) {p : Space}
    (hp : p ∈ F.S) : (∫ r in Icc s t, F.rate B (r,p)) =
      F.projection B ref t p - F.projection B ref s p := by
  have hc : ContinuousOn (fun r => F.rate B (r,p)) (Icc s t) :=
    fun r hr => ((F.rate_cont B (hs.trans hr.1) hp).comp (f := fun r => (r,p))
      (show ContinuousAt (fun r => (r,p)) r by fun_prop)).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => F.projection B ref r p) (f' := fun r => F.rate B (r,p)) ?_ ?_
  · rw [uIcc_of_le ht]
    exact fun _ hr => F.projection_derivative B ref (hs.trans hr.1) hp
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hc.integrableOn_compact isCompact_Icc)

/-- The static Zeeman term is absolutely continuous and has power -∫ B·∂ₜm.
This proof interchanges the integrals of the derivative using space-time L¹. -/
theorem zeeman_motion (B ref : Vec) {r : ℝ} (hr : 0 < r)
    (hf : ∀ t, 0 ≤ t → Integrable (F.projection B ref t) F.μ)
    (hi : Integrable (F.rate B) (F.spaceTimeMeasure r)) :
    Motion (F.zeeman B ref) (fun t => -F.power B t) 0 r where
  order := hr.le
  integrable := ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr
    hi.integral_prod_left).neg
  increment s t hs hst ht := by
    have h : Integrable (F.rate B) ((volume.restrict (Icc s t)).prod F.μ) :=
      hi.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (Icc_subset_Icc hs ht)) le_rfl)
    have he : (∫ w in s..t, F.power B w) =
        (∫ p, F.projection B ref t p ∂F.μ) - ∫ p, F.projection B ref s p ∂F.μ := by
      rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
      change (∫ w in Icc s t, ∫ p, F.rate B (w,p) ∂F.μ) = _
      rw [← integral_prod _ h, integral_prod_symm _ h, ← integral_sub (hf t (hs.trans hst)) (hf s hs)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem F.measurable] with p hp using F.rate_integral B ref hs hst hp
    rw [intervalIntegral.integral_neg,he,zeeman,zeeman]
    ring

end Film

namespace Film
variable (F : Film)

/-- A pointwise time integration estimate from the initial trace and ∂ₜm. -/
theorem trace_bound {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 r) {p : Space} (hp : p ∈ F.S) :
    ‖F.m (t,p) - F.m (0,p)‖ ^ 2 ≤ r * ∫ s in Icc 0 r, ‖D T F.m (s,p)‖ ^ 2 := by
  let d := F.m (t,p) - F.m (0,p)
  have he : (∫ s in Icc 0 t, F.rate d (s,p)) = ‖d‖ ^ 2 := by
    rw [F.rate_integral d (F.m (0,p)) le_rfl ht.1 hp]
    simp [projection, show F.m (t,p) - F.m (0,p) = d from rfl]
  have hC : ContinuousOn (fun s => D T F.m (s,p)) (Icc 0 r) := fun s hs =>
    ((continuous_partial (F.regular hs.1 (F.sub hp)) T).comp (f := fun s => (s,p))
      (by fun_prop)).continuousWithinAt
  have hi : IntegrableOn (fun s => ‖D T F.m (s,p)‖^2) (Icc 0 r) :=
    (hC.norm.pow 2).integrableOn_compact (μ := volume) isCompact_Icc
  have hj : IntegrableOn (fun s => F.rate d (s,p)) (Icc 0 t) :=
    (continuousOn_const.inner (hC.mono (Icc_subset_Icc_right ht.2))).integrableOn_compact isCompact_Icc
  have ht' := hi.mono_set (Icc_subset_Icc_right ht.2)
  have hle : (∫ s in Icc 0 t, (2*r) * F.rate d (s,p)) ≤
      ∫ s in Icc 0 t, ‖d‖^2 + r^2 * ‖D T F.m (s,p)‖^2 := by
    refine integral_mono (hj.const_mul _)
      ((integrable_const _).add (ht'.const_mul _)) (fun s => ?_)
    change (2*r) * ⟪d,D T F.m (s,p)⟫ ≤ ‖d‖^2 + r^2 * ‖D T F.m (s,p)‖^2
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm d (D T F.m (s,p))) hr.le
    nlinarith [sq_nonneg (‖d‖ - r * ‖D T F.m (s,p)‖)]
  rw [integral_const_mul, he, integral_add (integrable_const _) (ht'.const_mul _),
    setIntegral_const,Real.volume_real_Icc_of_le ht.1,sub_zero,smul_eq_mul,integral_const_mul] at hle
  have hmono : (∫ s in Icc 0 t, ‖D T F.m (s,p)‖^2) ≤ ∫ s in Icc 0 r, ‖D T F.m (s,p)‖^2 :=
    setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_right ht.2))
  apply le_of_mul_le_mul_left _ hr
  change r * ‖d‖^2 ≤ _
  linarith only [hle, mul_le_mul_of_nonneg_left hmono (sq_nonneg r),
    mul_le_mul_of_nonneg_right ht.2 (sq_nonneg ‖d‖)]

theorem difference_square {ref : Vec}
    (h0 : MemLp (fun p => F.m (0,p) - ref) 2 F.μ) {r : ℝ} (hr : 0 < r) :
    MemLp (fun p => F.m p - ref) 2 (F.spaceTimeMeasure r) := by
  have hc : ContinuousOn (fun p => F.m p - ref) (Icc 0 r ×ˢ F.S) :=
    fun p hp => ((F.regular hp.1.1 (F.sub hp.2)).continuousAt.sub continuousAt_const).continuousWithinAt
  have hm : AEStronglyMeasurable (fun p => F.m p - ref) (F.spaceTimeMeasure r) := by
    rw [spaceTimeMeasure,μ,Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Icc.prod F.measurable)
  have hp := F.spaceTime hr (v := T) (by simp)
  have hi := ((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp).integral_prod_right
  have hj := (memLp_two_iff_integrable_sq_norm h0.aestronglyMeasurable).mp h0
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply (((hi.const_mul (2*r)).add (hj.const_mul 2)).comp_snd
    (volume.restrict (Icc 0 r))).mono' (hm.norm.pow 2)
  rw [μ,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod F.measurable)] with q hq
  rcases q with ⟨t,p⟩
  simp only [Pi.pow_apply, Real.norm_eq_abs,abs_pow,abs_norm,Pi.add_apply]
  have he := F.trace_bound hr hq.1 hq.2
  dsimp only at he
  have hd : ‖F.m (t,p) - ref‖ ≤ ‖F.m (t,p) - F.m (0,p)‖ + ‖F.m (0,p) - ref‖ :=
    by simpa only [dist_eq_norm] using dist_triangle (F.m (t,p)) (F.m (0,p)) ref
  nlinarith [sq_nonneg (‖F.m (t,p) - F.m (0,p)‖ - ‖F.m (0,p) - ref‖),
    pow_le_pow_left₀ (norm_nonneg _) hd 2]

theorem aligned_rate {ref : Vec} (c : ℝ)
    (h0 : MemLp (fun p => F.m (0,p) - ref) 2 F.μ) {r : ℝ} (hr : 0 < r) :
    Integrable (F.rate (c • ref)) (F.spaceTimeMeasure r) := by
  have h := (F.difference_square h0 hr).norm.integrable_mul
    (F.spaceTime hr (v := T) (by simp)).norm
  have hc : ContinuousOn (F.rate (c • ref)) (Icc 0 r ×ˢ F.S) :=
    fun p hp => (F.rate_cont _ hp.1.1 hp.2).continuousWithinAt
  have hm : AEStronglyMeasurable (F.rate (c • ref)) (F.spaceTimeMeasure r) := by
    rw [spaceTimeMeasure,μ,Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Icc.prod F.measurable)
  apply (h.const_mul |c|).mono' hm
  rw [spaceTimeMeasure,μ,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod F.measurable)] with q hq
  have he : ⟪F.m q - ref, D T F.m q⟫ = -⟪ref,D T F.m q⟫ := by
    rw [inner_sub_left,F.tangent hq.1.1 (F.sub hq.2) T,zero_sub]
  have hb := abs_real_inner_le_norm (F.m q - ref) (D T F.m q)
  rw [he,abs_neg] at hb
  rw [rate,real_inner_smul_left,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg c)

end Film

namespace Film
variable (F : Film)

/-- The integrability conditions used in the field identities, without any cancellation
or power-law assumptions. -/
structure Control (B ref : Vec) : Prop where
  projection : ∀ t, 0 ≤ t → Integrable (F.projection B ref t) F.μ
  dx : ∀ t, 0 ≤ t → Integrable (F.work B X t) F.μ
  dy : ∀ t, 0 ≤ t → Integrable (F.work B Y t) F.μ
  time : ∀ r, 0 < r → Integrable (F.rate B) (F.spaceTimeMeasure r)

theorem control_of_decay (B ref : Vec)
    (hf : ∀ t, 0 ≤ t → Integrable (fun p => F.m (t,p) - ref) F.μ)
    (hx : ∀ t, 0 ≤ t → Integrable (partialField F.m t X) F.μ)
    (hy : ∀ t, 0 ≤ t → Integrable (partialField F.m t Y) F.μ)
    (ht : ((∃ c : ℝ, B = c • ref) ∧ MemLp (fun p => F.m (0,p) - ref) 2 F.μ) ∨
      ∀ r, 0 < r → Integrable (D T F.m) (F.spaceTimeMeasure r)) : F.Control B ref := by
  refine ⟨fun t h => (hf t h).const_inner B, fun t h => (hx t h).const_inner B,
    fun t h => (hy t h).const_inner B, fun r hr => ?_⟩
  rcases ht with ⟨⟨c,rfl⟩,h0⟩|hl
  · exact F.aligned_rate c h0 hr
  · exact (hl r hr).const_inner B

theorem control_cell {C : Box} (hS : F.S = C.cell F.h) (B ref : Vec) :
    F.Control B ref := by
  have hfin : IsFiniteMeasure F.μ := by
    rw [μ,hS]
    exact ⟨by simpa using (C.compact F.h).measure_lt_top (μ := volume)⟩
  refine F.control_of_decay B ref ?_ ?_ ?_ (.inr ?_)
  · intro t ht
    have hc : ContinuousOn (fun p => F.m (t,p) - ref) F.S :=
      fun p hp => (((F.regular ht (F.sub hp)).continuousAt.comp (f := fun p => (t,p))
        (by fun_prop)).sub continuousAt_const).continuousWithinAt
    exact hc.integrableOn_compact (hS ▸ C.compact F.h)
  · exact fun t ht => (F.mem ht (v := X) (by simp)).integrable (by norm_num)
  · exact fun t ht => (F.mem ht (v := Y) (by simp)).integrable (by norm_num)
  · exact fun r hr => (F.spaceTime hr (v := T) (by simp)).integrable (by norm_num)

/-- Spatial testing is instantaneous and also applies to a time-dependent uniform field. -/
structure AtTime (B ref : Vec) (t : ℝ) : Prop where
  projection : Integrable (F.projection B ref t) F.μ
  dx : Integrable (F.work B X t) F.μ
  dy : Integrable (F.work B Y t) F.μ

theorem Control.atTime {F : Film} {B ref : Vec} (C : F.Control B ref) {t : ℝ} (ht : 0 ≤ t) :
    F.AtTime B ref t := ⟨C.projection t ht,C.dx t ht,C.dy t ht⟩

theorem field_cancellation {B ref : Vec} {t : ℝ} (C : F.AtTime B ref t) (ht : 0 ≤ t) :
    (∫ p, F.work B X t p ∂F.μ) = 0 ∧ (∫ p, F.work B Y t p ∂F.μ) = 0 := by
  rcases F.domain with ⟨e,_⟩|⟨B',e,hp⟩
  · exact ⟨F.spatial_slab ht B ref ex e C.projection C.dx,
      F.spatial_slab ht B ref ey e C.projection C.dy⟩
  · exact F.spatial_cell ht B e hp

end Film

end

end Bridge

end MicromagneticDynamicsLaw.Dynamics
