-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.ZeemanLocalSpatial
public import MicromagneticDynamicsLaw.ZeemanLocalWork

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ZeemanLocal
open MeasureTheory Filter Topology Set MicromagneticDynamicsLaw.Dynamics
open scoped RealInnerProductSpace

variable {m : Event → Spin} {h R : ℝ} {B ref : Spin}

variable {S : Set Space} {A : ℝ → Spin}

/-! ## Theorem 1.3(c), uniform-field terms on [0,R]

The spatial tests use one slice at a time. In the time-dependent case the work
test holds almost everywhere. Only the static statement differentiates the
energy without a derivative of the applied field.
-/

/-- Spatial L¹ data and finite action on a single planar window. -/
structure Decay (m : Event → Spin) (h R : ℝ) (ref : Spin) : Prop where
  excess : ∀ t ∈ Icc 0 R, IntegrableOn (fun p => m (t,p) - ref) (slab h)
  dx : ∀ t ∈ Icc 0 R, IntegrableOn (fun p => D X m (t,p)) (slab h)
  dy : ∀ t ∈ Icc 0 R, IntegrableOn (fun p => D Y m (t,p)) (slab h)
  action : MemLp (D T m) 2 (window h 0 R)

/-- The slab with its two time alternatives, or a cell with matching faces
on [0,R]. The periodic energy in the paper uses `ref = 0`. -/
def Localized (m : Event → Spin) (S : Set Space) (h R : ℝ) (A : ℝ → Spin) (ref : Spin) : Prop :=
  (S = slab h ∧ Decay m h R ref ∧ Alternative m h R A ref) ∨
    ∃ C : Box, S = C.cell h ∧ ∀ t ∈ Icc 0 R, Faces m C h t

/-- Finiteness of the energy integrand and the two force pairings, and
cancellation of both components of the field force. -/
structure Spatial (m : Event → Spin) (S : Set Space) (B ref : Spin) (t : ℝ) : Prop where
  projection : IntegrableOn (ZeemanLocal.projection m B ref t) S
  dx : IntegrableOn (work m B X t) S
  dy : IntegrableOn (work m B Y t) S
  x : (∫ p in S, work m B X t p) = 0
  y : (∫ p in S, work m B Y t p) = 0

/-- Spatial uniformity allows any instantaneous field value. -/
theorem spatial (H : SmoothSlab m h 0 R) (L : Localized m S h R A ref)
    {t : ℝ} (ht : t ∈ Icc 0 R) (B : Spin) : Spatial m S B ref t := by
  rcases L with ⟨rfl,F,_⟩ | ⟨C,rfl,P⟩
  · have hf : IntegrableOn (projection m B ref t) (slab h) := (F.excess t ht).const_inner B
    have hx : IntegrableOn (work m B X t) (slab h) := (F.dx t ht).const_inner B
    have hy : IntegrableOn (work m B Y t) (slab h) := (F.dy t ht).const_inner B
    exact ⟨hf,hx,hy,spatial_slab H ht B ref ex hf hx,spatial_slab H ht B ref ey hf hy⟩
  · obtain ⟨hx,hy⟩ := spatial_cell H ht B (P t ht)
    exact ⟨projection_cell H ht C B ref,work_cell H ht C B X,work_cell H ht C B Y,hx,hy⟩

/-- The work premise in the power test is automatic for almost every time,
even for a nonautonomous field. No work integrability is assumed. -/
theorem applied_work (H : SmoothSlab m h 0 R) (L : Localized m S h R A ref) :
    ∀ᵐ t ∂volume.restrict (Icc 0 R), Integrable (work m (A t) T t) (volume.restrict S) := by
  rcases L with ⟨rfl,F,alt⟩ | ⟨C,rfl,_⟩
  · exact work_ae H (F.excess 0 (left_mem_Icc.mpr H.times.le)) F.action alt
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact work_cell H ht C (A t) T

/-- The spatial projection at every time follows from its value at zero
and the product-integrability of the rate alone. -/
theorem projection_of_rate (H : SmoothSlab m h 0 R)
    (h0 : IntegrableOn (projection m B ref 0) (slab h))
    (hi : Integrable (rate m B) (window h 0 R)) {t : ℝ} (ht : t ∈ Icc 0 R) :
    IntegrableOn (projection m B ref t) (slab h) := by
  have hi' : Integrable (rate m B) (window h 0 t) :=
    hi.mono_measure (window_mono le_rfl ht.2)
  apply (hi'.integral_prod_right.add h0).congr
  filter_upwards [ae_restrict_mem (slab_measurable h)] with p hp
  exact sub_eq_iff_eq_add.mp (rate_integral H B ref le_rfl ht.1 ht.2 hp).symm |>.symm

/-- The static slab energy law itself needs only the initial L¹ excess,
the time action and the stated time alternative. No moment or spatial
derivative estimates are required. -/
theorem static_slab (H : SmoothSlab m h 0 R)
    (h0 : IntegrableOn (fun p => m (0,p) - ref) (slab h))
    (hv : MemLp (D T m) 2 (window h 0 R))
    (ha : (∃ c : ℝ, B = c • ref) ∨ Integrable (D T m) (window h 0 R)) :
    Integrable (rate m B) (window h 0 R) ∧
    (∀ t ∈ Icc 0 R, IntegrableOn (projection m B ref t) (slab h)) ∧
    Motion (energy m (slab h) B ref) (fun t => -power m (slab h) B t) 0 R := by
  have hi := static_rate H h0 hv ha
  have hf : ∀ t ∈ Icc 0 R, IntegrableOn (projection m B ref t) (slab h) :=
    fun _ ht => projection_of_rate H (h0.const_inner B) hi ht
  exact ⟨hi,hf,motion_of_integrable H (slab_measurable h) Subset.rfl hf hi⟩

/-- Static energy and power on a compact cell, including the derivative at each
time. Period matching is only needed for the spatial force cancellation. -/
theorem static_cell (H : SmoothSlab m h 0 R) (C : Box) (B ref : Spin) :
    Integrable (rate m B) (measure (C.cell h) R) ∧
    Motion (energy m (C.cell h) B ref) (fun t => -power m (C.cell h) B t) 0 R ∧
    ∀ t ∈ Icc 0 R, HasDerivAt (energy m (C.cell h) B ref) (-power m (C.cell h) B t) t := by
  have hi : Integrable (rate m B) (measure (C.cell h) R) := (velocity_cell H C).const_inner B
  exact ⟨hi,motion_of_integrable H (C.compact h).measurableSet (C.subset_slab h)
    (fun _ ht => projection_cell H ht C B ref) hi,fun _ ht => derivative_cell H ht C B ref⟩

/-- Uniform static field on one time slab. The increment is the difference of
the actual spatial energy integrals on each subinterval of [0,R]. -/
theorem static_field (H : SmoothSlab m h 0 R) (L : Localized m S h R (fun _ => B) ref) :
    (∀ t ∈ Icc 0 R, Spatial m S B ref t) ∧
    Integrable (rate m B) (measure S R) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 R), Integrable (work m B T t) (volume.restrict S)) ∧
    IntervalIntegrable (fun t => -power m S B t) volume 0 R ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ R →
      energy m S B ref t - energy m S B ref s = ∫ w in s..t, -power m S B w) ∧
    AbsolutelyContinuousOnInterval (energy m S B ref) 0 R ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 R), HasDerivAt (energy m S B ref) (-power m S B t) t) := by
  have ht : Integrable (rate m B) (measure S R) ∧
      Motion (energy m S B ref) (fun t => -power m S B t) 0 R := by
    rcases L with ⟨rfl,F,alt⟩ | ⟨C,rfl,_⟩
    · have hzero : (0:ℝ) ∈ Icc 0 R := left_mem_Icc.mpr H.times.le
      obtain ⟨hi,_,hm⟩ := static_slab (B := B) H (F.excess 0 hzero) F.action
        (Or.imp_left (fun ha => ha 0 hzero) alt)
      exact ⟨hi,hm⟩
    · obtain ⟨hi,hm,_⟩ := static_cell H C B ref
      exact ⟨hi,hm⟩
  exact ⟨fun _ hs => spatial H L hs B,ht.1,ht.1.prod_right_ae,ht.2.integrable,
    ht.2.increment,ht.2.ac,ht.2.ae_derivative⟩

/-- For a bounded measurable time-dependent field the power is integrable
in time as well. The work density is integrable on the entire product. -/
theorem applied_integrable (H : SmoothSlab m h 0 R) (L : Localized m S h R A ref)
    (hm : AEStronglyMeasurable A (volume.restrict (Icc 0 R)))
    {C : ℝ} (hb : ∀ t ∈ Icc 0 R, ‖A t‖ ≤ C) :
    Integrable (applied m A) (measure S R) ∧
    IntegrableOn (fun t => power m S (A t) t) (Icc 0 R) := by
  suffices hi : Integrable (applied m A) (measure S R) from ⟨hi,hi.integral_prod_left⟩
  rcases L with ⟨rfl,F,hal | hv⟩ | ⟨K,rfl,_⟩
  · exact bounded_aligned H (F.excess 0 (left_mem_Icc.mpr H.times.le)) F.action hal hm hb
  · exact bounded_integrable hv hm hb
  · exact bounded_integrable (velocity_cell H K) hm hb

theorem continuous_applied (H : SmoothSlab m h 0 R) (L : Localized m S h R A ref)
    (hc : ContinuousOn A (Icc 0 R)) :
    Integrable (applied m A) (measure S R) ∧
    IntegrableOn (fun t => power m S (A t) t) (Icc 0 R) := by
  obtain ⟨C,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact applied_integrable H L (hc.aestronglyMeasurable measurableSet_Icc) hb

end MicromagneticDynamicsLaw.ZeemanLocal
