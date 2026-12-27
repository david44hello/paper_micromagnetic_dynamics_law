-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsEvolution

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}

open Sharp
open scoped Filter

/-- The derivative at an interior time is determined by the a.e.
values on the interval, provided the representatives agree there. -/
lemma time_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : E} {r : ℝ} (hr : r ∈ Ioo 0 T)
    (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), f t = g t) (h0 : f r = g r)
    (hf : HasDerivAt f a r) (hg : HasDerivAt g b r) : a = b := by
  rw [ae_restrict_iff' measurableSet_Ioc] at he
  let D := {t | t ∈ Ioc 0 T → f t = g t}
  have hh : Dense D := Measure.dense_of_ae he
  have hacc : AccPt r (𝓟 D) := by
    rw [accPt_principal_iff_nhdsWithin, ← mem_closure_iff_nhdsWithin_neBot]
    exact hh.sdiff_singleton r r
  have he' : f =ᶠ[𝓝[D] r] g := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)] with t ht hi
    exact ht ⟨hi.1,hi.2.le⟩
  exact hacc.uniqueDiffWithinAt.eq_deriv _ hf.hasDerivWithinAt
    (hg.hasDerivWithinAt.congr_of_eventuallyEq he' h0)

variable {Δ c : ℝ} {R : Noether.Reference ν} {J : Noether.TestSpace ν}

lemma wall_ext {u v : Noether.Field ν}
    (h : ∀ᵐ y ∂ν, ∀ᵐ x, R.wall u (x,y) = R.wall v (x,y)) : u = v := by
  apply Lp.ext
  have hm : MeasurableSet {z | u z = v z} := measurableSet_eq_fun
    (Lp.stronglyMeasurable u).measurable (Lp.stronglyMeasurable v).measurable
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm hm).mpr
  filter_upwards [h] with y hy
  filter_upwards [hy] with x hx
  exact add_left_cancel hx

/-- An a.e. traveling formula implies the transport equation. Differentiate
the affine translation orbit in L² at good times. No time differentiability
of the representative evaluated at a spatial point is used. -/
theorem Traveling.motion (hw : Traveling m Δ c) (h : Evolution m R J) :
    m.p = (-c) • m.x := by
  obtain ⟨b,e,_,hw⟩ := hw
  have hf : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, ∀ᵐ x,
      R.wall (m.u t) (x,y) = canonical Δ (b y + c*t) (e y) x := by
    filter_upwards [hw,h.slices] with t ht hs
    filter_upwards [ht,Path.along hs.2.2.1] with y hy hs'
    filter_upwards [hy,hs'] with x hx hx'
    exact hx'.symm.trans hx
  rw [field_along h.positive]
  filter_upwards [hf,h.longitudinal,h.slices, Path.on_window
    (P := fun t => t ∈ Ioo 0 T) (.of_forall fun _ hi => hi)] with r hr hx hs hi
  let g (t : ℝ) := R.move (-c*(t-r)) (m.u r)
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), m.u t = g t := by
    filter_upwards [hf] with t ht
    apply wall_ext (R := R)
    filter_upwards [hr,ht,Path.along (R.move_ae (-c*(t-r)) (m.u r))] with y hyr hyt hu
    have ha := (measurePreserving_add_right (volume : Measure ℝ) (-c*(t-r))).quasiMeasurePreserving.ae hyr
    filter_upwards [ha,hyt,hu] with x hxr hxt hx'
    change R.wall (m.u r) (x + -c*(t-r),y) = canonical Δ (b y + c*r) (e y) (x + -c*(t-r)) at hxr
    dsimp only [g]
    rw [hx',Noether.shift_apply,hxr,hxt]
    simp only [canonical, show x + -c*(t-r) - (b y + c*r) = x - (b y + c*t) by ring]
  have hg : HasDerivAt g ((-c) • m.G r 0) r := by
    have hd := ((hasDerivAt_id' r).sub_const r).const_mul (-c)
    have hx' : HasDerivAt (fun a => R.move a (m.u r)) (m.G r 0) (-c*(r-r)) := by simpa
    simpa only [Function.comp_def, mul_one, g] using hx'.scomp r hd
  have hv := time_unique hi he (by simp [g]) hs.2.1 hg
  have hv' : ∀ᵐ z ∂Noether.cyl ν, m.v r z = (-c) • m.G r 0 z := by
    rw [hv]
    exact Lp.coeFn_smul _ _
  filter_upwards [Path.along hv',Path.along hs.2.2.2.1,Path.along hs.2.2.2.2] with y hy hd hp
  filter_upwards [hy,hd,hp] with x hu hd' hp'
  rw [hd',hp',hu]

variable [IsFiniteMeasure ν]

/-- A prescribed moving profile determines the actual speed and scale.
Zero phase, zero loss and joint saturation are consequences. -/
theorem Traveling.saturates (hw : Traveling m Δ c) (h : Weak m α s H 0)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) (he : Evolution m R J)
    (hz : m.axis.z = Walker.ez) (hd : LineDerivatives m) :
    m.speed = c ∧ m.width = 2*Δ ∧ m.phase = 0 ∧ loss m α s H 0 = 0 ∧
    Joint α s H m.Sarea m.stiffness m.width m.speed := by
  obtain ⟨hv,hk,hp,hl,hj⟩ := h.of_residuals ha hs hH (hw.motion he)
    (hw.shaped.residual h.positive hz hd)
  rw [one_div, ← inv_div, inv_inj] at hk
  exact ⟨hv,by linarith only [hk],hp,hl,hj⟩

/-- The finite characterization also holds without pre-assuming phase
alignment if alignment is included on the equality side. -/
theorem Weak.exact_iff (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hz : m.axis.z = Walker.ez) (hl : Lines m) (he : Evolution m R J) :
    (m.phase = 0 ∧ Joint α s H m.Sarea m.stiffness m.width m.speed) ↔
      ∃ Δ c : ℝ, 0 < Δ ∧ Traveling m Δ c := by
  constructor
  · rintro ⟨hp,hj⟩
    exact (h.traveling_iff ha hs hH hp hz hl he).mp hj
  · rintro ⟨_,_,_,hw⟩
    obtain ⟨_,_,hp,_,hj⟩ := hw.saturates h ha hs hH he hz hl.derivatives
    exact ⟨hp,hj⟩

end MicromagneticDynamicsLaw.Limits
