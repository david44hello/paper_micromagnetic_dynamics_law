-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsShape

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {J : Noether.TestSpace ν}

open Sharp
variable {R : Noether.Reference ν}

/-- First-order kinematics of a weak solution. Time differentiation is
in spatial L² and the spatial gradient is distributional. -/
structure Evolution (m : Path ν T) (R : Noether.Reference ν) (J : Noether.TestSpace ν) : Prop where
  positive : 0 < T
  area : 0 < m.Sarea
  measurable : Measurable m.q.m
  sphere : ∀ t ∈ Icc 0 T, Noether.OnSphere R (m.u t)
  ac : AbsolutelyContinuousOnInterval m.u 0 T
  tails : Nonempty (Noether.Tails R)
  translations : ∀ v : Noether.Field ν, Continuous (fun a => Noether.translate ν a v)
  slices : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    J.WeakGradient (R.wall (m.u t)) (m.G t) ∧ HasDerivAt m.u (m.v t) t ∧
    (∀ᵐ z ∂Noether.cyl ν, m.q.m (t,z) = R.wall (m.u t) z) ∧
    (∀ᵐ z ∂Noether.cyl ν, m.x (t,z) = m.G t 0 z) ∧
    (∀ᵐ z ∂Noether.cyl ν, m.p (t,z) = m.v t z)

theorem evolution_of_regular (hr : m.Regular F J) : Evolution m F.R J := by
  refine ⟨hr.positive,hr.area,hr.measurable,hr.sphere,hr.ac,⟨F.T⟩,hr.translations,?_⟩
  filter_upwards [Path.on_window hr.slices] with t ht
  exact ⟨ht.spatial,ht.temporal.value,ht.spin,ht.dx,ht.dt⟩

omit [CompleteSpace K] in
theorem lines_of_slices (h : Evolution m F.R J) (hl : m.Slices F) : Lines m := by
  filter_upwards [h.slices,hl] with t ht ht'
  filter_upwards [Path.along ht.2.2.1,Path.along ht.2.2.2.1,ht'] with y hu hx hy
  obtain ⟨L⟩ := hy
  refine ⟨⟨L.f,?_,L.unit,L.ac,?_,L.left,L.right⟩⟩
  · filter_upwards [hu,L.agrees] with x hp hq
    exact hp.trans hq
  · filter_upwards [hx,L.derivative] with x hp hq
    rwa [hp]

theorem Lines.ends (hl : Lines m) (hz : m.axis.z = Walker.ez) : m.Ends := by
  unfold Lines at hl
  rw [ae_restrict_iff' measurableSet_Ioc] at hl
  filter_upwards [hl] with t ht
  intro hit
  filter_upwards [ht ⟨hit.1,hit.2.le⟩] with y hy
  obtain ⟨L⟩ := hy
  refine ⟨fun x => L.f x 2, ?_, L.ac 2, ?_, L.left, L.right⟩
  · filter_upwards [L.agrees] with x hx
    rw [hz, real_inner_comm, axial_dot, hx]
  · filter_upwards [L.derivative] with x hx
    rw [hz, real_inner_comm, axial_dot]
    exact hx 2

namespace Evolution
variable (h : Evolution m R J)
include h

/-- No second spatial derivatives are needed for the L² translation
derivative. Test the distributional gradient and use translation continuity. -/
theorem longitudinal :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt (fun a => R.move a (m.u t)) (m.G t 0) 0 := by
  obtain ⟨tails⟩ := h.tails
  filter_upwards [h.slices,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hi
  refine J.strong (h.translations _) ?_
    (J.weak_wall tails (h.sphere t ⟨hi.1.le,hi.2⟩) ht.1)
  intro a b
  rw [← R.move_add, R.move_zero]
  change Noether.translate ν a (R.move b _) + R.step a =
    Noether.translate ν a (R.move b _) +
      (Noether.translate ν a (m.u t) + R.step a - Noether.translate ν a (m.u t))
  abel

theorem geometry (he : m.Ends) : Geometry m := by
  have ht : ∀ᵐ z ∂filmMeasure T ν, ⟪m.q.m z, m.x z⟫ = 0 ∧ ⟪m.q.m z, m.p z⟫ = 0 := by
    rw [film_ae h.positive]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
    · exact (measurableSet_eq_fun (h.measurable.inner (𝕜 := ℝ)
        (Lp.stronglyMeasurable m.x).measurable) measurable_const).inter
        (measurableSet_eq_fun (h.measurable.inner (𝕜 := ℝ)
        (Lp.stronglyMeasurable m.p).measurable) measurable_const)
    filter_upwards [h.slices, h.longitudinal, Path.on_window
      (P := fun t => t ∈ Ioo 0 T) (.of_forall fun _ ht => ht)] with t ht hx hi
    have hs := h.sphere t ⟨hi.1.le, hi.2.le⟩
    have htx : Noether.Tangent R (m.u t) (m.G t 0) := by
      simpa using Noether.tangent_of_deriv hx (.of_forall fun a => hs.move a)
    have htp := Noether.tangent_of_deriv ht.2.1
      (Eventually.mono (Icc_mem_nhds hi.1 hi.2) h.sphere)
    filter_upwards [htx,htp,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2] with z h1 h2 h3 h4 h5
    simp only [h3,h4,h5,h1,h2,and_self]
  exact ⟨h.positive,h.area,ht.mono fun _ hz => hz.1,ht.mono fun _ hz => hz.2,he⟩

/-- The transport equation determines all times, including endpoints,
in the continuous spatial L² representative. -/
theorem rigid {c : ℝ} (hp : m.p = (-c) • m.x)
    {r t : ℝ} (hr : r ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂Noether.cyl ν, R.wall (m.u t) z =
      R.wall (m.u r) (Noether.shift (-c*(t-r)) z) := by
  apply Noether.frozen_ae J R m.u (fun t => m.G t 0) c T h.positive h.ac _ hr ht
  have hv : ∀ᵐ z ∂filmMeasure T ν, m.p z = (-c) • m.x z := by
    rw [hp]
    exact Lp.coeFn_smul _ _
  rw [film_ae h.positive] at hv
  filter_upwards [h.slices,h.longitudinal,Measure.ae_ae_of_ae_prod hv] with t ht' hx hv'
  refine ⟨hx, ht'.2.1.congr_deriv ?_⟩
  apply Lp.ext
  filter_upwards [ht'.2.2.2.1,ht'.2.2.2.2,hv',Lp.coeFn_smul (-c) (m.G t 0)] with z hx' hp' hv'' hs
  rw [← hp',hv'',hx',hs]
  rfl

end Evolution


/-- The same moving profile at every time of the continuous
representative, with no choice of a time-dependent direction. -/
def Presented (m : Path ν T) (R : Noether.Reference ν) (Δ c : ℝ) : Prop :=
  ∃ b : S → ℝ, ∃ e : S → Vec, (∀ᵐ y ∂ν, ‖e y‖ = 1 ∧ e y 2 = 0) ∧
    ∀ t ∈ Icc 0 T, ∀ᵐ y ∂ν, ∀ᵐ x,
      R.wall (m.u t) (x,y) = canonical Δ (b y + c*t) (e y) x

variable {Δ c : ℝ}

theorem Presented.traveling (hp : Presented m R Δ c) (h : Evolution m R J) :
    Traveling m Δ c := by
  obtain ⟨b,e,he,hw⟩ := hp
  refine ⟨b,e,he,?_⟩
  filter_upwards [h.slices,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hi
  filter_upwards [hw t ⟨hi.1.le,hi.2⟩, Path.along ht.2.2.1] with y hy hs
  filter_upwards [hy,hs] with x hx hx'
  exact hx'.trans hx

theorem Evolution.presented (h : Evolution m R J) (hs : Shaped m Δ)
    (hp : m.p = (-c) • m.x) : Presented m R Δ c := by
  classical
  let _ : NeZero ((volume : Measure ℝ).restrict (Ioc 0 T)) :=
    ⟨by simp [Measure.restrict_eq_zero, Real.volume_Ioc, h.positive]⟩
  obtain ⟨r,hr,hsr,hrr⟩ :=
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).and (hs.and h.slices)).exists
  let P (y : S) (b : ℝ) (e : Vec) :=
    ‖e‖ = 1 ∧ e 2 = 0 ∧ ∀ᵐ x, R.wall (m.u r) (x,y) = canonical Δ b e x
  have hy : ∀ᵐ y ∂ν, ∃ b e, P y b e := by
    filter_upwards [hsr,Path.along hrr.2.2.1] with y hy' hq
    obtain ⟨b,e,hu,he,hb⟩ := hy'
    refine ⟨b,e,hu,he,?_⟩
    filter_upwards [hb,hq] with x hx hx'
    exact hx'.symm.trans hx
  have hex (y : S) : ∃ b e, (∃ a d, P y a d) → P y b e := by
    by_cases hh : ∃ a d, P y a d
    · obtain ⟨a,d,had⟩ := hh
      exact ⟨a,d,fun _ => had⟩
    · exact ⟨0,0,fun he => (hh he).elim⟩
  choose b e hb using hex
  have hy' := hy.mono fun y h' => hb y h'
  refine ⟨fun y => b y - c*r, e, hy'.mono fun _ hu => ⟨hu.1,hu.2.1⟩, ?_⟩
  intro t ht
  have hw := h.rigid hp ⟨hr.1.le,hr.2⟩ ht
  filter_upwards [hy', Path.along hw] with y hy0 hy1
  have ha := (measurePreserving_add_right (volume : Measure ℝ) (-c*(t-r))).quasiMeasurePreserving.ae
    hy0.2.2
  filter_upwards [hy1,ha] with x hx hx'
  change R.wall (m.u r) (x + -c*(t-r),y) = canonical Δ (b y) (e y) (x + -c*(t-r)) at hx'
  rw [hx,Noether.shift_apply,hx']
  simp only [canonical,show x + -c*(t-r) - b y = x - (b y - c*r + c*t) by ring]

variable [IsFiniteMeasure ν]

/-- Finite Theorem 1.2(e) for weak solutions with the stated balances.
The equality conclusions force zero defect and the exact width, speed,
and traveling form at every time. -/
theorem Weak.presented_iff (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hp : m.phase = 0) (hz : m.axis.z = Walker.ez) (hl : Lines m)
    (he : Evolution m R J) :
    Joint α s H m.Sarea m.stiffness m.width m.speed ↔
    loss m α s H 0 = 0 ∧ m.p = (-m.speed) • m.x ∧ Presented m R (m.width / 2) m.speed := by
  constructor
  · intro hj
    obtain ⟨hd,ht,hx⟩ := (h.finite_iff ha hs hH hp).mp hj
    rw [← hj.1] at ht
    have hw := hl.shaped h.positive hz (half_pos h.positive_pair.2)
      (by rw [show 1/(m.width/2) = 2/m.width by ring]; exact hx)
    exact ⟨hd,ht,he.presented hw ht⟩
  · rintro ⟨_,_,hw⟩
    exact (h.of_shape ha hs hH hp hz hl.derivatives (hw.traveling he).shaped).2.1

theorem Weak.traveling_iff (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hp : m.phase = 0) (hz : m.axis.z = Walker.ez) (hl : Lines m)
    (he : Evolution m R J) :
    Joint α s H m.Sarea m.stiffness m.width m.speed ↔
      ∃ Δ c : ℝ, 0 < Δ ∧ Traveling m Δ c := by
  constructor
  · intro hj
    exact ⟨m.width/2,m.speed,half_pos h.positive_pair.2,
      ((h.presented_iff ha hs hH hp hz hl he).mp hj).2.2.traveling he⟩
  · rintro ⟨d,v,hd,hw⟩
    exact (h.shape_iff ha hs hH hp hz hl).mpr ⟨d,hd,hw.shaped⟩

end MicromagneticDynamicsLaw.Limits
