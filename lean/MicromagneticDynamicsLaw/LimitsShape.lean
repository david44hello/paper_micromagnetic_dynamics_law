-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsLine
public import MicromagneticDynamicsLaw.LimitsJoint

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}

open Sharp

/-- Longitudinal representatives of the space-time data. -/
def Lines (m : Path ν T) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν,
    Nonempty (Line (fun x => m.q.m (t,x,y)) (fun x => m.x (t,x,y)))

/-- Only a.e. derivative information, without continuity, is needed
in the implication from the explicit profile to the spatial residual. -/
def LineDerivatives (m : Path ν T) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, ∃ u : ℝ → Vec,
    (∀ᵐ x, m.q.m (t,x,y) = u x) ∧
    (∀ᵐ x, ∀ j, HasDerivAt (fun z => u z j) (m.x (t,x,y) j) x)

lemma Lines.derivatives (h : Lines m) : LineDerivatives m := by
  filter_upwards [h] with t ht
  filter_upwards [ht] with y hy
  obtain ⟨u⟩ := hy
  exact ⟨u.f,u.agrees,u.derivative⟩

/-- Centers and directions here may depend on time and transverse
position. Only the scale is common. -/
def Shaped (m : Path ν T) (Δ : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, ∃ b : ℝ, ∃ e : Vec,
    ‖e‖ = 1 ∧ e 2 = 0 ∧ ∀ᵐ x, m.q.m (t,x,y) = canonical Δ b e x

/-- Azimuth and initial center are independent of both x and time. -/
def Traveling (m : Path ν T) (Δ c : ℝ) : Prop :=
  ∃ b : S → ℝ, ∃ e : S → Vec, (∀ᵐ y ∂ν, ‖e y‖ = 1 ∧ e y 2 = 0) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, ∀ᵐ x,
      m.q.m (t,x,y) = canonical Δ (b y + c*t) (e y) x

variable {Δ c k : ℝ}

theorem Traveling.shaped (h : Traveling m Δ c) : Shaped m Δ := by
  obtain ⟨b,e,he,ht⟩ := h
  filter_upwards [ht] with t ht'
  filter_upwards [he,ht'] with y hy hy'
  exact ⟨_,_,hy.1,hy.2,hy'⟩

omit [SigmaFinite ν] in
lemma film_ae (hT : 0 < T) {p : ℝ × ℝ × S → Prop} :
    (∀ᵐ z ∂filmMeasure T ν, p z) ↔
      ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (Noether.cyl ν), p z := by
  unfold filmMeasure window
  rw [Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hT))]

lemma field_along {u v : Field (filmMeasure T ν)} (hT : 0 < T) :
    u = k • v ↔ ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, ∀ᵐ x, u (t,x,y) = k • v (t,x,y) := by
  have he : u = k • v ↔ ∀ᵐ z ∂filmMeasure T ν, u z = k • v z := by
    constructor
    · rintro rfl
      exact Lp.coeFn_smul _ _
    · intro h
      apply Lp.ext
      filter_upwards [h, Lp.coeFn_smul k v] with z hz hz'
      exact hz.trans hz'.symm
  rw [he, film_ae hT]
  have hm : MeasurableSet {z | u z = k • v z} := measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable
    ((Lp.stronglyMeasurable v).measurable.const_smul k)
  rw [Measure.ae_prod_iff_ae_ae hm]
  refine eventually_congr (Eventually.of_forall fun t => ?_)
  have hmt : MeasurableSet {z : ℝ × S | u (t,z) = k • v (t,z)} := measurableSet_eq_fun
    ((Lp.stronglyMeasurable u).measurable.comp
      (measurable_const (a := t) |>.prodMk measurable_id))
    (((Lp.stronglyMeasurable v).measurable.const_smul k).comp
      (measurable_const (a := t) |>.prodMk measurable_id))
  rw [Measure.ae_prod_iff_ae_ae hmt]
  exact Measure.ae_ae_comm hmt

theorem spatial_iff (hT : 0 < T) (hz : m.axis.z = Walker.ez) :
    m.x = (-k) • m.axis.axial ↔
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y ∂ν, ∀ᵐ x,
      m.x (t,x,y) = (-k) • tangent (m.q.m (t,x,y)) Walker.ez := by
  have he := m.axis.axial_ae
  rw [film_ae hT] at he
  rw [field_along hT]
  apply eventually_congr
  filter_upwards [Measure.ae_ae_of_ae_prod he] with t ht
  apply eventually_congr
  filter_upwards [Path.along ht] with y hy
  apply eventually_congr
  filter_upwards [hy] with x hx
  rw [hx,hz]

theorem Shaped.residual (h : Shaped m Δ) (hT : 0 < T) (hz : m.axis.z = Walker.ez)
    (hd : LineDerivatives m) : m.x = (-(1/Δ)) • m.axis.axial := by
  rw [spatial_iff hT hz]
  filter_upwards [h,hd] with t ht ht'
  filter_upwards [ht,ht'] with y hy hy'
  obtain ⟨b,e,_,he,hp⟩ := hy
  obtain ⟨u,hu,hd'⟩ := hy'
  have hf : ∀ᵐ x, u x = canonical Δ b e x := by
    filter_upwards [hu,hp] with x h1 h2
    exact h1.symm.trans h2
  filter_upwards [canonical_converse he hf hd',hu] with x hx hx'
  rwa [hx']

theorem Lines.shaped (hl : Lines m) (hT : 0 < T) (hz : m.axis.z = Walker.ez)
    (hΔ : 0 < Δ) (hx : m.x = (-(1/Δ)) • m.axis.axial) : Shaped m Δ := by
  rw [spatial_iff hT hz] at hx
  filter_upwards [hl,hx] with t ht ht'
  filter_upwards [ht,ht'] with y hy hy'
  obtain ⟨L⟩ := hy
  exact L.shape hΔ hy'

variable [IsFiniteMeasure ν]

/-- A common width on a.e. line already collapses the bracket.
Translation, phase alignment being given, is a conclusion. -/
theorem Weak.of_shape (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hp : m.phase = 0) (hz : m.axis.z = Walker.ez) (hd : LineDerivatives m)
    (hw : Shaped m Δ) :
    Δ = m.width/2 ∧ Joint α s H m.Sarea m.stiffness m.width m.speed ∧
    m.p = (-m.speed) • m.x ∧ loss m α s H 0 = 0 := by
  have hx := hw.residual h.positive hz hd
  have hk := h.scale hx
  have hΔ : Δ = m.width / 2 := by
    rw [one_div, ← inv_div, inv_inj] at hk
    exact hk
  rw [hk] at hx
  have hq := h.profile_min
  rw [profile_eq h.positive, hx, neg_smul, neg_add_cancel, norm_zero, zero_pow (by decide)] at hq
  have he := (speeds_eq_iff ha hs hH h.positive_pair.1 h.positive_pair.2).mpr hq.symm
  obtain ⟨hl,hu⟩ := h.bracket ha hs hH hp
  have hv := le_antisymm (hu.trans_eq he.symm) hl
  have hj : Joint α s H m.Sarea m.stiffness m.width m.speed := ⟨hv,hv.trans he⟩
  obtain ⟨hd',ht,_⟩ := (h.finite_iff ha hs hH hp).mp hj
  exact ⟨hΔ,hj,by rw [hv]; exact ht,hd'⟩

theorem Weak.shape_iff (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hp : m.phase = 0) (hz : m.axis.z = Walker.ez) (hl : Lines m) :
    Joint α s H m.Sarea m.stiffness m.width m.speed ↔ ∃ Δ, 0 < Δ ∧ Shaped m Δ := by
  constructor
  · intro hj
    have hx := ((h.finite_iff ha hs hH hp).mp hj).2.2
    exact ⟨m.width/2, half_pos h.positive_pair.2, hl.shaped h.positive hz
      (half_pos h.positive_pair.2) (by rw [show 1/(m.width/2) = 2/m.width by ring]; exact hx)⟩
  · rintro ⟨_,_,hw⟩
    exact (h.of_shape ha hs hH hp hz hl.derivatives hw).2.1

end MicromagneticDynamicsLaw.Limits
