-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsCutoff

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-! ## Absolute continuity and the scalar increment formula -/

section

/-- An integrable velocity and the increment formula on every subinterval. -/
structure Motion (M V : ℝ → ℝ) (a b : ℝ) : Prop where
  order : a ≤ b
  integrable : IntervalIntegrable V volume a b
  increment : ∀ s t, a ≤ s → s ≤ t → t ≤ b → M t - M s = ∫ x in s..t, V x

namespace Motion

variable {M V : ℝ → ℝ} {a b : ℝ}

theorem value (H : Motion M V a b) {t : ℝ} (ht : t ∈ Icc a b) :
    M t = (∫ s in a..t, V s) + M a :=
  sub_eq_iff_eq_add.mp (H.increment a t le_rfl ht.1 ht.2)

theorem ac (H : Motion M V a b) : AbsolutelyContinuousOnInterval M a b := by
  have hc : AbsolutelyContinuousOnInterval (fun _ => M a) a b :=
    (LipschitzWith.const (M a)).lipschitzOnWith.absolutelyContinuousOnInterval
  apply ((H.integrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).add hc).congr
  rw [uIcc_of_le H.order]
  exact fun _ ht => (H.value ht).symm

theorem ae_derivative (H : Motion M V a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt M (V t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hl : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff]
  have hr : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
  filter_upwards [H.integrable.ae_hasDerivAt_integral, hl, hr] with t ht hta htb hmem
  have hu : t ∈ uIcc a b := by rw [uIcc_of_le H.order]; exact hmem
  apply ((ht hu a left_mem_uIcc).add_const (M a)).congr_of_eventuallyEq
  exact eventually_of_mem (Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm hta))
    (lt_of_le_of_ne hmem.2 htb)) fun _ h => H.value h

/-- Flux continuity on the closed window gives the derivative there, one-sided at its endpoints. -/
theorem within_derivative (H : Motion M V a b) (hc : ContinuousOn V (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt M (V t) (Icc a b) t := by
  let g : ℝ → ℝ := fun s => V (projIcc a b H.order s)
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  have he : EqOn g V (Icc a b) := fun s hs => by simp [g, projIcc_of_mem _ hs]
  rw [← he ht]
  apply (((hg.integral_hasStrictDerivAt a t).hasDerivAt.add_const (M a)).hasDerivWithinAt).congr_of_mem
    _ ht
  intro s hs
  rw [H.value hs]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1]
  exact he.symm.mono (Icc_subset_Icc_right hs.2)

theorem derivative (H : Motion M V a b) (hc : ContinuousOn V (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt M (V t) t :=
  (H.within_derivative hc (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Motion

theorem window_mono {h a b s t : ℝ} (ha : a ≤ s) (hb : t ≤ b) :
    window h s t ≤ window h a b :=
  Measure.prod_mono (Measure.restrict_mono_set _ (Icc_subset_Icc ha hb)) le_rfl

theorem Current.slab_motion (J : Current) {h a b : ℝ} (hab : a ≤ b)
    {w : Plane → ℝ} (hw : ContDiff ℝ 1 w) (hg : LinearGrowth w)
    (hq : ∀ t ∈ Icc a b, IntegrableOn (fun p => w p.2 * J.q (t,p)) (slab h))
    (hx : Integrable J.jx (window h a b)) (hy : Integrable J.jy (window h a b))
    (hs : Integrable (J.source w) (window h a b)) :
    Motion (J.moment (volume.restrict (slab h)) w)
      (fun t => ∫ p in slab h, J.source w (t,p)) a b where
  order := hab
  integrable := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hs.integral_prod_left
  increment s t ha hst hb :=
    J.slab_difference hst hw hg (hq s ⟨ha,hst.trans hb⟩) (hq t ⟨ha.trans hst,hb⟩)
      (hx.mono_measure (window_mono ha hb)) (hy.mono_measure (window_mono ha hb))
      (hs.mono_measure (window_mono ha hb))

theorem Current.slab_charge (J : Current) {h a b : ℝ} (hab : a ≤ b)
    (ha : IntegrableOn (fun p => J.q (a,p)) (slab h))
    (hb : IntegrableOn (fun p => J.q (b,p)) (slab h))
    (hx : Integrable J.jx (window h a b)) (hy : Integrable J.jy (window h a b)) :
    J.charge (volume.restrict (slab h)) h b = J.charge (volume.restrict (slab h)) h a := by
  have he := J.slab_difference hab (w := fun _ => 1) contDiff_const
    (fun p => by simp) (by simpa using ha) (by simpa using hb) hx hy
    (by rw [J.source_one]; exact integrable_zero _ _ _)
  simp only [J.source_one, Pi.zero_apply, integral_zero, intervalIntegral.integral_zero,
    sub_eq_zero] at he
  rw [J.charge_moment, J.charge_moment, he]

theorem Current.slab_x (J : Current) {h a b : ℝ} (hab : a ≤ b)
    (hq : ∀ t ∈ Icc a b, IntegrableOn (fun p : Space => p.2.1 * J.q (t,p)) (slab h))
    (hx : Integrable J.jx (window h a b)) (hy : Integrable J.jy (window h a b)) :
    Motion (J.moment (volume.restrict (slab h)) Prod.fst)
      (fun t => (J.flux (volume.restrict (slab h)) t).1) a b := by
  have hg : LinearGrowth Prod.fst := by
    intro p
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le p).trans (le_add_of_nonneg_left zero_le_one)
  simpa only [J.source_x, flux] using J.slab_motion hab contDiff_fst hg hq hx hy
    (by rw [J.source_x]; exact hx)

theorem Current.slab_y (J : Current) {h a b : ℝ} (hab : a ≤ b)
    (hq : ∀ t ∈ Icc a b, IntegrableOn (fun p : Space => p.2.2 * J.q (t,p)) (slab h))
    (hx : Integrable J.jx (window h a b)) (hy : Integrable J.jy (window h a b)) :
    Motion (J.moment (volume.restrict (slab h)) Prod.snd)
      (fun t => (J.flux (volume.restrict (slab h)) t).2) a b := by
  have hg : LinearGrowth Prod.snd := by
    intro p
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le p).trans (le_add_of_nonneg_left zero_le_one)
  simpa only [J.source_y, flux] using J.slab_motion hab contDiff_snd hg hq hx hy
    (by rw [J.source_y]; exact hy)

end

/-! ## Vector transport -/

section

/-- First moment in the plane, also defined for a neutral texture. -/
def Current.dipole (J : Current) (μ : Measure Space) (t : ℝ) : Plane :=
  (J.moment μ Prod.fst t, J.moment μ Prod.snd t)

theorem Current.dipole_integral (J : Current) {μ : Measure Space} {t : ℝ}
    (hx : Integrable (fun p : Space => p.2.1 * J.q (t,p)) μ)
    (hy : Integrable (fun p : Space => p.2.2 * J.q (t,p)) μ) :
    J.dipole μ t = ∫ p, J.q (t,p) • p.2 ∂μ := by
  unfold dipole moment
  rw [← integral_pair hx hy]
  apply integral_congr_ae
  filter_upwards with p
  exact Prod.ext (mul_comm _ _) (mul_comm _ _)

theorem Current.flux_integral (J : Current) {μ : Measure Space} {t : ℝ}
    (hx : Integrable (fun p => J.jx (t,p)) μ)
    (hy : Integrable (fun p => J.jy (t,p)) μ) :
    J.flux μ t = ∫ p, (J.jx (t,p), J.jy (t,p)) ∂μ := (integral_pair hx hy).symm

structure PlaneMotion (M V : ℝ → Plane) (a b : ℝ) : Prop where
  x : Motion (fun t => (M t).1) (fun t => (V t).1) a b
  y : Motion (fun t => (M t).2) (fun t => (V t).2) a b

namespace PlaneMotion
variable {M V : ℝ → Plane} {a b : ℝ}

theorem ac (H : PlaneMotion M V a b) : AbsolutelyContinuousOnInterval M a b := by
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  let R := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hl := L.lipschitzWith.comp_absolutelyContinuousOnInterval H.x.ac
  have hr := R.lipschitzWith.comp_absolutelyContinuousOnInterval H.y.ac
  apply (hl.add hr).congr
  intro t _
  change ((M t).1, (0 : ℝ)) + ((0 : ℝ), (M t).2) = M t
  ext <;> simp

theorem ae_derivative (H : PlaneMotion M V a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt M (V t) t := by
  filter_upwards [H.x.ae_derivative, H.y.ae_derivative] with t ht hu using ht.prodMk hu

theorem within_derivative (H : PlaneMotion M V a b) (hc : ContinuousOn V (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt M (V t) (Icc a b) t :=
  (H.x.within_derivative hc.fst ht).prodMk (H.y.within_derivative hc.snd ht)

theorem derivative (H : PlaneMotion M V a b) (hc : ContinuousOn V (Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt M (V t) t :=
  (H.x.derivative hc.fst ht).prodMk (H.y.derivative hc.snd ht)

theorem increment (H : PlaneMotion M V a b) {s t : ℝ} (ha : a ≤ s) (hst : s ≤ t)
    (hb : t ≤ b) : M t - M s = ∫ r in s..t, V r := by
  have hsub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le H.x.order]
    exact Icc_subset_Icc ha hb
  have hx := (H.x.integrable.mono_set hsub).1
  have hy := (H.y.integrable.mono_set hsub).1
  have h := integral_pair hx hy
  rw [intervalIntegral.integral_of_le hst]
  refine Eq.trans ?_ h.symm
  exact Prod.ext ((H.x.increment s t ha hst hb).trans (intervalIntegral.integral_of_le hst))
    ((H.y.increment s t ha hst hb).trans (intervalIntegral.integral_of_le hst))

end PlaneMotion

/-- Theorem 1.3(a), the unbounded slab transport law for a general classical current. -/
theorem Current.transport (J : Current) {h a b : ℝ} (hab : a ≤ b)
    (hq : ∀ t ∈ Icc a b, IntegrableOn (fun p : Space => ‖p.2‖ * |J.q (t,p)|) (slab h))
    (hx : Integrable J.jx (window h a b)) (hy : Integrable J.jy (window h a b)) :
    PlaneMotion (J.dipole (volume.restrict (slab h))) (J.flux (volume.restrict (slab h))) a b := by
  have hc := J.cq.continuous
  constructor
  · apply J.slab_x hab _ hx hy
    intro t ht
    refine (hq t ht).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [norm_mul, Real.norm_eq_abs (J.q _)]
    exact mul_le_mul_of_nonneg_right (norm_fst_le p.2) (abs_nonneg _)
  · apply J.slab_y hab _ hx hy
    intro t ht
    refine (hq t ht).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with p
    rw [norm_mul, Real.norm_eq_abs (J.q _)]
    exact mul_le_mul_of_nonneg_right (norm_snd_le p.2) (abs_nonneg _)

end

/-! ## Integrability from the derivative energies -/

section

theorem norm_cross_le (v w : Spin) : ‖spinCross v w‖ ≤ ‖v‖ * ‖w‖ := by
  have h : ‖spinCross v w‖ ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v,w⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, spin_dot, spinCross_apply, cross_dot_cross,
      ← spin_dot, ← spin_dot, ← spin_dot, ← spin_dot, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm w v, sq ⟪w,v⟫]
  apply le_of_sq_le_sq _ (by positivity)
  rw [h, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem triple_bound {m : Spin} (hm : ‖m‖ = 1) (v w : Spin) :
    |triple m v w| ≤ ‖v‖ * ‖w‖ := by
  refine (abs_real_inner_le_norm m (spinCross v w)).trans ?_
  rw [hm, one_mul]
  exact norm_cross_le v w

theorem Texture.area_integrable (u : Texture) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ : Ω → Event} (hρ : Measurable ρ) {v w : Event}
    (hv : MemLp (fun p => D v u.m (ρ p)) 2 μ)
    (hw : MemLp (fun p => D w u.m (ρ p)) 2 μ) :
    Integrable (fun p => area u.m v w (ρ p)) μ := by
  have hi := hv.norm.integrable_mul hw.norm
  apply (hi.const_mul ‖(4 * Real.pi)⁻¹‖).mono'
    (((smooth_area u.smooth v w).continuous.measurable.comp hρ).aestronglyMeasurable)
  filter_upwards with p
  simp only [area, Function.comp_apply, Pi.mul_apply]
  rw [norm_mul, Real.norm_eq_abs (triple _ _ _)]
  exact mul_le_mul_of_nonneg_left (triple_bound (u.unit _) _ _) (norm_nonneg _)

/-- Euclidean distance from the thickness axis. -/
def radial (p : Plane) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

theorem max_norm_le_radial (p : Plane) : ‖p‖ ≤ radial p := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · exact (Real.sqrt_sq_eq_abs p.1).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · exact (Real.sqrt_sq_eq_abs p.2).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

/-- The square integrability assumptions used for transport and the radial first moment.
Time-slice bounds are required separately from the space-time integral. -/
structure FiniteEnergy (m : Event → Spin) (h a b : ℝ) : Prop where
  order : a ≤ b
  dx : MemLp (D X m) 2 (window h a b)
  dy : MemLp (D Y m) 2 (window h a b)
  dt : MemLp (D T m) 2 (window h a b)
  sliceX : ∀ t ∈ Icc a b, MemLp (fun p => D X m (t,p)) 2 (volume.restrict (slab h))
  sliceY : ∀ t ∈ Icc a b, MemLp (fun p => D Y m (t,p)) 2 (volume.restrict (slab h))
  first : ∀ t ∈ Icc a b,
    IntegrableOn (fun p : Space => radial p.2 * |area m X Y (t,p)|) (slab h)

abbrev SlabData (u : Texture) := FiniteEnergy u.m

namespace SlabData
variable {u : Texture} {h a b : ℝ}

theorem jx (H : SlabData u h a b) : Integrable u.current.jx (window h a b) :=
  u.area_integrable (ρ := id) measurable_id H.dy H.dt

theorem jy (H : SlabData u h a b) : Integrable u.current.jy (window h a b) :=
  u.area_integrable (ρ := id) measurable_id H.dt H.dx

theorem q (H : SlabData u h a b) {t : ℝ} (ht : t ∈ Icc a b) :
    IntegrableOn (fun p => u.current.q (t,p)) (slab h) :=
  u.area_integrable (ρ := fun p => (t,p)) (by fun_prop) (H.sliceX t ht) (H.sliceY t ht)

/-- Conservation of the thickness-normalized skyrmion number. -/
theorem conserved (H : SlabData u h a b) {t : ℝ} (ht : t ∈ Icc a b) :
    u.current.charge (volume.restrict (slab h)) h t =
      u.current.charge (volume.restrict (slab h)) h a :=
  u.current.slab_charge ht.1 (H.q (left_mem_Icc.mpr H.order)) (H.q ht)
    (H.jx.mono_measure (window_mono le_rfl ht.2)) (H.jy.mono_measure (window_mono le_rfl ht.2))

/-- Theorem 1.3(a) for a smooth texture with finite derivative energies. -/
theorem transport (H : SlabData u h a b) :
    PlaneMotion (u.current.dipole (volume.restrict (slab h)))
      (u.current.flux (volume.restrict (slab h))) a b := by
  apply u.current.transport H.order _ H.jx H.jy
  intro t ht
  have hc := u.current.cq.continuous
  refine (H.first t ht).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
  exact mul_le_mul_of_nonneg_right (max_norm_le_radial _) (abs_nonneg _)

/-- Almost everywhere the velocity of the dipole is the charge times the unfolded velocity
multiplied by the thickness. -/
theorem guiding_derivative (H : SlabData u h a b) (hh : 0 < h) {Q : ℝ} (hQ : Q ≠ 0)
    (hQa : u.current.charge (volume.restrict (slab h)) h a = Q) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      u.current.charge (volume.restrict (slab h)) h t = Q ∧
      HasDerivAt (u.current.dipole (volume.restrict (slab h)))
        ((h * Q) • u.current.guiding (volume.restrict (slab h)) h Q t) t := by
  filter_upwards [H.transport.ae_derivative, ae_restrict_mem measurableSet_Icc] with t hd ht
  rw [← Current.flux_guiding _ _ hh hQ]
  exact ⟨(H.conserved ht).trans hQa, hd⟩

end SlabData

end

end MicromagneticDynamicsLaw.Dynamics
