-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsExtension

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ZeemanLocal
open MeasureTheory Filter Topology Set MicromagneticDynamicsLaw.Dynamics
open scoped RealInnerProductSpace

/-! ## Uniform fields on one closed time interval

The field includes the physical prefactor. The fixed reference is zero for the
literal cell energy. Only values and derivatives on the indicated cylinder enter.
-/

def projection (m : Event → Spin) (B ref : Spin) (t : ℝ) (p : Space) : ℝ :=
  ⟪B, m (t,p) - ref⟫

def work (m : Event → Spin) (B : Spin) (v : Event) (t : ℝ) (p : Space) : ℝ :=
  ⟪B, D v m (t,p)⟫

def energy (m : Event → Spin) (S : Set Space) (B ref : Spin) (t : ℝ) : ℝ :=
  -(∫ p in S, projection m B ref t p)

def power (m : Event → Spin) (S : Set Space) (B : Spin) (t : ℝ) : ℝ :=
  ∫ p in S, work m B T t p

abbrev measure (S : Set Space) (R : ℝ) :=
  (volume.restrict (Icc 0 R)).prod (volume.restrict S)

variable {m : Event → Spin} {h R : ℝ} {B ref : Spin} {S : Set Space}

theorem partial_cont {q : Event} (hm : ContDiffAt ℝ 2 m q) (v : Event) :
    ContinuousAt (D v m) q :=
  ((hm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt

theorem tangent (H : SmoothSlab m h 0 R) {q : Event} (hq : q ∈ cylinder h 0 R)
    (v : Event) : ⟪m q, D v m q⟫ = 0 := by
  obtain ⟨u,he⟩ := H.extension
  rw [← H.agree_D he v hq, ← he hq]
  exact tangent_D (u.smooth.differentiable (by norm_num)) u.unit _ _

def rate (m : Event → Spin) (B : Spin) (q : Event) : ℝ := ⟪B, D T m q⟫

theorem time_derivative (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    {p : Space} (hp : p ∈ slab h) :
    HasDerivAt (fun s => m (s,p)) (D T m (t,p)) t :=
  ((H.smooth (t,p) ⟨ht,hp⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (l := m) (l' := fderiv ℝ m (t,p))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))

theorem rate_integral (H : SmoothSlab m h 0 R) (B ref : Spin) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ R) {p : Space} (hp : p ∈ slab h) :
    (∫ r in Icc s t, rate m B (r,p)) = projection m B ref t p - projection m B ref s p := by
  have sub := Icc_subset_Icc hs ht
  have hc : ContinuousOn (fun r => rate m B (r,p)) (Icc s t) := by
    apply continuousOn_const.inner
    exact fun r hr => ((partial_cont (H.smooth (r,p) ⟨sub hr,hp⟩) T).comp
      (f := fun r => (r,p)) (by fun_prop)).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => projection m B ref r p) (f' := fun r => rate m B (r,p)) ?_ ?_
  · rw [uIcc_of_le hst]
    intro r hr
    simpa only [projection,rate,inner_zero_left,add_zero] using
      (hasDerivAt_const r B).inner ℝ ((time_derivative H (sub hr) hp).sub_const ref)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      (hc.integrableOn_compact isCompact_Icc)

/-- Integrating the pointwise derivative on any subinterval gives the actual
energy increment. Both endpoint projections are integrable on the given window. -/
theorem motion_of_integrable (H : SmoothSlab m h 0 R) (hs : MeasurableSet S)
    (sub : S ⊆ slab h) (hf : ∀ t ∈ Icc 0 R, IntegrableOn (projection m B ref t) S)
    (hi : Integrable (rate m B) (measure S R)) :
    Motion (energy m S B ref) (fun t => -power m S B t) 0 R where
  order := H.times.le
  integrable := ((intervalIntegrable_iff_integrableOn_Icc_of_le H.times.le).mpr
    hi.integral_prod_left).neg
  increment s t ha hst hb := by
    have hi' : Integrable (rate m B) ((volume.restrict (Icc s t)).prod (volume.restrict S)) :=
      hi.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ (Icc_subset_Icc ha hb)) le_rfl)
    have he : (∫ w in s..t, power m S B w) =
        (∫ p in S, projection m B ref t p) - ∫ p in S, projection m B ref s p := by
      rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
      change (∫ w in Icc s t, ∫ p in S, rate m B (w,p)) = _
      rw [← integral_prod _ hi', integral_prod_symm _ hi',
        ← integral_sub (hf t ⟨ha.trans hst,hb⟩) (hf s ⟨ha,hst.trans hb⟩)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hs] with p hp using rate_integral H B ref ha hst hb (sub hp)
    rw [intervalIntegral.integral_neg,he,energy,energy]
    ring

/-- The square displacement at every time is controlled by the action along that
spatial point over the same interval. -/
theorem trace_bound (H : SmoothSlab m h 0 R) {t : ℝ} (ht : t ∈ Icc 0 R)
    {p : Space} (hp : p ∈ slab h) :
    ‖m (t,p) - m (0,p)‖ ^ 2 ≤ R * ∫ s in Icc 0 R, ‖D T m (s,p)‖ ^ 2 := by
  have hr := H.times
  let d := m (t,p) - m (0,p)
  have he : (∫ s in Icc 0 t, rate m d (s,p)) = ‖d‖ ^ 2 := by
    rw [rate_integral H d (m (0,p)) le_rfl ht.1 ht.2 hp]
    simp [projection, show m (t,p) - m (0,p) = d from rfl]
  have hC : ContinuousOn (fun s => D T m (s,p)) (Icc 0 R) := fun s hs =>
    ((partial_cont (H.smooth _ ⟨hs,hp⟩) T).comp (f := fun s => (s,p))
      (by fun_prop)).continuousWithinAt
  have hi : IntegrableOn (fun s => ‖D T m (s,p)‖^2) (Icc 0 R) :=
    (hC.norm.pow 2).integrableOn_compact (μ := volume) isCompact_Icc
  have hj : IntegrableOn (fun s => rate m d (s,p)) (Icc 0 t) :=
    (continuousOn_const.inner (hC.mono (Icc_subset_Icc_right ht.2))).integrableOn_compact isCompact_Icc
  have ht' := hi.mono_set (Icc_subset_Icc_right ht.2)
  have hle : (∫ s in Icc 0 t, (2*R) * rate m d (s,p)) ≤
      ∫ s in Icc 0 t, ‖d‖^2 + R^2 * ‖D T m (s,p)‖^2 := by
    refine integral_mono (hj.const_mul _)
      ((integrable_const _).add (ht'.const_mul _)) (fun s => ?_)
    change (2*R) * ⟪d,D T m (s,p)⟫ ≤ ‖d‖^2 + R^2 * ‖D T m (s,p)‖^2
    have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm d (D T m (s,p))) hr.le
    nlinarith [sq_nonneg (‖d‖ - R * ‖D T m (s,p)‖)]
  rw [integral_const_mul, he, integral_add (integrable_const _) (ht'.const_mul _),
    setIntegral_const,Real.volume_real_Icc_of_le ht.1,sub_zero,smul_eq_mul,integral_const_mul] at hle
  have hmono : (∫ s in Icc 0 t, ‖D T m (s,p)‖^2) ≤ ∫ s in Icc 0 R, ‖D T m (s,p)‖^2 :=
    setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_right ht.2))
  apply le_of_mul_le_mul_left _ hr
  change R * ‖d‖^2 ≤ _
  linarith only [hle, mul_le_mul_of_nonneg_left hmono (sq_nonneg R),
    mul_le_mul_of_nonneg_right ht.2 (sq_nonneg ‖d‖)]


end MicromagneticDynamicsLaw.ZeemanLocal
