-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Dynamics
public import MicromagneticDynamicsLaw.Planar
public import MicromagneticDynamicsLaw.Skyrmion
public import MicromagneticDynamicsLaw.DynamicsBridgeGilbert

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

namespace Bridge
open Skyrmion

/-! ## Space-time averages and the bounded dipole -/

section

namespace Film
variable (F : Film)

/-- The actual time average of the unfolded velocity, using both scalar components. -/
def meanVelocity (r : ℝ) : Dynamics.Plane :=
  ((∫ t in Ioc 0 r, (velocity F.m F.μ F.h F.Q t).1) / r,
   (∫ t in Ioc 0 r, (velocity F.m F.μ F.h F.Q t).2) / r)

theorem window_g {r : ℝ} (hr : 0 < r) : (F.averages r).g = gyro F.Q F.h :=
  Gram.cesaro_charge (A := F.gram) hr fun _ ht => F.gyro_eq ht.le

theorem window_P {r : ℝ} (hr : 0 < r) :
    (F.averages r).P = ((∫ t in Ioc 0 r, (F.gram t).P.1) / r,
      (∫ t in Ioc 0 r, (F.gram t).P.2) / r) :=
  Prod.ext (time_average _ hr) (time_average _ hr)

theorem mean_eq {r : ℝ} (hr : 0 < r) (hQ : F.Q ≠ 0) :
    (F.averages r).velocity = F.meanVelocity r := by
  have hx : (∫ t in Ioc 0 r, (velocity F.m F.μ F.h F.Q t).1) =
      ∫ t in Ioc 0 r, (F.gram t).P.2 / gyro F.Q F.h := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hg : (F.gram t).g = gyro F.Q F.h := F.gyro_eq ht.1.le
    rw [← F.velocity_eq ht.1.le hQ,Gram.velocity,hg]
  have hy : (∫ t in Ioc 0 r, (velocity F.m F.μ F.h F.Q t).2) =
      ∫ t in Ioc 0 r, -(F.gram t).P.1 / gyro F.Q F.h := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hg : (F.gram t).g = gyro F.Q F.h := F.gyro_eq ht.1.le
    rw [← F.velocity_eq ht.1.le hQ,Gram.velocity,hg]
  rw [meanVelocity,hx,hy,Gram.velocity,F.window_g hr,F.window_P hr,integral_div,
    integral_div,integral_neg]
  ext <;> dsimp only <;> ring

theorem transport (hS : F.S = slab F.h) {r : ℝ} (hr : 0 < r) :
    PlaneMotion F.M (flux F.m F.μ) 0 r := by
  rcases F.domain with ⟨_,hi⟩|⟨C,hC,_⟩
  · unfold M μ
    rw [hS]
    exact (F.smooth r hr).transport (hi r hr).1
  · have hp : ((0,C.b+1,0) : Space) ∈ slab F.h :=
      ⟨⟨by linarith [F.hh],by linarith [F.hh]⟩,mem_univ _⟩
    rw [← hS,hC] at hp
    exact False.elim ((not_le.mpr (lt_add_one C.b)) hp.2.1.2)

/-- The neutral moment law comes from the proved unbounded cutoff identity. -/
theorem moment (hS : F.S = slab F.h) : Gram.MomentLaw F.averages F.M := by
  intro r hr
  have hm := F.transport hS hr
  have hx := hm.x.increment 0 r le_rfl hr.le le_rfl
  have hy := hm.y.increment 0 r le_rfl hr.le le_rfl
  rw [intervalIntegral.integral_of_le hr.le] at hx hy
  rw [F.window_P hr,hx,hy,← integral_const_mul,← integral_const_mul]
  apply Prod.ext
  · refine congrArg (· / r) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [F.flux_eq ht.1.le]
  · refine congrArg (· / r) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [F.flux_eq ht.1.le]

end Film

namespace Flow.Adiabatic
variable {F : Film} {L : Flow F} {I : (Space → Vec) → ℝ} {B ref : Vec}

/-- Theorem 1.3(c), the charged velocity ellipse and strict Hall sign for actual maps. -/
theorem charged (H : L.Adiabatic I B ref) (hα : 0 < L.α) (hQ : F.Q ≠ 0)
    (hu : L.u ≠ 0) {A : Gram} (hc : Gram.Converges F.averages A)
    (he : Tendsto (fun r => (energy F I B ref r - energy F I B ref 0) / r) atTop (𝓝 0)) :
    A.PSD ∧ A.g = gyro F.Q F.h ∧ A.VelocityLaw L.α F.Q L.u A.velocity ∧
    Tendsto F.meanVelocity atTop (𝓝 A.velocity) := by
  obtain ⟨hp,hg,hl,hv⟩ := Frame.velocity_law (F := F.frame) (T := F.p) H.spin hα F.hh hQ hu
    F.square (fun _ ht => F.gyro_eq ht.le) H.pure hc he
  exact ⟨hp,hg,hl,hv.congr' ((eventually_gt_atTop 0).mono fun _ hr => F.mean_eq hr hQ)⟩

/-- Theorem 1.3(d), the unbounded-plane bounded-dipole implication.
The estimate itself does not require the charge to vanish. -/
theorem neutral (H : L.Adiabatic I B ref) (hα : 0 < L.α) (hS : F.S = slab F.h)
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖F.M t‖ ≤ C)
    (he : Tendsto (fun r => (energy F I B ref r - energy F I B ref 0) / r) atTop (𝓝 0)) :
    Tendsto (fun r => (F.averages r).P) atTop (𝓝 (0 : Dynamics.Plane)) ∧
    Tendsto (fun r => (F.averages r).Dt) atTop (𝓝 0) :=
  Frame.neutral_law (F := F.frame) (T := F.p) H.spin hα F.square H.pure (F.moment hS) hb he

end Flow.Adiabatic

namespace Film
variable (F : Film)

/-- The mean is a Bochner integral of an integrable velocity. -/
theorem mean_integral {r : ℝ} (hr : 0 < r) (hQ : F.Q ≠ 0) :
    IntegrableOn (velocity F.m F.μ F.h F.Q) (Ioc 0 r) ∧
    F.meanVelocity r = r⁻¹ • ∫ t in Ioc 0 r, velocity F.m F.μ F.h F.Q t := by
  have hw : Gram.WindowIntegrable F.gram r := (F.square r hr).window
  have hi : IntegrableOn (velocity F.m F.μ F.h F.Q) (Ioc 0 r) := by
    apply ((hw.py.div_const (gyro F.Q F.h)).prodMk (hw.px.neg.div_const (gyro F.Q F.h))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hg : (F.gram t).g = gyro F.Q F.h := F.gyro_eq ht.1.le
    rw [← F.velocity_eq ht.1.le hQ,Gram.velocity,hg]
    rfl
  refine ⟨hi, Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst,fst_integral hi,smul_eq_mul,← div_eq_inv_mul]
    rfl
  · rw [Prod.smul_snd,snd_integral hi,smul_eq_mul,← div_eq_inv_mul]
    rfl

end Film

end

/-! ## Physical Gram entries and convergence from tensor and velocity limits -/

section

namespace Film
variable (F : Film)

theorem pair {t : ℝ} (ht : 0 ≤ t) {v w : Event}
    (hv : v ∈ ({X,Y,T} : Set Event)) (hw : w ∈ ({X,Y,T} : Set Event)) :
    ⟪F.field t v hv, F.field t w hw⟫ =
      ∫ p, ⟪D v F.m (t,p), D w F.m (t,p)⟫ ∂F.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.coe t v hv,F.coe t w hw] with p h1 h2
  rw [h1,h2,clock_eq ht]

/-- Every component of the abstract Gram record is the corresponding spatial integral
of derivatives of the original map. -/
theorem data {t : ℝ} (ht : 0 ≤ t) :
    F.gram t = Skyrmion.Spin.data F.μ (fun p => F.m (t,p))
      (partialField F.m t X) (partialField F.m t Y) (partialField F.m t T) := by
  simp only [gram, frame, instant, Instant.frame, Frame.gram, Frame.g, Frame.D, x, y, p,
    F.pair ht, F.pairing ht, real_inner_self_eq_norm_sq]
  simp only [triple, spin_dot, spinCross_apply, Skyrmion.Spin.data, partialField]

theorem avg_velocity_flux {r : ℝ} (hr : 0 < r) (hQ : F.Q ≠ 0) :
    (F.averages r).P = -gyro F.Q F.h • eps (F.meanVelocity r) := by
  rw [← F.mean_eq hr hQ, ← F.window_g hr]
  exact Gram.flux_velocity (by rw [F.window_g hr]; exact gyro_ne hQ F.hh)

theorem limit_gyro : Tendsto (fun r => (F.averages r).g) atTop (𝓝 (gyro F.Q F.h)) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop (0:ℝ)).mono
    fun _ hr => (F.window_g hr).symm)

end Film

namespace Flow.Adiabatic
variable {F : Film} {L : Flow F} {I : (Space → Vec) → ℝ} {B ref : Vec}

theorem windows (H : L.Adiabatic I B ref) :
    Gram.Windows F.averages (energy F I B ref) L.α L.s L.u :=
  H.pure.windows fun r hr => (F.square r hr).window

/-- It suffices to prescribe the limits of the three spatial entries and of the
actual mean velocity. The balances force convergence of all remaining entries. -/
theorem charged_limits (H : L.Adiabatic I B ref) (hα : 0 < L.α) (hQ : F.Q ≠ 0)
    (hu : L.u ≠ 0) {D : Tensor} {v : Dynamics.Plane}
    (hxx : Tendsto (fun r => (F.averages r).D.xx) atTop (𝓝 D.xx))
    (hxy : Tendsto (fun r => (F.averages r).D.xy) atTop (𝓝 D.xy))
    (hyy : Tendsto (fun r => (F.averages r).D.yy) atTop (𝓝 D.yy))
    (hv : Tendsto F.meanVelocity atTop (𝓝 v))
    (he : Tendsto (fun r => (energy F I B ref r - energy F I B ref 0) / r) atTop (𝓝 0)) :
    ∃ A : Gram, A.D = D ∧ A.g = gyro F.Q F.h ∧ A.PSD ∧ Gram.Converges F.averages A ∧
      A.VelocityLaw L.α F.Q L.u v := by
  let g := gyro F.Q F.h
  let P := -g • eps v
  have heps : Continuous eps := by unfold eps; fun_prop
  have hp : Tendsto (fun r => (F.averages r).P) atTop (𝓝 P) := by
    have h := (tendsto_const_nhds (x := -g)).smul (heps.continuousAt.tendsto.comp hv)
    exact h.congr' ((eventually_gt_atTop 0).mono fun r hr => (F.avg_velocity_flux hr hQ).symm)
  let C := L.α⁻¹ • -(P + g • eps L.u)
  have hc : Tendsto (fun r => (F.averages r).C) atTop (𝓝 C) := by
    have h := (tendsto_const_nhds (x := L.α⁻¹)).smul
      (hp.add (F.limit_gyro.smul (tendsto_const_nhds (x := eps L.u)))).neg
    refine h.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
    rw [← eq_neg_of_add_eq_zero_right (H.windows.translation r hr),smul_smul,
      inv_mul_cancel₀ hα.ne',one_smul]
  let dt := (-dot L.u P) / L.α
  have hd : Tendsto (fun r => (F.averages r).Dt) atTop (𝓝 dt) := by
    have hw : Continuous (dot L.u) := by unfold dot; fun_prop
    have h := ((he.neg.div_const L.s).sub (hw.continuousAt.tendsto.comp hp)).div_const L.α
    simp only [neg_zero,zero_div,zero_sub] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
    simp only [Function.comp_apply]
    rw [div_eq_iff hα.ne', sub_eq_iff_eq_add, div_eq_iff H.spin.ne']
    linarith only [H.windows.power r hr]
  let A : Gram := ⟨D,g,C,P,dt⟩
  have ha : Gram.Converges F.averages A := ⟨hxx,hxy,hyy,F.limit_gyro,hc,hp,hd⟩
  obtain ⟨psd,hg,hl,hv'⟩ := H.charged hα hQ hu ha he
  rw [tendsto_nhds_unique hv' hv] at hl
  exact ⟨A,rfl,hg,psd,ha,hl⟩

end Flow.Adiabatic

end

end Bridge

end MicromagneticDynamicsLaw.Dynamics
