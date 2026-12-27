-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Dynamics
public import MicromagneticDynamicsLaw.Planar
public import MicromagneticDynamicsLaw.Skyrmion
public import MicromagneticDynamicsLaw.DynamicsBridgeLimits
public import MicromagneticDynamicsLaw.DynamicsBridgeHall

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

namespace Bridge
open Skyrmion

/-!
# Theorem 1.3(c,d) for moving unit magnetizations

`Film` supplies the smooth map, its slab and the derivative energies on finite windows.
`Flow` adds the pointwise Gilbert equation. The applied field B includes its physical
prefactor. The reference spin in the Zeeman integral is constant.

`Flow.balance` and `Flow.power` give the general instantaneous force and power identities.
`Flow.hall`, `Flow.neutral_axes` and `Flow.neutral_drift` use actual rigid translations.
`Flow.Adiabatic.charged_limits` needs only the spatial tensor and guiding-velocity limits
in addition to sublinear total energy change.
-/

variable {F : Film} {L : Flow F} {I : (Space → Vec) → ℝ} {B ref : Vec}

/-- Spatial localization and one of the two time hypotheses on the infinite slab.
A periodic cell requires no decay assumptions. -/
structure Localization (F : Film) (B ref : Vec) : Prop where
  excess : F.S = slab F.h → ∀ t, 0 ≤ t → Integrable (fun p => F.m (t,p) - ref) F.μ
  x : F.S = slab F.h → ∀ t, 0 ≤ t → Integrable (partialField F.m t X) F.μ
  y : F.S = slab F.h → ∀ t, 0 ≤ t → Integrable (partialField F.m t Y) F.μ
  time : F.S = slab F.h → (∃ c : ℝ, B = c • ref) ∨
    ∀ r, 0 < r → Integrable (D T F.m) (F.spaceTimeMeasure r)

theorem Localization.periodic {C : Box} (hc : F.S = C.cell F.h) (B ref : Vec) :
    Localization F B ref := by
  have he : F.S ≠ slab F.h := by
    intro h
    have hp : ((0,C.b+1,0) : Space) ∈ slab F.h :=
      ⟨⟨by linarith [F.hh],by linarith [F.hh]⟩,mem_univ _⟩
    rw [← h,hc] at hp
    exact (not_le.mpr (lt_add_one C.b)) hp.2.1.2
  constructor <;> exact fun h => (he h).elim

theorem Localization.control (A : Localization F B ref) : F.Control B ref := by
  rcases F.domain with ⟨e,_⟩|⟨C,e,_⟩
  · apply F.control_of_decay B ref (A.excess e) (A.x e) (A.y e)
    rcases A.time e with h|h
    · refine .inl ⟨h,?_⟩
      have hi := A.excess e 0 le_rfl
      rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
      apply (hi.norm.const_mul (1+‖ref‖)).mono' (hi.aestronglyMeasurable.norm.pow 2)
      filter_upwards [ae_restrict_mem F.measurable] with p hp
      have le := norm_sub_le (F.m (0,p)) ref
      rw [F.unit (t := 0) le_rfl (F.sub hp)] at le
      change ‖‖F.m (0,p) - ref‖ ^ 2‖ ≤ (1+‖ref‖) * ‖F.m (0,p) - ref‖
      rw [norm_pow,norm_norm,sq]
      exact mul_le_mul_of_nonneg_right le (norm_nonneg (F.m (0,p) - ref))
    · exact .inr h
  · exact F.control_cell e B ref

/-- The variational inputs for an unpinned pure drive. They concern the internal functional
on translated configurations and on the solution path. No translation test, magnetic
power balance, Zeeman chain rule or integrated equation is part of these assumptions. -/
structure Unpinned (L : Flow F) (I : (Space → Vec) → ℝ) (B ref : Vec) : Prop where
  spin : 0 < L.s
  beta : L.β = 0
  dl : L.d = 0
  localization : Localization F B ref
  translation : ∀ t, 0 < t → L.Translation I B 0 t
  regular : (ContinuousAt (Flow.internal F I) 0 ∧
    ∀ t, 0 < t → DifferentiableAt ℝ (Flow.internal F I) t) ∨
    (∀ r, 0 < r → AbsolutelyContinuousOnInterval (Flow.internal F I) 0 r)
  first : ∀ᵐ t, 0 < t → Integrable (F.work B T t) F.μ →
    HasDerivAt (Flow.internal F I)
      (∫ p, ⟪L.internalGradient B 0 t p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t

theorem Unpinned.adiabatic (H : Unpinned L I B ref) : L.Adiabatic I B ref :=
  ⟨H.spin,H.beta,H.dl,H.localization.control,H.translation,H.regular,H.first⟩

theorem Unpinned.driven_windows (H : Unpinned L I B ref) :
    Gram.PureDrive F.gram (Flow.energy F I B ref) L.α L.s L.u := H.adiabatic.pure

/-- Charged global motion on the plane or torus. The mean velocity is calculated
by integrating the actual topological current, in the latter case without a seam. -/
theorem theorem_1_3_c (H : Unpinned L I B ref) (hα : 0 < L.α) (hQ : F.Q ≠ 0)
    (hu : L.u ≠ 0) {D : Tensor} {v : Dynamics.Plane}
    (hxx : Tendsto (fun r => (F.averages r).D.xx) atTop (𝓝 D.xx))
    (hxy : Tendsto (fun r => (F.averages r).D.xy) atTop (𝓝 D.xy))
    (hyy : Tendsto (fun r => (F.averages r).D.yy) atTop (𝓝 D.yy))
    (hv : Tendsto F.meanVelocity atTop (𝓝 v))
    (he : Tendsto (fun r => (Flow.energy F I B ref r - Flow.energy F I B ref 0) / r)
      atTop (𝓝 0)) :
    ∃ A : Gram, A.D = D ∧ A.g = gyro F.Q F.h ∧ A.PSD ∧ Gram.Converges F.averages A ∧
      A.VelocityLaw L.α F.Q L.u v :=
  H.adiabatic.charged_limits hα hQ hu hxx hxy hyy hv he

/-- Bounded dipole on the infinite slab forces zero mean Pontryagin flux and dissipation.
This applies in particular at zero charge without using division by the charge. -/
theorem theorem_1_3_d_neutral (H : Unpinned L I B ref) (hα : 0 < L.α)
    (hS : F.S = slab F.h) (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖F.M t‖ ≤ C)
    (he : Tendsto (fun r => (Flow.energy F I B ref r - Flow.energy F I B ref 0) / r)
      atTop (𝓝 0)) :
    Tendsto (fun r => (F.averages r).P) atTop (𝓝 (0 : Dynamics.Plane)) ∧
    Tendsto (fun r => (F.averages r).Dt) atTop (𝓝 0) :=
  H.adiabatic.neutral hα hS hb he

/-! ## Nontrivial charged example -/

section

namespace Traveling
open Wave

/-- An actual charged traveling wave on the periodic cell. -/
def film : Film where
  m := traveling.m
  h := 1
  S := cell.cell 1
  smooth _ hr := ⟨one_pos,hr,fun _ _ => traveling.smooth.contDiffAt,
    fun p _ => traveling.unit p⟩
  domain := .inr ⟨cell,rfl,by simp [cell]; positivity,by simp [cell]; positivity,
    periodic_x,periodic_y⟩

theorem charge : film.Q = -1 := Wave.charge 0

theorem translates (t : ℝ) : film.Translates t (1,0) := by
  rintro ⟨z,x,y⟩ _
  filter_upwards with r
  simp [film, traveling, wave, chart, T,X,Y,ex,ey,Prod.mk_add_mk, Prod.smul_mk,
    show x+r-(t+r) = x-t by ring]

theorem advects {t : ℝ} (ht : 0 < t) {p : Space} (hp : p ∈ film.S) :
    D T film.m (t,p) = -D X film.m (t,p) := by
  let l := fun r : ℝ => (t,p) + r • (T + X)
  have he : film.m ∘ l =ᶠ[𝓝 0] fun _ => film.m (t,p) := by
    simpa only [Filter.EventuallyEq, Function.comp_def,l,one_smul,zero_smul,add_zero] using translates t p hp
  have h0 : l 0 = (t,p) := by simp [l]
  have hl : HasDerivAt l (T + X) 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const (T+X)).const_add (t,p))
  have hm : DifferentiableAt ℝ film.m (l 0) := h0.symm ▸
    (film.regular ht.le (film.sub hp)).differentiableAt (by norm_num)
  have h := (hm.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl).unique
    ((hasDerivAt_const (0:ℝ) (film.m (t,p))).congr_of_eventuallyEq he)
  rw [h0,map_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Nonadiabatic STT with β = α transports this wave at the imposed velocity
when the internal, applied and pinning fields all vanish. -/
def flow (a : ℝ) : Flow film where
  s := 1
  γ := 1
  α := a
  β := a
  u := (1,0)
  pol := 0
  d := 0
  hd := MemLp.zero
  H := 0
  equation t ht := by
    filter_upwards [ae_restrict_mem film.measurable] with p hp
    simp [Gilbert,advects ht hp]

theorem spatial (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (flow a).SpatialTest t 0 := by
  refine ⟨ht, (fun _ => 0), (0 : Vec), (0 : Vec), ⟨fun _ _ => rfl,?_⟩,
    (film.control_cell (C := cell) rfl 0 0).atTime ht.le⟩
  intro v _
  have hz : ∀ᵐ p ∂film.μ, (0 : Field film.μ) p = 0 := Lp.coeFn_zero _ _ _
  have he : (∫ p, ⟪(flow a).internalGradient 0 0 t p,
      deriv (fun r => shift film.m t v r p) 0⟫ ∂film.μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with p hp
    rw [Flow.internalGradient,hp]
    simp [Flow.effectiveVariation,flow,MicromagneticDynamicsLaw.tangent]
  rw [he]
  exact hasDerivAt_const _ _

theorem check_motion (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (film.gram t).g = -4 * Real.pi ∧
    (film.gram t).velocity = (1,0) ∧
    Skyrmion.Force (film.frame t).D a (gyro film.Q film.h) (1,0) ((flow a).drive t 0) := by
  refine ⟨?_,?_,(flow a).rigid_force one_pos (spatial a ht) (translates t)⟩
  · change (film.frame t).g = _
    rw [film.gyro_eq ht.le,gyro,charge]
    change 4 * Real.pi * (-1) * 1 = _
    ring
  · have hq : film.Q ≠ 0 := by rw [charge]; norm_num
    exact (film.velocity_eq ht.le hq).trans (film.rigid_velocity ht (translates t) hq)

end Traveling

end


end Bridge

end MicromagneticDynamicsLaw.Dynamics
