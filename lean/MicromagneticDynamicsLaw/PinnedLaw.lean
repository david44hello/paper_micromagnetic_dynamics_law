-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedPosition

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! Translation and power tests, with spatial pinning only. The
existential internal and effective fields below occur within each slice. -/

variable {S K : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {Jt : Noether.TestSpace ν}
  {D : Drive ν} {m : Motion ν} {pin : ℝ → Space ν} {U : ℝ → ℝ} {t T : ℝ}

def energy (F : Noether.Film ν K) (m : Motion ν) (U : ℝ → ℝ) (t : ℝ) :=
  F.energy (m.u t) (m.g t) + U t

def netForce (D : Drive ν) (R : Noether.Reference ν) (m : Motion ν)
    (pin : ℝ → Space ν) (t : ℝ) :=
  D.net (R.wall (m.u t)) (m.g t 0) (pin t)

def spinPower (D : Drive ν) (R : Noether.Reference ν) (m : Motion ν) (t : ℝ) :=
  D.sotPower (R.wall (m.u t)) (m.p t)

/-- Assumptions on the reference problem and geometry only. -/
structure Background (F : Noether.Film ν K) : Prop where
  positive : 0 < area ν
  orientation : Ferri.Bridge.Oriented F.T
  covariance : F.D.Covariant F.R F.M
  translations : ∀ w : Space ν, Continuous (fun a => Noether.translate ν a w)

/-- Differential and variational data at one time. U is the pinning energy
along the trajectory and pin is its tangent first variation. -/
structure Slice (F : Noether.Film ν K) (Jt : Noether.TestSpace ν)
    (D : Drive ν) (m : Motion ν) (pin : ℝ → Space ν) (U : ℝ → ℝ) (t : ℝ) : Prop where
  sphere : Noether.OnSphere F.R (m.u t)
  tail : Integrable (m.u t) (Noether.cyl ν)
  spatial : Jt.WeakGradient (F.R.wall (m.u t)) (m.g t)
  longitudinal : ∃ k, Noether.H1 Jt.jets (m.g t 0) k
  temporal : ∃ k, Noether.StrongDerivative m.u m.g (m.p t) k t ∧
    Noether.H1 Jt.jets (m.p t) k
  pinning : HasDerivAt U ⟪pin t,m.p t⟫ t
  solution : ∃ g H_eff, F.WeakRobin Jt.jets (m.u t) (m.g t) g ∧
    D.Equation (DMI.spin F.T sphere) (m.g t 0) (m.p t) (pin t) g H_eff

/-- Hypotheses on one positive time interval. There is no time norm
or time measurability hypothesis on the pinning variation. -/
structure Solution (F : Noether.Film ν K) (Jt : Noether.TestSpace ν)
    (D : Drive ν) (m : Motion ν) (pin : ℝ → Space ν) (U : ℝ → ℝ) (T : ℝ) : Prop where
  positive : 0 < T
  ac : m.AC T
  velocity : MemLp m.p 2 (times T)
  slices : ∀ᵐ t ∂times T, Slice F Jt D m pin U t

/-- The two signed balances in 1.1(a), with the actual excess
position and internal plus pinning energy. -/
structure Balance (F : Noether.Film ν K) (D : Drive ν) (m : Motion ν)
    (pin : ℝ → Space ν) (U : ℝ → ℝ) (t : ℝ) : Prop where
  velocity : HasDerivAt (position m) (speed m t) t
  force : D.s * phase F.R m t + D.α * D.s * correlation m t = netForce D F.R m pin t
  power : HasDerivAt (energy F m U)
    (D.load * speed m t + spinPower D F.R m t - D.α * D.s * dissipation m t -
      D.s * D.u * phase F.R m t + D.β * D.s * D.u * correlation m t) t

namespace Slice

variable (h : Slice F Jt D m pin U t) (bg : Background F)

include h bg in
theorem longitudinal_derivative :
    HasDerivAt (fun a => F.R.move a (m.u t)) (m.g t 0) 0 := by
  obtain ⟨k,hk⟩ := h.longitudinal
  exact (Jt.strong_wall F.T bg.translations h.sphere h.spatial hk).value

include h bg in
theorem tangent :
    Noether.Tangent F.R (m.u t) (m.g t 0) := by
  simpa using Noether.tangent_of_deriv (h.longitudinal_derivative bg)
    (.of_forall fun a => h.sphere.move a)

include h bg in
theorem jump :
    ⟪(DMI.axis F.T h.sphere).axial,m.g t 0⟫ = -(2 * area ν) :=
  Ferri.Bridge.endpoint bg.orientation h.sphere
    (DMI.axis F.T h.sphere).axial_ae (h.longitudinal_derivative bg)

include h bg in
theorem positive_stiffness : 0 < stiffness m t := by
  have hx : m.g t 0 ≠ 0 := by
    intro he
    have hj := h.jump bg
    rw [he,inner_zero_right] at hj
    linarith [bg.positive]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)

include h bg in
theorem balance (hs : ∀ᶠ r in 𝓝 t, Noether.OnSphere F.R (m.u r)) :
    Balance F D m pin U t := by
  obtain ⟨k,hk⟩ := h.longitudinal
  obtain ⟨l,hd,hp⟩ := h.temporal
  obtain ⟨g,H_eff,hr,he⟩ := h.solution
  let q := DMI.spin F.T h.sphere
  let a := DMI.axis F.T h.sphere
  let x := m.g t 0
  let p := m.p t
  let f := D.internal a x p (pin t)
  have ht := Noether.tangent_of_deriv hd.value hs
  have hfg : ⇑f =ᵐ[Noether.cyl ν] g := D.internal_ae a rfl (h.tangent bg) ht he
  have hw (v : Space ν) : ⟪f,v⟫ = ∫ y, ⟪g y,v y⟫ ∂Noether.cyl ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  have htrans : ⟪f,x⟫ = 0 := (hw x).trans
    (F.weak_noether Jt bg.covariance bg.translations h.tail h.sphere h.spatial hk hr).2.2
  have hpow : HasDerivAt (energy F m U) (⟪f,p⟫ + ⟪pin t,p⟫) t := by
    rw [hw]
    exact (F.chain_rule hd hs hp hr).add h.pinning
  obtain ⟨h1,h2⟩ := q.wall_tests x p f (pin t) (D.applied a) (D.sot q)
    D.α D.β D.s D.u (D.force a x p (pin t)) htrans
  have hX : -⟪D.applied a,x⟫ = D.load := by
    rw [Drive.applied, real_inner_smul_left, h.jump bg, Drive.load, area]
    ring
  have hV : ⟪D.applied a,p⟫ = D.load * speed m t := by
    rw [Drive.applied, real_inner_smul_left, ← speed_eq (m := m) (t := t) bg.positive F.T h.sphere ht,
      Drive.load, area]
    ring
  have hP : phase F.R m t = ⟪q.turn x,p⟫ := phase_eq F.T h.sphere
  have hS : -⟪D.sot q,p⟫ = spinPower D F.R m t := D.sot_power q p
  refine ⟨position_derivative (m := m) bg.orientation hs hd.value, ?_, hpow.congr_deriv ?_⟩
  · rw [hX, D.sot_force] at h1
    rw [hP, correlation, netForce, Drive.net, sub_neg_eq_add]
    exact h1
  · rw [hV, sub_eq_add_neg (D.load * speed m t), hS] at h2
    rw [hP, correlation, dissipation]
    change ⟪f,p⟫ + ⟪pin t,p⟫ = D.load * speed m t + spinPower D F.R m t -
      D.α * D.s * ‖p‖ ^ 2 - D.s * D.u * ⟪q.turn x,p⟫ +
      D.β * D.s * D.u * (-⟪x,p⟫)
    linarith only [h2]

end Slice

namespace Solution

variable (h : Solution F Jt D m pin U T)

include h in
theorem sphere : ∀ t ∈ Icc 0 T, Noether.OnSphere F.R (m.u t) := by
  have hc := h.ac.value.continuousOn
  rw [uIcc_of_le h.positive.le] at hc
  apply Noether.sphere_all F.T h.positive hc
  apply (ae_restrict_iff' measurableSet_Icc).mp
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact h.slices.mono fun _ ht => ht.sphere

include h in
theorem instantaneous (bg : Background F) :
    ∀ᵐ t ∂times T, Balance F D m pin U t := by
  have hi : ∀ᵐ t ∂times T, t ∈ Ioo 0 T := by
    rw [times, Ferri.window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [h.slices,hi] with t ht hti
  exact ht.balance bg (Eventually.mono (Icc_mem_nhds hti.1 hti.2) h.sphere)

end Solution

end MicromagneticDynamicsLaw.Pinned
