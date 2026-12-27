-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriJointFilm
public import MicromagneticDynamicsLaw.FerriJointExample

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriJoint

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace

open Ferri Ferri.Bridge Ferri.Bridge.Periodic Noether.Cylinder

variable {L : ℝ} [Fact (0 < L)] {h : ℝ} {D : Periodic.Film L h}
    {F : Density (AddCircle L × ℝ)} {a b : Film.WallPath L h} {T t : ℝ}

/-- Measured averages on the physical pair of walls. -/
structure Measurements (F : Density (AddCircle L × ℝ)) (D : Periodic.Film L h)
    (a b : Film.WallPath L h) (T : ℝ) : Prop where
  first : avg T (filmFlow F D a b).v₁ = avg T (speed a)
  second : avg T (filmFlow F D a b).v₂ = avg T (speed b)
  x : avg T (filmFlow F D a b).x = avg T (dx a)
  y : avg T (filmFlow F D a b).y = avg T (dx b)
  p : avg T (filmFlow F D a b).p₁ = avg T (phase D.profile.reference a)
  q : avg T (filmFlow F D a b).p₂ = avg T (fun t => -phase D.profile.reference b t)
  power : avg T (filmFlow F D a b).W = avg T (fun t => Dα D.A D.B (dt a t) (dt b t))
  drag : avg T (filmFlow F D a b).drag = avg T (Bridge.drag D.profile.reference D.A D.B a b)
  torque : avg T (filmFlow F D a b).τ = avg T (axialTorque F D a b)

namespace Window
variable (w : Window F D a b T)
include w

theorem torque_eq :
    (filmFlow F D a b).τ =ᵐ[window T] axialTorque F D a b :=
  w.tests.mono fun _ ht => ht.2.2.1.deriv.symm

theorem readings : Measurements F D a b T := by
  have he := w.reduction.mono fun _ ht => (Classical.choose_spec ht).read D.background
  exact ⟨avg_congr (he.mono fun _ hh => hh.1), avg_congr (he.mono fun _ hh => hh.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.1), avg_congr (he.mono fun _ hh => hh.2.2.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.2.2.1), avg_congr (he.mono fun _ hh => hh.2.2.2.2.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.2.2.2.2.1),
    avg_congr (he.mono fun _ hh => hh.2.2.2.2.2.2.2), avg_congr w.torque_eq⟩

/-- The signed finite-window force and power laws, using the actual
derivatives of the two layers and the increment of the literal energy. -/
theorem balances :
    let R := D.profile.reference
    Pnet D.A D.B (avg T (phase R a)) (avg T (fun t => -phase R b t)) +
      avg T (fun t => Dα D.A D.B (-⟪a.g t 0,a.p t⟫) (-⟪b.g t 0,b.p t⟫)) = D.drive ∧
    avg T (fun t => Dα D.A D.B (dt a t) (dt b t)) =
      2*(L*h)*(D.μ₀*D.H)*(D.A.M*avg T (speed a)-D.B.M*avg T (speed b)) -
      (energy F D a b T-energy F D a b 0)/T := by
  have r := w.readings
  have hw := w.laws
  have hf := hw.force
  have hp := hw.power
  have hc : avg T (filmFlow F D a b).C =
      avg T (fun t => Dα D.A D.B (-⟪a.g t 0,a.p t⟫) (-⟪b.g t 0,b.p t⟫)) := by
    apply avg_congr
    apply Eventually.of_forall
    intro t
    change Dα D.A D.B (-⟪a.g t 0,a.p t⟫) (-⟪-(b.g t 0),-(b.p t)⟫) = _
    rw [inner_neg_left, inner_neg_right, neg_neg]
  have ha : (filmFlow F D a b).S = L*h := Film.area_eq D.thickness
  rw [hw.meanP, r.p, r.q, hc, drive_eq] at hf
  rw [r.power, ha, r.first, r.second] at hp
  exact ⟨hf,hp⟩

/-- Simultaneous rotation balance, without any positivity condition on the drive. -/
theorem spin :
    2*(L*h)*(D.A.s*avg T (speed a)-D.B.s*avg T (speed b)) =
      avg T (axialTorque F D a b) + avg T (drag D.profile.reference D.A D.B a b) := by
  have hr := w.readings
  have hs := w.laws.spin
  have ha : (filmFlow F D a b).S = L*h := Film.area_eq D.thickness
  rw [ha,hr.first,hr.second,hr.drag,hr.torque] at hs
  exact hs

/-- Theorem 1.5(a) on a finite interval, including the joint anisotropy
drift. The two signed mean velocities need not coincide. -/
theorem finite (hf : 0 < D.drive) :
    let X := Dα D.A D.B (avg T (dx a)) (avg T (dx b))
    let Y := Dinv D.A D.B (avg T (dx a)) (avg T (dx b))
    let G := Pnet D.A D.B (avg T (phase D.profile.reference a))
      (avg T (fun t => -phase D.profile.reference b t))
    let Veff := (D.A.M*avg T (speed a)-D.B.M*avg T (speed b))/(D.A.M-D.B.M) -
      (energy F D a b T-energy F D a b 0)/(D.drive*T)
    0 < X ∧ 0 < Y ∧ (D.drive-G)^2/X + G^2/Y ≤ D.drive*Veff ∧
      floorValue D.drive X Y G ≤ Veff := by
  have hw := w.laws
  have r := w.readings
  rw [← drive_eq F D a b] at hf
  have he := hw.finite_floor hf
  rw [hw.meanD, hw.meanI, hw.meanP, r.x, r.y, r.p, r.q, Flow.corrected, hw.effective,
    r.first, r.second, drive_eq] at he
  exact he

end Window

variable {v x y p q τ : ℝ}

theorem bound (hw : ∀ T, 0 < T → Window F D a b T)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v) :
    (filmFlow F D a b).Bound v :=
  ⟨fun T ht => (hw T ht).laws,
    ha.transfer fun T ht => (hw T ht).readings.first.symm,
    hb.transfer fun T ht => (hw T ht).readings.second.symm⟩

/-- Theorem 1.5(a) with binding in the limit, sublinear total energy drift,
and the observed Cesàro limits of longitudinal costs and gyrotropies. -/
theorem long_time (hw : ∀ T, 0 < T → Window F D a b T) (hf : 0 < D.drive)
    (hE : Tendsto (fun T => (energy F D a b T-energy F D a b 0)/T) atTop (𝓝 0))
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (hx : Cesaro (dx a) x) (hy : Cesaro (dx b) y)
    (hp : Cesaro (phase D.profile.reference a) p)
    (hq : Cesaro (fun t => -phase D.profile.reference b t) q) :
    let X := Dα D.A D.B x y
    let Y := Dinv D.A D.B x y
    let G := Pnet D.A D.B p q
    Cesaro (fun t => Dα D.A D.B (dt a t) (dt b t)) (D.drive*v) ∧
      0 < X ∧ 0 < Y ∧ 0 < v ∧ D.drive/v ≤ X+Y ∧
      (D.drive-G)^2/X + G^2/Y ≤ D.drive*v ∧
      D.drive/(X+Y)+(X+Y)/(D.drive*X*Y)*(G-Y/(X+Y)*D.drive)^2 ≤ v := by
  have r (T : ℝ) (ht : 0 < T) := (hw T ht).readings
  have h := bound hw ha hb
  rw [← drive_eq F D a b] at hf ⊢
  obtain ⟨hd,hi,he,hm⟩ := h.long_floor hf hE
    (hx.transfer fun T ht => (r T ht).x.symm) (hy.transfer fun T ht => (r T ht).y.symm)
    (hp.transfer fun T ht => (r T ht).p.symm) (hq.transfer fun T ht => (r T ht).q.symm)
  have hsum := add_pos hd hi
  unfold floorValue at hm
  have hl := le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hsum.le (mul_pos (mul_pos hf hd) hi).le) (sq_nonneg _))) hm
  have hv := lt_of_lt_of_le (div_pos hf hsum) hl
  exact ⟨(h.power hE).transfer fun T ht => (r T ht).power, hd, hi, hv,
    (div_le_iff₀ hv).mpr (by rw [mul_comm]; exact (div_le_iff₀ hsum).mp hl), he, hm⟩

/-- Theorem 1.5(b). Mean drag exists once the signed velocities are
bound and the mean derivative on the physical rotation orbit exists. -/
theorem spin_balance (hw : ∀ T, 0 < T → Window F D a b T)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (ht : Cesaro (axialTorque F D a b) τ) :
    ∃ d, Cesaro (drag D.profile.reference D.A D.B a b) d ∧
      2*(L*h)*(D.A.s-D.B.s)*v = τ + d ∧ (D.A.s = D.B.s → d = -τ) := by
  have he := (bound hw ha hb).drag_limit
    (ht.transfer fun T hT => (hw T hT).readings.torque.symm)
  have hs : (filmFlow F D a b).S = L*h := Film.area_eq D.thickness
  rw [hs] at he
  change Cesaro _ (2*(L*h)*(D.A.s-D.B.s)*v - τ) at he
  refine ⟨_, he.transfer fun T hT => (hw T hT).readings.drag, by ring, ?_⟩
  intro hs'
  rw [hs']
  ring

/-- A uniform bound on the total simultaneous torque yields the
uncompensated speed ceiling when mean drag vanishes. -/
theorem ceiling (hw : ∀ T, 0 < T → Window F D a b T)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (hs : D.A.s ≠ D.B.s) (hd : Cesaro (drag D.profile.reference D.A D.B a b) 0)
    (ht : Cesaro (axialTorque F D a b) τ) {k : ℝ}
    (hk : ∀ T, 0 < T → ∀ᵐ t ∂window T, |axialTorque F D a b t| ≤ k) :
    |v| ≤ k/(2*(L*h)*|D.A.s-D.B.s|) := by
  have he : (filmFlow F D a b).S = L*h := Film.area_eq D.thickness
  rw [← he]
  refine (bound hw ha hb).ceiling hs (hd.transfer fun T hT => (hw T hT).readings.drag.symm)
    (ht.transfer fun T hT => (hw T hT).readings.torque.symm) ?_
  intro T hT
  filter_upwards [hk T hT, (hw T hT).torque_eq] with t hl hq
  rw [hq]
  exact hl

/-- Theorem 1.5(b). The four canting terms and their bound use the true
essential supremum of the physical half-sum. No energy symmetry is needed. -/
theorem Window.sobolev (w : Window F D a b T) :
    ∀ᵐ t ∂window T,
      let P₁ := phase D.profile.reference a t
      let P₂ := -phase D.profile.reference b t
      let B := cantNorm a b t
      let nx := cant (a.g t 0) (b.g t 0)
      let cx := neel (a.g t 0) (b.g t 0)
      let nt := cant (a.p t) (b.p t)
      let ct := neel (a.p t) (b.p t)
      Pnet D.A D.B P₁ P₂ = (D.A.s-D.B.s)/2*(P₁-P₂) +
        (D.A.s+D.B.s)/2*remainderIntegral D.profile.reference a b t ∧
      P₁+P₂ = remainderIntegral D.profile.reference a b t ∧
      |P₁+P₂| ≤ 2*(B*‖nx‖*‖nt‖ + ‖cx‖*‖nt‖ + ‖nx‖*‖ct‖ + B*‖cx‖*‖ct‖) := by
  filter_upwards [w.reduction] with t hg
  obtain ⟨g,r⟩ := hg
  have hm := Reduction.model (P := D.params) (a := a) (b := b) (g := g) D.background
  have hb := eLpNormEssSup_le_of_ae_bound r.atTime.unit_canting
  have hc : ∀ᵐ y ∂cyl (sectionMeasure L h), ‖cantField a b t y‖ ≤ cantNorm a b t := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun z => cantField a b t z)
      (cyl (sectionMeasure L h))] with z hz
    simpa only [toReal_eNorm, cantNorm] using!
      ENNReal.toReal_mono (hb.trans_lt ENNReal.ofReal_lt_top).ne hz
  have he := r.atTime.canting_estimate hm ENNReal.toReal_nonneg hc
  obtain ⟨_,_,_,_,hp,hq,_⟩ := r.atTime.read hm
  rw [Flow.P,hp,hq] at he
  exact he

theorem Window.no_canting (w : Window F D a b T)
    (hz : ∀ t ∈ Set.Icc 0 T, cantField a b t = 0) :
    ∀ᵐ t ∂window T, phase D.profile.reference a t - phase D.profile.reference b t = 0 := by
  have hi : ∀ᵐ t ∂window T, t ∈ Set.Ioo 0 T := by
    rw [window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [w.reduction,hi] with t hg ht
  obtain ⟨g,r⟩ := hg
  have hm := Reduction.model (P := D.params) (a := a) (b := b) (g := g) D.background
  have he := r.atTime.zero_canting hm ((show ∀ᶠ s in 𝓝 t, s ∈ Set.Icc 0 T from
    Icc_mem_nhds ht.1 ht.2).mono hz)
  obtain ⟨_,_,_,_,hp,hq,_⟩ := r.atTime.read hm
  rw [hp,hq,← sub_eq_add_neg] at he
  exact he

end MicromagneticDynamicsLaw.FerriJoint
