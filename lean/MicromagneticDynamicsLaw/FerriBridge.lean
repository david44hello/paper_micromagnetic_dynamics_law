-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgePeriodic

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-! Theorem 1.5(a,b) for coupled fields. The weak equations are expressed
by substituting the Gilbert forces in the joint Robin pairing. The stored
second magnetization is the antipode of the physical one. Consequently its
velocity has the same chart sign as the first, while its gyrotropy has the
opposite sign. -/

variable [IsFiniteMeasure ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

variable {C : Coupled ν K} {P : Parameters C} {J : TestSpace ν} {a b : Path ν}
    {T v x y p q τ : ℝ}

omit [CompleteSpace K] in
/-- The actual coupled energy is absolutely continuous, and its change is
exactly the sum of the internal works from the Gilbert equations. -/
theorem WeakWindow.chain (h : WeakWindow P J a b T) :
    AbsolutelyContinuousOnInterval (internal C a b) 0 T ∧
    (∫ t, (P.flow a b).rate t ∂window T) = internal C a b T-internal C a b 0 :=
  ⟨h.solution.energy_ac, h.solution.energy_chain⟩

/-- The joint Noether identity, the torque derivative, and the power
balance for the actual weak solution at almost every time. -/
theorem WeakWindow.tests (h : WeakWindow P J a b T) (hC : Background C) :
    let f := P.flow a b
    ∀ᵐ t ∂window T, f.P t + f.C t = P.F ∧
      HasDerivAt (internal C a b) (f.rate t) t ∧
      HasDerivAt (energyAngle C a b t) (f.τ t) 0 ∧
      f.W t = 2*f.S*P.field*(C.M*speed a t-C.N*speed b t)-f.rate t ∧
      2*f.S*(P.A.s*speed a t-P.B.s*speed b t) = torque C a b t + drag C.R P.A P.B a b t := by
  have hs := h.solution
  have hm := hC.model P a b
  filter_upwards [hs.pair,hs.llg₁,hs.llg₂] with t ht hu hw
  have he := hm.solves ht hu hw
  obtain ⟨h₁,h₂,_,_,_,_,_,hd⟩ := ht.read hm
  have hp := he.power
  have hr := he.spin
  rw [h₁, h₂, ← hm.moments.1, ← hm.moments.2] at hp
  rw [h₁, h₂, hd] at hr
  have hx : (P.flow a b).τ t = torque C a b t := ht.angle.deriv.symm
  rw [hx] at hr
  exact ⟨he.force.trans (P.force_eq a b), ht.power, ht.angle, hp, hr⟩

/-- Theorem 1.5(a), finite observation time including the drift of the
mixed exchange, antiferromagnetic and nonlocal excess terms. -/
theorem WeakWindow.floor (h : WeakWindow P J a b T) (hC : Background C) (hF : 0 < P.F) :
    let D := Dα P.A P.B (avg T (dx a)) (avg T (dx b))
    let I := Dinv P.A P.B (avg T (dx a)) (avg T (dx b))
    let G := Pnet P.A P.B (avg T (phase C.R a)) (avg T (fun t => -phase C.R b t))
    0 < D ∧ 0 < I ∧ floorValue P.F D I G ≤
      (C.M*avg T (speed a)-C.N*avg T (speed b))/(C.M-C.N) -
        (internal C a b T-internal C a b 0)/(P.F*T) := by
  rw [← P.force_eq a b] at hF ⊢
  exact h.solution.mobility (hC.model P a b) hF

/-- Simultaneous U(1) rotation before passing to the limit. -/
theorem WeakWindow.spin (h : WeakWindow P J a b T) (hC : Background C) :
    2*ν.real Set.univ*(P.A.s*avg T (speed a)-P.B.s*avg T (speed b)) =
      avg T (torque C a b) + avg T (drag C.R P.A P.B a b) :=
  h.solution.rotation_balance (hC.model P a b)

/-- Theorem 1.5(b), Sobolev residual estimate in the same variables as
the mobility floor. A bound B = 1 is automatic. -/
theorem WeakWindow.canting (h : WeakWindow P J a b T) (hC : Background C)
    {B : ℝ → ℝ} (hb : ∀ᵐ t ∂window T, 0 ≤ B t ∧ ∀ᵐ z ∂cyl ν, ‖cantField a b t z‖ ≤ B t) :
    ∀ᵐ t ∂window T,
      let P₁ := phase C.R a t
      let P₂ := -phase C.R b t
      Pnet P.A P.B P₁ P₂ = (P.A.s-P.B.s)/2*(P₁-P₂) +
        (P.A.s+P.B.s)/2*remainderIntegral C.R a b t ∧
      P₁+P₂ = remainderIntegral C.R a b t ∧
      |P₁+P₂| ≤ remainderBound a b t (B t) :=
  h.solution.canting (hC.model P a b) hb

theorem WeakWindow.zero_canting (h : WeakWindow P J a b T) (hC : Background C)
    (hz : ∀ t, cantField a b t = 0) :
    ∀ᵐ t ∂window T, phase C.R a t + (-phase C.R b t) = 0 := by
  have hm := hC.model P a b
  filter_upwards [h.solution.pair] with t ht
  obtain ⟨_,_,_,_,hp,hq,_⟩ := ht.read hm
  rw [← hp, ← hq]
  exact ht.zero_canting hm (.of_forall hz)

/-- Theorem 1.5(a), including the limiting energy balance and strict
positivity. The energy includes the joint stray-field source. -/
theorem mobility (hC : Background C) (h : ∀ T, 0 < T → WeakWindow P J a b T)
    (hF : 0 < P.F) (hE : Tendsto (fun T => (internal C a b T-internal C a b 0)/T) atTop (𝓝 0))
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (hx : Cesaro (dx a) x) (hy : Cesaro (dx b) y)
    (hp : Cesaro (phase C.R a) p) (hq : Cesaro (fun t => -phase C.R b t) q) :
    let D := Dα P.A P.B x y
    let I := Dinv P.A P.B x y
    let G := Pnet P.A P.B p q
    Cesaro (fun t => Dα P.A P.B (dt a t) (dt b t)) (P.F*v) ∧
    0 < D ∧ 0 < I ∧ 0 < v ∧ P.F/v ≤ D+I ∧
    (P.F-G)^2/D + G^2/I ≤ P.F*v ∧
    P.F/(D+I)+(D+I)/(P.F*D*I)*(G-I/(D+I)*P.F)^2 ≤ v := by
  rw [← P.force_eq a b] at hF ⊢
  exact (global hC h).mobility hF hE ha hb hx hy hp hq

/-- Theorem 1.5(b), exact long-time rotation balance with existence of
the drag limit deduced from binding and the mean torque. -/
theorem rotation_balance (hC : Background C) (h : ∀ T, 0 < T → WeakWindow P J a b T)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v) (ht : Cesaro (torque C a b) τ) :
    ∃ d, Cesaro (drag C.R P.A P.B a b) d ∧
      2*ν.real Set.univ*(P.A.s-P.B.s)*v = τ+d ∧ (P.A.s = P.B.s → d = -τ) :=
  (global hC h).rotation_balance ha hb ht

theorem torque_ceiling (hC : Background C) (h : ∀ T, 0 < T → WeakWindow P J a b T)
    (ha : Cesaro (speed a) v) (hb : Cesaro (speed b) v)
    (hs : P.A.s ≠ P.B.s) (hd : Cesaro (drag C.R P.A P.B a b) 0)
    (ht : Cesaro (torque C a b) τ) {k : ℝ}
    (hk : ∀ T, 0 < T → ∀ᵐ t ∂window T, |torque C a b t| ≤ k) :
    |v| ≤ k/(2*ν.real Set.univ*|P.A.s-P.B.s|) :=
  (global hC h).ceiling ha hb hs hd ht hk

/-- Essential supremum of the physical half-sum on the cylinder. -/
def cantNorm (a b : Path ν) (t : ℝ) :=
  (eLpNormEssSup (fun y => cantField a b t y) (cyl ν)).toReal

omit [CompleteSpace K] in
theorem WeakWindow.cantNorm_bound (h : WeakWindow P J a b T) :
    ∀ᵐ t ∂window T, 0 ≤ cantNorm a b t ∧
      ∀ᵐ z ∂cyl ν, ‖cantField a b t z‖ ≤ cantNorm a b t := by
  filter_upwards [h.solution.pair] with t ht
  have hb := eLpNormEssSup_le_of_ae_bound ht.unit_canting
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [eNorm_ae_le_eLpNormEssSup (fun z => cantField a b t z) (cyl ν)] with z hz
  simpa only [toReal_eNorm, cantNorm] using! ENNReal.toReal_mono (hb.trans_lt ENNReal.ofReal_lt_top).ne hz

namespace Periodic.Film
open Noether.Cylinder
variable {L : ℝ} [Fact (0 < L)] {h : ℝ} {D : Film L h} {u w : WallPath L h}

/-- Work, power and the azimuthal derivative on the literal energy, which
agrees along the time path and the entire axial rotation orbit. -/
theorem Window.energy_tests (hw : D.Window u w T) :
    let f := D.params.flow u w
    AbsolutelyContinuousOnInterval (D.energy u w) 0 T ∧
    (∫ t, f.rate t ∂window T) = D.energy u w T - D.energy u w 0 ∧
    ∀ᵐ t ∂window T,
      HasDerivAt (D.energy u w) (f.rate t) t ∧
      HasDerivAt (spinEnergy D.medium u w t) (f.τ t) 0 ∧
      f.P t + f.C t = D.drive := by
  have he (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      D.energy u w t = internal D.medium u w t := (hw.density ht).energy
  have he₀ := he 0 (Set.left_mem_Icc.mpr hw.pos.le)
  have heT := he T (Set.right_mem_Icc.mpr hw.pos.le)
  refine ⟨hw.weak.chain.1.congr ?_, ?_, ?_⟩
  · rw [Set.uIcc_of_le hw.pos.le]
    exact fun t ht => (he t ht).symm
  · rw [he₀, heT]
    exact hw.weak.chain.2
  · have hi : ∀ᵐ t ∂window T, t ∈ Set.Ioo 0 T := by
      rw [window, ← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hi, hw.weak.tests D.background] with t ht hs
    have ha := (hw.density (Set.Ioo_subset_Icc_self ht)).orbit
    exact ⟨hs.2.1.congr_of_eventuallyEq
        (show D.energy u w =ᶠ[𝓝 t] internal D.medium u w from
          (show ∀ᶠ s in 𝓝 t, s ∈ Set.Icc 0 T from Icc_mem_nhds ht.1 ht.2).mono he),
      by rw [ha]; exact hs.2.2.1, hs.1.trans D.drive_eq⟩

/-- Finite-window weighted mobility and simultaneous spin balance on the
literal periodic slab. The two signed velocities can be different. -/
theorem Window.finite (hw : D.Window u w T) (hf : 0 < D.drive) :
    let X := Dα D.A D.B (avg T (dx u)) (avg T (dx w))
    let Y := Dinv D.A D.B (avg T (dx u)) (avg T (dx w))
    let G := Pnet D.A D.B (avg T (phase D.profile.reference u))
      (avg T (fun t => -phase D.profile.reference w t))
    0 < X ∧ 0 < Y ∧
    floorValue D.drive X Y G ≤
      (D.A.M*avg T (speed u)-D.B.M*avg T (speed w))/(D.A.M-D.B.M) -
      (D.energy u w T-D.energy u w 0)/(D.drive*T) ∧
    2*(L*h)*(D.A.s*avg T (speed u)-D.B.s*avg T (speed w)) =
      avg T (D.tau u w) + avg T (drag D.profile.reference D.A D.B u w) := by
  rw [← D.drive_eq] at hf ⊢
  have he := hw.weak.floor D.background hf
  have h₀ : D.energy u w 0 = internal D.medium u w 0 :=
    (hw.density (Set.left_mem_Icc.mpr hw.pos.le)).energy
  have hT : D.energy u w T = internal D.medium u w T :=
    (hw.density (Set.right_mem_Icc.mpr hw.pos.le)).energy
  refine ⟨he.1,he.2.1,?_,?_⟩
  · rw [h₀,hT]
    exact he.2.2
  · have hb := hw.weak.spin D.background
    rw [area_eq D.thickness] at hb
    rw [avg_congr hw.torque_eq]
    exact hb

/-- Part (a). All barred quantities refer to the physical fields. Energy
drift uses the literal local densities and the joint stray source. -/
theorem long_time (hw : ∀ T, 0 < T → D.Window u w T) (hf : 0 < D.drive)
    (hE : Tendsto (fun T => (D.energy u w T - D.energy u w 0)/T) atTop (𝓝 0))
    (hu : Cesaro (speed u) v) (hw' : Cesaro (speed w) v)
    (hx : Cesaro (dx u) x) (hy : Cesaro (dx w) y)
    (hp : Cesaro (phase D.profile.reference u) p)
    (hq : Cesaro (fun t => -phase D.profile.reference w t) q) :
    let X := Dα D.A D.B x y
    let Y := Dinv D.A D.B x y
    let G := Pnet D.A D.B p q
    Cesaro (fun t => Dα D.A D.B (dt u t) (dt w t)) (D.drive*v) ∧
    0 < X ∧ 0 < Y ∧ 0 < v ∧ D.drive/v ≤ X+Y ∧
    (D.drive-G)^2/X + G^2/Y ≤ D.drive*v ∧
    D.drive/(X+Y)+(X+Y)/(D.drive*X*Y)*(G-Y/(X+Y)*D.drive)^2 ≤ v := by
  have he : Tendsto (fun T => (internal D.medium u w T-internal D.medium u w 0)/T)
      atTop (𝓝 0) := by
    apply hE.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    unfold energy
    rw [((hw T ht).density (Set.right_mem_Icc.mpr ht.le)).energy,
      ((hw T ht).density (Set.left_mem_Icc.mpr ht.le)).energy]
  rw [← D.drive_eq] at hf ⊢
  exact mobility D.background (fun T ht => (hw T ht).weak) hf he hu hw' hx hy hp hq

/-- Part (b). The torque is computed by differentiating the literal energy
under simultaneous rotations. At compensation it exactly cancels mean drag. -/
theorem spin_balance (hw : ∀ T, 0 < T → D.Window u w T)
    (hu : Cesaro (speed u) v) (hw' : Cesaro (speed w) v)
    (ht : Cesaro (D.tau u w) τ) :
    ∃ d, Cesaro (drag D.profile.reference D.A D.B u w) d ∧
      2*(L*h)*(D.A.s-D.B.s)*v = τ + d ∧ (D.A.s = D.B.s → d = -τ) := by
  have he := rotation_balance D.background (fun T ht => (hw T ht).weak) hu hw'
    (ht.transfer fun T hT => avg_congr (hw T hT).torque_eq)
  rw [area_eq D.thickness] at he
  exact he

theorem ceiling (hw : ∀ T, 0 < T → D.Window u w T)
    (hu : Cesaro (speed u) v) (hw' : Cesaro (speed w) v)
    (hs : D.A.s ≠ D.B.s) (hd : Cesaro (drag D.profile.reference D.A D.B u w) 0)
    (ht : Cesaro (D.tau u w) τ) {k : ℝ}
    (hk : ∀ T, 0 < T → ∀ᵐ t ∂window T, |D.tau u w t| ≤ k) :
    |v| ≤ k/(2*(L*h)*|D.A.s-D.B.s|) := by
  have hb : ∀ T, 0 < T → ∀ᵐ t ∂window T, |torque D.medium u w t| ≤ k := by
    intro T hT
    filter_upwards [(hw T hT).torque_eq, hk T hT] with t he htk
    rw [← he]
    exact htk
  have he := torque_ceiling D.background (fun T ht => (hw T ht).weak) hu hw' hs hd
    (ht.transfer fun T hT => avg_congr (hw T hT).torque_eq) hb
  rw [area_eq D.thickness] at he
  exact he

/-- The signed sum of the two physical gyrotropies is precisely the
four-term residual controlled by the canting bound. -/
theorem Window.canting (hw : D.Window u w T) {B : ℝ → ℝ}
    (hb : ∀ᵐ t ∂window T, 0 ≤ B t ∧ ∀ᵐ z ∂cyl (sectionMeasure L h),
      ‖cantField u w t z‖ ≤ B t) :
    ∀ᵐ t ∂window T,
      let P₁ := phase D.profile.reference u t
      let P₂ := -phase D.profile.reference w t
      Pnet D.A D.B P₁ P₂ = (D.A.s-D.B.s)/2*(P₁-P₂) +
        (D.A.s+D.B.s)/2*remainderIntegral D.profile.reference u w t ∧
      P₁+P₂ = remainderIntegral D.profile.reference u w t ∧
      |P₁+P₂| ≤ remainderBound u w t (B t) :=
  hw.weak.canting D.background hb

/-- The four-term bound with the actual spatial L∞ norm of the canting
field, valid at almost every time with no additional canting hypotheses. -/
theorem Window.sobolev (hw : D.Window u w T) :
    ∀ᵐ t ∂window T,
      let P₁ := phase D.profile.reference u t
      let P₂ := -phase D.profile.reference w t
      let B := cantNorm u w t
      let nx := cant (u.g t 0) (w.g t 0)
      let cx := neel (u.g t 0) (w.g t 0)
      let nt := cant (u.p t) (w.p t)
      let ct := neel (u.p t) (w.p t)
      Pnet D.A D.B P₁ P₂ = (D.A.s-D.B.s)/2*(P₁-P₂) +
        (D.A.s+D.B.s)/2*remainderIntegral D.profile.reference u w t ∧
      P₁+P₂ = remainderIntegral D.profile.reference u w t ∧
      |P₁+P₂| ≤ 2*(B*‖nx‖*‖nt‖ + ‖cx‖*‖nt‖ + ‖nx‖*‖ct‖ + B*‖cx‖*‖ct‖) :=
  hw.canting hw.weak.cantNorm_bound

theorem Window.no_canting (hw : D.Window u w T)
    (hz : ∀ t ∈ Set.Icc 0 T, cantField u w t = 0) :
    ∀ᵐ t ∂window T, phase D.profile.reference u t - phase D.profile.reference w t = 0 := by
  have hm := D.background.model D.params u w
  have hi : ∀ᵐ t ∂window T, t ∈ Set.Ioo 0 T := by
    rw [window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hw.weak.solution.pair, hi] with t ht hi'
  obtain ⟨_,_,_,_,hp,hq,_⟩ := ht.read hm
  have he := ht.zero_canting hm ((show ∀ᶠ s in 𝓝 t, s ∈ Set.Icc 0 T from
    Icc_mem_nhds hi'.1 hi'.2).mono hz)
  rw [hp,hq,← sub_eq_add_neg] at he
  exact he

/-- Both gradient arguments along the spin orbit are weak gradients of
the associated rotated profiles, for every time in the window. -/
theorem Window.rotated_fields (hw : D.Window u w T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (θ : ℝ) :
    let R := D.profile.reference
    let U := D.profile.tails
    D.interior.WeakGradient (R.wall (rotated U (u.u t) θ)) (rotatedGrad (u.g t) θ) ∧
    D.interior.WeakGradient (R.wall (rotated U (w.u t) θ)) (rotatedGrad (w.g t) θ) :=
  ⟨weak_rotation D.profile.tails (weak_all hw.pos hw.one.ac hw.one.weak t ht) θ,
    weak_rotation D.profile.tails (weak_all hw.pos hw.two.ac hw.two.weak t ht) θ⟩

/-- Signed force and power balances using the actual longitudinal and
temporal derivatives, before the velocities have a common limit. -/
theorem Window.balances (hw : D.Window u w T) :
    let R := D.profile.reference
    Pnet D.A D.B (avg T (phase R u)) (avg T (fun t => -phase R w t)) +
      avg T (fun t => Dα D.A D.B (-⟪u.g t 0,u.p t⟫) (-⟪w.g t 0,w.p t⟫)) = D.drive ∧
    avg T (fun t => Dα D.A D.B (dt u t) (dt w t)) =
      2*(L*h)*(D.μ₀*D.H)*(D.A.M*avg T (speed u)-D.B.M*avg T (speed w)) -
      (D.energy u w T-D.energy u w 0)/T := by
  have m := D.background.model D.params u w
  have r := hw.weak.solution.readings m
  have hf := (hw.weak.solution.balances m).1
  have hp := (hw.weak.solution.balances m).2.1
  have hh := (hw.weak.solution.window_laws m).1
  have hc : avg T (D.params.flow u w).C =
      avg T (fun t => Dα D.A D.B (-⟪u.g t 0,u.p t⟫) (-⟪w.g t 0,w.p t⟫)) := by
    apply avg_congr
    apply Eventually.of_forall
    intro t
    change Dα D.A D.B (-⟪u.g t 0,u.p t⟫) (-⟪-(w.g t 0),-(w.p t)⟫) = _
    rw [inner_neg_left, inner_neg_right, neg_neg]
  rw [hh.meanP, r.p, r.q, hc, D.params.force_eq, D.drive_eq] at hf
  rw [r.power, m.area, area_eq D.thickness, r.first, r.second] at hp
  refine ⟨hf, ?_⟩
  unfold energy
  rw [((hw.density (Set.right_mem_Icc.mpr hw.pos.le))).energy,
    ((hw.density (Set.left_mem_Icc.mpr hw.pos.le))).energy]
  exact hp

end Periodic.Film

end Bridge

end MicromagneticDynamicsLaw.Ferri
