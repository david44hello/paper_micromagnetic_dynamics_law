-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriJoint

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriSequence

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace
open Ferri Ferri.Bridge Ferri.Bridge.Periodic Noether.Cylinder FerriJoint

variable {ι : Type*} {l : Filter ι} {T : ι → ℝ}

/-- All means use the same window lengths. In particular one may take
`ι = ℕ`, `l = atTop` and any sequence of lengths tending to infinity. -/
abbrev Mean (l : Filter ι) (T : ι → ℝ) (f : ℝ → ℝ) (z : ℝ) : Prop :=
  Tendsto (fun i => avg (T i) f) l (𝓝 z)

/-- Pass each fixed pair of test coefficients to the limit before
optimizing. The spatial costs may still be zero at this step. -/
theorem quadratic_limit [l.NeBot] {X Y C P W : ι → ℝ} {x y c p w : ℝ}
    (hQ : ∀ᶠ i in l, Quadratic (X i) (Y i) (C i) (P i) (W i))
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hc : Tendsto C l (𝓝 c)) (hp : Tendsto P l (𝓝 p)) (hw : Tendsto W l (𝓝 w)) :
    Quadratic x y c p w := by
  intro r s
  exact le_of_tendsto_of_tendsto
    ((((hc.const_mul (2*r)).add (hp.const_mul (2*s))).sub (hx.const_mul (r^2))).sub
      (hy.const_mul (s^2))) hw (hQ.mono fun _ hi => hi r s)

variable {L : ℝ} [Fact (0 < L)] {h : ℝ} {D : Periodic.Film L h}
    {F : Density (AddCircle L × ℝ)} {a b : Film.WallPath L h}
    {v x y p q τ d k : ℝ}

/-- The undivided projection inequality in the physical observables.
The second phase has the opposite sign in the antipodal chart. -/
theorem window_quadratic {R : ℝ} (w : Window F D a b R) :
    let X := Dα D.A D.B (avg R (dx a)) (avg R (dx b))
    let Y := Dinv D.A D.B (avg R (dx a)) (avg R (dx b))
    let G := Pnet D.A D.B (avg R (phase D.profile.reference a))
      (avg R (fun t => -phase D.profile.reference b t))
    Quadratic X Y (D.drive-G) G (avg R (fun t => Dα D.A D.B (dt a t) (dt b t))) := by
  have r := w.readings
  have he := w.laws.quadratic
  rw [w.laws.meanD, w.laws.meanI, w.laws.meanP, r.x, r.y, r.p, r.q, r.power,
    FerriJoint.drive_eq] at he
  exact he

section Limits

variable (hw : ∀ R, 0 < R → Window F D a b R) (hT : Tendsto T l atTop)
include hw hT

/-- The weighted dissipation converges by the physical energy balance.
Binding and the vanishing mean drift are required only along the chosen windows. -/
theorem power
    (hE : Tendsto (fun i => (energy F D a b (T i) - energy F D a b 0) / T i) l (𝓝 0))
    (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v) :
    Mean l T (fun t => Dα D.A D.B (dt a t) (dt b t)) (D.drive * v) := by
  have e : D.drive * v = 2*(L*h)*(D.μ₀*D.H)*(D.A.M*v-D.B.M*v) - 0 := by
    unfold Film.drive
    ring
  rw [e]
  refine ((((ha.const_mul D.A.M).sub (hb.const_mul D.B.M)).const_mul
    (2*(L*h)*(D.μ₀*D.H))).sub hE).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  exact (hw (T i) hi).balances.2.symm

/-- The weighted translation pairing has the complementary limit fixed
by the two observed phases and the Zeeman drive. -/
theorem force
    (hp : Mean l T (phase D.profile.reference a) p)
    (hq : Mean l T (fun t => -phase D.profile.reference b t) q) :
    Mean l T (fun t => Dα D.A D.B (-⟪a.g t 0,a.p t⟫) (-⟪b.g t 0,b.p t⟫))
      (D.drive - Pnet D.A D.B p q) := by
  refine (((hp.const_mul D.A.s).add (hq.const_mul D.B.s)).const_sub D.drive).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  exact sub_eq_iff_eq_add'.mpr (hw (T i) hi).balances.1.symm

/-- Theorem 1.5(a) along a common diverging family of windows. The
positive drive rules out vanishing costs by testing the limiting quadratic.
No dissipation limit or lower bound for either cost is an input. -/
theorem long_time [l.NeBot] (hf : 0 < D.drive)
    (hE : Tendsto (fun i => (energy F D a b (T i) - energy F D a b 0) / T i) l (𝓝 0))
    (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v)
    (hx : Mean l T (dx a) x) (hy : Mean l T (dx b) y)
    (hp : Mean l T (phase D.profile.reference a) p)
    (hq : Mean l T (fun t => -phase D.profile.reference b t) q) :
    let X := Dα D.A D.B x y
    let Y := Dinv D.A D.B x y
    let G := Pnet D.A D.B p q
    Mean l T (fun t => Dα D.A D.B (dt a t) (dt b t)) (D.drive*v) ∧
      0 < X ∧ 0 < Y ∧ 0 < v ∧ D.drive/v ≤ X+Y ∧
      (D.drive-G)^2/X + G^2/Y ≤ D.drive*v ∧
      D.drive/(X+Y)+(X+Y)/(D.drive*X*Y)*(G-Y/(X+Y)*D.drive)^2 ≤ v := by
  have pos := hT.eventually (eventually_gt_atTop (0 : ℝ))
  have xx : 0 ≤ x := ge_of_tendsto hx (pos.mono fun _ hi =>
    avg_nonneg hi fun t => sq_nonneg ‖a.g t 0‖)
  have yy : 0 ≤ y := ge_of_tendsto hy (pos.mono fun _ hi =>
    avg_nonneg hi fun t => sq_nonneg ‖b.g t 0‖)
  have hX := (hx.const_mul D.A.w).add (hy.const_mul D.B.w)
  have hY := (hx.const_mul D.A.u).add (hy.const_mul D.B.u)
  have hG := (hp.const_mul D.A.s).add (hq.const_mul D.B.s)
  have hW := power hw hT hE ha hb
  have hQ := quadratic_limit (pos.mono fun i hi => window_quadratic (hw (T i) hi))
    hX hY (hG.const_sub D.drive) hG hW
  obtain ⟨hd, hi, he, hm⟩ := Ferri.mobility D.A D.B xx yy hf (P := Pnet D.A D.B p q) hQ
  have hsum := add_pos hd hi
  have hl := le_trans (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hsum.le (mul_pos (mul_pos hf hd) hi).le) (sq_nonneg _))) hm
  have hv := lt_of_lt_of_le (div_pos hf hsum) hl
  refine ⟨hW, hd, hi, hv, ?_, he, hm⟩
  rw [div_le_iff₀ hv, mul_comm]
  exact (div_le_iff₀ hsum).mp hl

/-- Theorem 1.5(b) before separating the terms. Only the two velocities
need have a common limit. At compensation the sum tends to zero. -/
theorem spin_sum (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v) :
    Tendsto (fun i => avg (T i) (axialTorque F D a b) +
      avg (T i) (drag D.profile.reference D.A D.B a b)) l
      (𝓝 (2*(L*h)*(D.A.s-D.B.s)*v)) := by
  rw [show 2*(L*h)*(D.A.s-D.B.s)*v = 2*(L*h)*(D.A.s*v-D.B.s*v) by ring]
  refine (((ha.const_mul D.A.s).sub (hb.const_mul D.B.s)).const_mul (2*(L*h))).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  exact (hw (T i) hi).spin

/-- The mean rotation derivative determines the mean Gilbert drag,
including exact cancellation at angular-momentum compensation. -/
theorem spin_balance (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v)
    (ht : Mean l T (axialTorque F D a b) τ) :
    ∃ d, Mean l T (drag D.profile.reference D.A D.B a b) d ∧
      2*(L*h)*(D.A.s-D.B.s)*v = τ + d ∧ (D.A.s = D.B.s → d = -τ) := by
  refine ⟨2*(L*h)*(D.A.s-D.B.s)*v - τ, ?_, by ring, ?_⟩
  · exact ((spin_sum hw hT ha hb).sub ht).congr'
      (Eventually.of_forall fun _ => add_sub_cancel_left _ _)
  · intro hs
    rw [hs]
    ring

/-- Identification of the measured limits when both are specified. -/
theorem spin [l.NeBot] (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v)
    (ht : Mean l T (axialTorque F D a b) τ)
    (hd : Mean l T (drag D.profile.reference D.A D.B a b) d) :
    2*(L*h)*(D.A.s-D.B.s)*v = τ + d :=
  tendsto_nhds_unique (spin_sum hw hT ha hb) (ht.add hd)

/-- At compensation mean drag cancels the measured mean torque. -/
theorem compensation (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v)
    (hs : D.A.s = D.B.s) (ht : Mean l T (axialTorque F D a b) τ) :
    Mean l T (drag D.profile.reference D.A D.B a b) (-τ) := by
  obtain ⟨d, hd, _, he⟩ := spin_balance hw hT ha hb ht
  rwa [← he hs]

/-- Conversely a measured drag limit gives a torque limit for the
literal simultaneous rotation orbit. No drive condition is needed. -/
theorem torque_limit (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v)
    (hd : Mean l T (drag D.profile.reference D.A D.B a b) d) :
    Mean l T (axialTorque F D a b) (2*(L*h)*(D.A.s-D.B.s)*v - d) :=
  ((spin_sum hw hT ha hb).sub hd).congr'
    (Eventually.of_forall fun _ => add_sub_cancel_right _ _)

/-- Transfer an almost everywhere torque bound through the time integral
and the common filter. Integrability follows from the joint solution. -/
theorem torque_bound [l.NeBot] (ht : Mean l T (axialTorque F D a b) τ)
    (hk : ∀ R, 0 < R → ∀ᵐ t ∂window R, |axialTorque F D a b t| ≤ k) :
    |τ| ≤ k := by
  apply le_of_tendsto ht.abs
  filter_upwards [hT.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  have w := hw (T i) hi
  have hint := w.laws.iτ.congr w.torque_eq
  have hlo := avg_mono hi (integrable_const (-k)) hint
    ((hk (T i) hi).mono fun _ he => (abs_le.mp he).1)
  have hhi := avg_mono hi hint (integrable_const k)
    ((hk (T i) hi).mono fun _ he => (abs_le.mp he).2)
  rw [avg_const hi] at hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- The uncompensated speed ceiling follows from zero mean drag and
a uniform bound on the torque. Its mean convergence is a conclusion. -/
theorem ceiling [l.NeBot] (ha : Mean l T (speed a) v) (hb : Mean l T (speed b) v)
    (hs : D.A.s ≠ D.B.s) (hd : Mean l T (drag D.profile.reference D.A D.B a b) 0)
    (hk : ∀ R, 0 < R → ∀ᵐ t ∂window R, |axialTorque F D a b t| ≤ k) :
    |v| ≤ k/(2*(L*h)*|D.A.s-D.B.s|) := by
  have ht := torque_bound hw hT (torque_limit hw hT ha hb hd) hk
  have hS : 0 < 2*(L*h) := mul_pos two_pos (mul_pos Fact.out D.thickness)
  rw [sub_zero, abs_mul, abs_mul, abs_of_pos hS] at ht
  rw [le_div_iff₀ (mul_pos hS (abs_pos.mpr (sub_ne_zero.mpr hs))), mul_comm]
  exact ht

/-- The signed mean of the four-term canting integral is determined by
the two physical phase limits. The same windows give the decomposition
of the mean net gyrotropy, without separate limits of the four terms. -/
theorem canting (hp : Mean l T (phase D.profile.reference a) p)
    (hq : Mean l T (fun t => -phase D.profile.reference b t) q) :
    Mean l T (remainderIntegral D.profile.reference a b) (p+q) ∧
    Mean l T (fun t => Pnet D.A D.B (phase D.profile.reference a t)
      (-phase D.profile.reference b t))
      ((D.A.s-D.B.s)/2*(p-q) + (D.A.s+D.B.s)/2*(p+q)) := by
  have pos := hT.eventually (eventually_gt_atTop (0 : ℝ))
  constructor
  · apply (hp.add hq).congr'
    filter_upwards [pos] with i hi
    have w := hw (T i) hi
    rw [← w.readings.p, ← w.readings.q, ← avg_add w.laws.ip₁ w.laws.ip₂]
    apply avg_congr
    filter_upwards [w.reduction, w.sobolev] with t hr he
    obtain ⟨g,r⟩ := hr
    obtain ⟨_,_,_,_,h₁,h₂,_⟩ := r.read D.background
    exact (congrArg₂ (· + ·) h₁ h₂).trans he.2.1
  · rw [← gyro_split]
    refine ((hp.const_mul D.A.s).add (hq.const_mul D.B.s)).congr' ?_
    filter_upwards [pos] with i hi
    have w := hw (T i) hi
    change Pnet D.A D.B _ _ = _
    rw [← w.readings.p, ← w.readings.q]
    refine w.laws.meanP.symm.trans (avg_congr ?_)
    filter_upwards [w.reduction] with t hr
    obtain ⟨g,r⟩ := hr
    obtain ⟨_,_,_,_,h₁,h₂,_⟩ := r.read D.background
    exact congrArg₂ (Pnet D.A D.B) h₁ h₂

/-- For identically zero canting even the second phase limit follows
from the first. The mean residual vanishes on the same windows. -/
theorem no_canting (hz : ∀ t, 0 ≤ t → cantField a b t = 0)
    (hp : Mean l T (phase D.profile.reference a) p) :
    Mean l T (fun t => -phase D.profile.reference b t) (-p) ∧
      Mean l T (remainderIntegral D.profile.reference a b) 0 := by
  have hq : Mean l T (fun t => -phase D.profile.reference b t) (-p) := by
    apply hp.neg.congr'
    filter_upwards [hT.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
    have he := (hw (T i) hi).no_canting (fun t ht => hz t ht.1)
    have e := avg_congr (he.mono fun _ hh => sub_eq_zero.mp hh)
    rw [e]
    unfold avg
    rw [integral_neg, neg_div]
  exact ⟨hq, by simpa only [add_neg_cancel] using (canting hw hT hp hq).1⟩

end Limits

/-- Setting the extra joint term to zero retains the two layer potentials,
mixed exchange, antiferromagnetic coupling and the joint stray field. -/
def zeroJoint (S : Type*) [MeasurableSpace S] : Density S where
  Φ := fun _ => 0
  G := fun _ => 0
  meas := measurable_const
  grad_meas := measurable_const
  C := 0
  nonneg := le_rfl
  ends := by simp
  critical := by simp
  taylor := by simp

/-- The separate-layer weak Gilbert data provide every joint window
needed in the common-filter results. -/
theorem separate_window {R : ℝ} (w : D.Window a b R) :
    Window (zeroJoint _) D a b R := by
  refine ⟨w.pos, w.one, w.two, ?_⟩
  filter_upwards [w.llg] with t ht
  intro v z i j hv hz hv' hz'
  simpa [Density.variation, zeroJoint] using (ht v z i j hv hz hv' hz').2.2

theorem separate_energy :
    energy (zeroJoint _) D a b = D.energy a b := by
  funext t
  simp [energy, Density.energy, zeroJoint]

theorem separate_rotatedEnergy :
    rotatedEnergy (zeroJoint _) D a b = spinEnergy D.medium a b := by
  funext t θ
  simp [rotatedEnergy, zeroJoint]

theorem separate_torque :
    axialTorque (zeroJoint _) D a b = D.tau a b := by
  funext t
  rw [axialTorque, separate_rotatedEnergy, Film.tau]

/-- A continuous scalar observable with mean one on a diverging sequence
and no full Cesàro limit. Its primitive is `t * sin t`. -/
theorem sampled_not_full :
    ∃ (f : ℝ → ℝ) (U : ℕ → ℝ), Continuous f ∧ Tendsto U atTop atTop ∧
      Mean atTop U f 1 ∧ ¬ ∃ z, Cesaro f z := by
  let f (t : ℝ) := Real.sin t + t * Real.cos t
  let U (θ : ℝ) (n : ℕ) := θ + n * (2 * Real.pi)
  have hc : Continuous f := by unfold f; fun_prop
  have hU (θ : ℝ) : Tendsto (U θ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (mul_pos two_pos Real.pi_pos))
  have he (R : ℝ) (hr : 0 < R) : avg R f = Real.sin R := by
    have hd (t : ℝ) (_ : t ∈ Set.Icc 0 R) :
        HasDerivAt (fun s => s * Real.sin s) (f t) t := by
      simpa only [f, id, one_mul] using! (hasDerivAt_id t).mul (Real.hasDerivAt_sin t)
    have hi : Integrable f (window R) :=
      (hc.integrableOn_Icc (a := 0) (b := R)).mono_set Set.Ioc_subset_Icc_self
    rw [avg, integral_chain hr hd hi, zero_mul, sub_zero, mul_div_cancel_left₀ _ hr.ne']
  have hm (θ : ℝ) : Mean atTop (U θ) f (Real.sin θ) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(hU θ).eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    exact ((he (U θ n) hn).trans (Real.sin_add_nat_mul_two_pi θ n)).symm
  refine ⟨f, U (Real.pi/2), hc, hU _, by simpa only [Real.sin_pi_div_two] using hm (Real.pi/2), ?_⟩
  rintro ⟨z, hz⟩
  have eq (θ : ℝ) := tendsto_nhds_unique (hz.comp (hU θ)) (hm θ)
  have hf := (eq 0).symm.trans (eq (Real.pi/2))
  simp only [Real.sin_zero, Real.sin_pi_div_two, zero_ne_one] at hf


end MicromagneticDynamicsLaw.FerriSequence
