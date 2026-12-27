-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Dynamics
public import MicromagneticDynamicsLaw.Planar
public import MicromagneticDynamicsLaw.Skyrmion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

namespace Bridge
open Skyrmion

/-! ## Genuine space-time derivatives as tangent fields -/

section

/-- The derivative field at one time, before passing to L² classes. -/
def partialField (m : Event → Vec) (t : ℝ) (v : Event) (p : Space) : Vec := D v m (t,p)

/-- A global smooth motion on the slab or a doubly periodic lift. On the open plane
only the derivative energies and the first moment are required for the kinematics. -/
structure Film where
  m : Event → Vec
  h : ℝ
  S : Set Space
  smooth : ∀ r : ℝ, 0 < r → SmoothSlab m h 0 r
  domain : (S = slab h ∧ ∀ r : ℝ, 0 < r → FiniteEnergy m h 0 r ∧
      ∀ t ∈ Icc 0 r, MemLp (partialField m t T) 2 (volume.restrict S)) ∨
    ∃ B : Box, S = B.cell h ∧ PeriodicCell m B

def clock (t : ℝ) := max t 0
theorem clock_eq {t : ℝ} (ht : 0 ≤ t) : clock t = t := max_eq_left ht

theorem continuous_partial {m : Event → Vec} {p : Event}
    (hm : ContDiffAt ℝ 2 m p) (v : Event) : ContinuousAt (D v m) p :=
  ((hm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt

theorem square_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {K : Set E} (hk : IsCompact K) {f : E → Vec} (hf : ContinuousOn f K) :
    MemLp f 2 (volume.restrict K) := by
  rw [memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable hk.measurableSet)]
  exact (hf.norm.pow 2).integrableOn_compact hk

namespace Film

variable (F : Film)

abbrev μ := volume.restrict F.S
def Q := number F.m F.μ F.h 0
def M := dipole F.m F.μ

theorem hh : 0 < F.h := (F.smooth 1 one_pos).thickness

theorem measurable : MeasurableSet F.S := by
  rcases F.domain with ⟨e,_⟩|⟨B,e,_⟩
  · exact e.symm ▸ slab_measurable F.h
  · exact e.symm ▸ (B.compact F.h).measurableSet

theorem sub : F.S ⊆ slab F.h := by
  rcases F.domain with ⟨e,_⟩|⟨B,e,_⟩
  · exact e.subset
  · exact e.subset.trans (B.subset_slab _)

theorem regular {t : ℝ} (ht : 0 ≤ t) {p : Space} (hp : p ∈ slab F.h) :
    ContDiffAt ℝ 2 F.m (t,p) :=
  (F.smooth (t+1) (by linarith)).smooth _ ⟨⟨ht,by linarith⟩,hp⟩

theorem unit {t : ℝ} (ht : 0 ≤ t) {p : Space} (hp : p ∈ slab F.h) :
    ‖F.m (t,p)‖ = 1 :=
  (F.smooth (t+1) (by linarith)).unit _ ⟨⟨ht,by linarith⟩,hp⟩

theorem tangent {t : ℝ} (ht : 0 ≤ t) {p : Space} (hp : p ∈ slab F.h) (v : Event) :
    ⟪F.m (t,p), D v F.m (t,p)⟫ = 0 := by
  have H := F.smooth (t+1) (by linarith)
  obtain ⟨u,he⟩ := H.extension
  have h : (t,p) ∈ cylinder F.h 0 (t+1) := ⟨⟨ht,by linarith⟩,hp⟩
  rw [← H.agree_D he v h, ← he h]
  exact tangent_D (u.smooth.differentiable (by norm_num)) u.unit _ _

theorem charge {t : ℝ} (ht : 0 ≤ t) : number F.m F.μ F.h t = F.Q := by
  have H := F.smooth (t+1) (by linarith)
  have h : t ∈ Icc 0 (t+1) := ⟨ht, by linarith⟩
  unfold Q μ
  rcases F.domain with ⟨e,hf⟩|⟨B,e,P⟩
  · rw [e]; exact H.conserved (hf _ H.times).1 h
  · rw [e]; exact H.periodic_conserved P h

theorem mem {t : ℝ} (ht : 0 ≤ t) {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    MemLp (partialField F.m t v) 2 F.μ := by
  unfold μ
  rcases F.domain with ⟨e,hf⟩|⟨B,e,_⟩
  · obtain ⟨A,hT⟩ := hf (t+1) (by linarith)
    have h : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · rw [e]; exact A.sliceX _ h
    · rw [e]; exact A.sliceY _ h
    · exact hT _ h
  · rw [e]
    apply square_compact (B.compact _)
    intro p hp
    exact ((continuous_partial (F.regular ht (B.subset_slab _ hp)) v).comp
      (show ContinuousAt (fun p => (t,p)) p by fun_prop)).continuousWithinAt

theorem spaceTime {r : ℝ} (hr : 0 < r) {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    MemLp (D v F.m) 2 ((volume.restrict (Icc 0 r)).prod F.μ) := by
  unfold μ
  rcases F.domain with ⟨e,hf⟩|⟨B,e,_⟩
  · rw [e]
    have H := (hf r hr).1
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · exact H.dx
    · exact H.dy
    · exact H.dt
  · rw [e, Measure.prod_restrict]
    apply square_compact (isCompact_Icc.prod (B.compact _))
    exact fun _ hp => (continuous_partial
      (F.regular hp.1.1 (B.subset_slab _ hp.2)) v).continuousWithinAt

end Film

namespace Film
variable (F : Film)

def spin (t : ℝ) : MicromagneticDynamicsLaw.Spin F.μ where
  m p := F.m (clock t,p)
  meas := by
    have hc : ContinuousOn (fun p => F.m (clock t,p)) F.S :=
      fun p hp => ((F.regular (le_max_right t 0) (F.sub hp)).continuousAt.comp
        (show ContinuousAt (fun p => (clock t,p)) p by fun_prop)).continuousWithinAt
    exact hc.aestronglyMeasurable F.measurable
  unit := ae_restrict_of_forall_mem F.measurable fun _ hp =>
    F.unit (le_max_right t 0) (F.sub hp)

def field (t : ℝ) (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) : Field F.μ :=
  (F.mem (le_max_right t 0) hv).toLp (partialField F.m (clock t) v)

theorem coe (t : ℝ) (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) :
    ∀ᵐ p ∂F.μ, F.field t v hv p = D v F.m (clock t,p) :=
  (F.mem (le_max_right t 0) hv).coeFn_toLp

theorem tangent_field (t : ℝ) (v : Event) (hv : v ∈ ({X,Y,T} : Set Event)) :
    (F.spin t).Tangent (F.field t v hv) := by
  filter_upwards [F.coe t v hv, ae_restrict_mem F.measurable] with p he hp
  rw [he]
  exact F.tangent (le_max_right t 0) (F.sub hp) v

abbrev x (t : ℝ) := F.field t X (by simp)
abbrev y (t : ℝ) := F.field t Y (by simp)
abbrev p (t : ℝ) := F.field t T (by simp)

/-- The spatial and temporal data are L² classes of the derivatives of the given map.
Only the tangent variation is still a free argument. -/
def instant (t : ℝ) (g : Field F.μ) : Instant F.μ where
  q := F.spin t
  x := F.x t
  y := F.y t
  p := F.p t
  g := g
  tx := F.tangent_field _ _ _
  ty := F.tangent_field _ _ _

def frame (t : ℝ) := (F.instant t 0).frame
def gram (t : ℝ) := (F.frame t).gram (F.p t)
def averages := Frame.averages F.frame F.p

theorem pairing {t : ℝ} (ht : 0 ≤ t) {v w : Event}
    (hv : v ∈ ({X,Y,T} : Set Event)) (hw : w ∈ ({X,Y,T} : Set Event)) :
    ⟪(F.spin t).turn (F.field t v hv), F.field t w hw⟫ =
      ∫ p, triple (F.m (t,p)) (D v F.m (t,p)) (D w F.m (t,p)) ∂F.μ := by
  rw [MicromagneticDynamicsLaw.Spin.turn_inner]
  apply integral_congr_ae
  filter_upwards [F.coe t v hv, F.coe t w hw] with p e₁ e₂
  rw [e₁,e₂,real_inner_comm]
  simp only [spin, clock_eq ht]
  rfl

theorem gyro_eq {t : ℝ} (ht : 0 ≤ t) : (F.frame t).g = gyro F.Q F.h := by
  rw [← F.charge ht]
  change ⟪(F.spin t).turn (F.x t), F.y t⟫ = _
  unfold x y
  rw [F.pairing ht]
  unfold gyro number area
  rw [integral_const_mul]
  field_simp [F.hh.ne']

theorem P_eq {t : ℝ} (ht : 0 ≤ t) : (F.gram t).P = Ptop F.m F.μ t :=
  Prod.ext (F.pairing ht (v := X) (w := T) (by simp) (by simp))
    (F.pairing ht (v := Y) (w := T) (by simp) (by simp))

theorem flux_eq {t : ℝ} (ht : 0 ≤ t) :
    (F.gram t).P = (-(4 * Real.pi) * (flux F.m F.μ t).2, 4 * Real.pi * (flux F.m F.μ t).1) := by
  rw [F.P_eq ht]
  unfold Ptop flux
  simp_rw [current_y, area, integral_const_mul]
  apply Prod.ext <;> simp only <;> field_simp

theorem velocity_eq {t : ℝ} (ht : 0 ≤ t) (hQ : F.Q ≠ 0) :
    (F.gram t).velocity = velocity F.m F.μ F.h F.Q t := by
  have hg : (F.gram t).g = gyro F.Q F.h := F.gyro_eq ht
  unfold Gram.velocity velocity
  rw [hg, F.flux_eq ht]
  unfold gyro
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp [F.hh.ne',hQ]

end Film

end

/-! ## Measurability and the Hilbert space square bounds -/

section

/-- Measurability of an L²-valued map follows from measurability of all squared distances. -/
theorem measurable_dist_sq {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {f : ℝ → E} (h : ∀ z : E, Measurable (fun t => ‖f t - z‖ ^ 2)) :
    StronglyMeasurable f := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hb : TopologicalSpace.IsTopologicalBasis {s : Set E | ∃ z r, s = Metric.ball z r} := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨z,r,rfl⟩
      exact Metric.isOpen_ball
    · intro z U hz hu
      obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hu z hz
      exact ⟨_, ⟨z,r,rfl⟩,Metric.mem_ball_self hr,hrU⟩
  have hm : @Measurable ℝ E _ (borel E) f := by
    rw [hb.borel_eq_generateFrom]
    apply measurable_generateFrom
    rintro _ ⟨z,r,rfl⟩
    have hd : Measurable (fun t => dist (f t) z) := by
      simpa only [Real.sqrt_sq, norm_nonneg, dist_eq_norm] using (h z).sqrt
    exact measurableSet_lt hd measurable_const
  exact hm.stronglyMeasurable

namespace Film
variable (F : Film)

/-- Borel measurability of genuine time slices as L² classes, also on a noncompact slab. -/
theorem strong {f : Event → Vec} {g : ℝ → Field F.μ}
    (hc : ∀ t, 0 ≤ t → ∀ p ∈ F.S, ContinuousAt f (t,p))
    (he : ∀ t, ∀ᵐ p ∂F.μ, g t p = f (clock t,p)) : StronglyMeasurable g := by
  classical
  let S : Set Event := univ ×ˢ F.S
  let b : Event → Vec := fun p => f (clock p.1,p.2)
  have hb : ContinuousOn b S := by
    intro p hp
    exact ((hc (clock p.1) (le_max_right _ _) p.2 hp.2).comp (f := fun q : Event => (clock q.1,q.2))
      (show ContinuousAt (fun q : Event => (clock q.1,q.2)) p by
        unfold clock; fun_prop)).continuousWithinAt
  let B := S.piecewise b (fun _ => (0 : Vec))
  have hB : Measurable B := hb.measurable_piecewise continuous_const.continuousOn
    (MeasurableSet.univ.prod F.measurable)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Field F.μ) := Lp.SecondCountableTopology
  apply measurable_dist_sq
  intro z
  have eq : (fun t => ‖g t - z‖ ^ 2) =
      (fun t => ∫ p, ‖B (t,p) - z p‖ ^ 2 ∂F.μ) := by
    funext t
    rw [norm_formula]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g t) z, he t, ae_restrict_mem F.measurable] with p hd hg hp
    rw [hd, Pi.sub_apply, hg]
    have h : (t,p) ∈ S := ⟨trivial,hp⟩
    simp [B, h, b]
  rw [eq]
  have hm : StronglyMeasurable (fun p : Event => ‖B p - z p.2‖ ^ 2) :=
    (hB.stronglyMeasurable.sub ((Lp.stronglyMeasurable z).comp_measurable measurable_snd)).norm.pow _
  exact (hm.integral_prod_right' (ν := F.μ)).measurable

theorem field_square {r : ℝ} (hr : 0 < r) {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    MemLp (fun t => F.field t v hv) 2 (volume.restrict (Ioc 0 r)) := by
  have hm := F.strong (f := D v F.m)
    (fun _ ht _ hp => continuous_partial (F.regular ht (F.sub hp)) v) (fun t => F.coe t v hv)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have h := F.spaceTime hr hv
  have hi := ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).integral_prod_left
  apply (hi.mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_formula]
  apply integral_congr_ae
  filter_upwards [F.coe t v hv] with p he
  rw [he,clock_eq ht.1.le]

theorem turn_square {r : ℝ} (hr : 0 < r) {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) :
    MemLp (fun t => (F.spin t).turn (F.field t v hv)) 2 (volume.restrict (Ioc 0 r)) := by
  have he (t : ℝ) : ∀ᵐ p ∂F.μ, (F.spin t).turn (F.field t v hv) p =
      J (F.m (clock t,p)) (D v F.m (clock t,p)) := by
    filter_upwards [(F.spin t).turn_ae (F.field t v hv),F.coe t v hv] with p h e
    rw [h,e]
    rfl
  have hc (t : ℝ) (ht : 0 ≤ t) (p : Space) (hp : p ∈ F.S) :
      ContinuousAt (fun q => J (F.m q) (D v F.m q)) (t,p) := by
    have h0 := F.regular ht (F.sub hp)
    have h1 := h0.continuousAt.prodMk (continuous_partial h0 v)
    exact continuous_J.continuousAt.comp (f := fun q => (F.m q,D v F.m q)) h1
  have hm := F.strong (f := fun p => J (F.m p) (D v F.m p))
    (g := fun t => (F.spin t).turn (F.field t v hv)) hc he
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have h := F.field_square hr hv
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  apply hi.congr
  filter_upwards with t
  exact ((F.spin t).isometry (F.field t v hv) (F.tangent_field t v hv)).symm

theorem square (r : ℝ) (hr : 0 < r) :
    Frame.Square (volume.restrict (Ioc 0 r)) F.frame F.p :=
  ⟨F.field_square hr (v := X) (by simp), F.field_square hr (v := Y) (by simp),
    F.turn_square hr (v := X) (by simp), F.turn_square hr (v := Y) (by simp),
    F.field_square hr (v := T) (by simp)⟩

end Film

end

end Bridge

end MicromagneticDynamicsLaw.Dynamics
