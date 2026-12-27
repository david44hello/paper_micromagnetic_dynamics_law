-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMISurface
public import MicromagneticDynamicsLaw.GreenDomainScalar
public import MicromagneticDynamicsLaw.GreenDomainStrip
public import MicromagneticDynamicsLaw.GreenDomainExample

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.GreenDomain

open MeasureTheory Filter Set DMI
open scoped Topology RealInnerProductSpace

/-- Geometry and the external scalar theorem. The normal in that theorem
uses the very same frontier and area measure as the conclusion. -/
structure Boundary (Ω : Set Vec) (n : Vec → Vec) : Prop where
  isOpen : IsOpen Ω
  measurable : AEStronglyMeasurable n (surface Ω)
  unit : ∀ᵐ p ∂surface Ω, ‖n p‖ = 1
  green : ScalarGaussGreen Ω n

/-- The spin components have the indicated ACL derivatives. No global L¹
condition is placed on the axial component of a wall. -/
structure Wall (Ω : Set Vec) (m : Vec → Vec) (g : Vec → Grad) : Prop where
  measurable : AEStronglyMeasurable m (body Ω)
  unit : ∀ᵐ p ∂body Ω, ‖m p‖ = 1
  gradient : ∀ i, Integrable (fun p => g p i) (body Ω)
  partials : ∀ k, Partials Ω (fun p => m p k) (fun p i => g p i k)

/-- Componentwise interior mean traces on the actual boundary. -/
def SpinTrace (Ω : Set Vec) (m tr : Vec → Vec) : Prop :=
  ∀ k, ∀ᵐ p ∂surface Ω, TraceAt Ω (fun x => m x k) p (tr p k)

variable {Ω : Set Vec} {m tr n : Vec → Vec} {g : Vec → Grad}

theorem Boundary.apply {u s : Vec → ℝ} {d : Vec → Fin 3 → ℝ}
    (hB : Boundary Ω n) (hu : Integrable u (body Ω))
    (hd : ∀ i, Integrable (fun p => d p i) (body Ω)) (hp : Partials Ω u d)
    (ht : ∀ᵐ p ∂surface Ω, TraceAt Ω u p (s p)) :
    Integrable s (surface Ω) ∧ ∀ i,
      Integrable (fun p => s p * n p i) (surface Ω) ∧
      (∫ p, d p i ∂body Ω) = ∫ p, s p * n p i ∂surface Ω := by
  obtain ⟨t, hi, htr, hG⟩ := hB.green u d hu hd hp
  have he : t =ᵐ[surface Ω] s := by
    filter_upwards [htr, ht, ae_restrict_mem isClosed_frontier.measurableSet] with p ha hb h
    exact ha.unique hB.isOpen h (fun _ _ => hu.integrableOn) hb
  refine ⟨hi.congr he, fun i => ⟨?_, (hG i).trans (integral_congr_ae ?_)⟩⟩
  · refine (hi.congr he).mul_bdd (c := 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hB.measurable) ?_
    filter_upwards [hB.unit] with p h
    exact (PiLp.norm_apply_le (n p) i).trans_eq h
  · filter_upwards [he] with p h
    rw [h]

theorem Wall.component_bound (h : Wall Ω m g) (k : Fin 3) :
    ∀ᵐ p ∂body Ω, |m p k| ≤ 1 := by
  filter_upwards [h.unit] with p hp
  exact (PiLp.norm_apply_le (m p) k).trans_eq hp

theorem Wall.local_integrable (h : Wall Ω m g) (k : Fin 3) :
    BallL1 Ω (fun p => m p k) := by
  intro p r
  exact (integrableOn_const (C := (1 : ℝ)) measure_ball_ne_top).mono'
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_aestronglyMeasurable
      h.measurable).restrict (ae_restrict_of_ae (h.component_bound k))

theorem SpinTrace.unique (hΩ : IsOpen Ω) (h : Wall Ω m g)
    {s : Vec → Vec} (ht : SpinTrace Ω m tr) (hs : SpinTrace Ω m s) :
    tr =ᵐ[surface Ω] s := by
  have hk (k : Fin 3) : ∀ᵐ p ∂surface Ω, tr p k = s p k := by
    filter_upwards [ht k, hs k, ae_restrict_mem isClosed_frontier.measurableSet] with p ha hb hp
    exact ha.unique hΩ hp (h.local_integrable k) hb
  filter_upwards [ae_all_iff.mpr hk] with p hp
  ext k
  exact hp k

theorem Wall.products (h : Wall Ω m g) : Products (body Ω) m g :=
  products_of_unit h.measurable h.unit h.gradient

/-- All three partial derivatives of each scalar product are identified
before applying the external divergence theorem. -/
theorem Wall.flux_partials (h : Wall Ω m g) (j : Fin 3) :
    Partials Ω (fun p => m p 2 * m p j) (fun p i => flux i j (m p) (g p)) :=
  (h.partials 2).mul (h.partials j)

theorem Wall.flux_trace (h : Wall Ω m g) (ht : SpinTrace Ω m tr) (j : Fin 3) :
    ∀ᵐ p ∂surface Ω, TraceAt Ω (fun x => m x 2 * m x j) p (tr p 2 * tr p j) := by
  filter_upwards [ht 2, ht j] with p hz hj
  exact hz.mul (h.local_integrable 2) (h.local_integrable j) (h.component_bound 2) hj

/-- The scalar theorem supplies the global trace bound for the product,
including on infinite cylinders. The product trace is identified by
uniqueness, not supplied by a boundary pairing. -/
theorem Wall.flux_green (h : Wall Ω m g) (hB : Boundary Ω n)
    (ht : SpinTrace Ω m tr) (j : Fin 3) (hj : Integrable (fun p => m p j) (body Ω)) :
    Integrable (fun p => tr p 2 * tr p j) (surface Ω) ∧ ∀ i,
      Integrable (fun p => tr p 2 * tr p j * n p i) (surface Ω) ∧
      face (body Ω) m g i j = ∫ p, tr p 2 * tr p j * n p i ∂surface Ω := by
  have hi := hj.bdd_mul (c := 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_aestronglyMeasurable
      h.measurable) (h.component_bound 2)
  exact hB.apply hi (fun i => h.products.flux_int i j) (h.flux_partials j) (h.flux_trace ht j)

/-- Finite L¹ transverse mass is enough even though m_z itself need not be
integrable. Both in-plane normal components are retained. -/
theorem planarGreen (hB : Boundary Ω n) (h : Wall Ω m g) (ht : SpinTrace Ω m tr)
    (hm : ∀ j, j = 0 ∨ j = 1 → Integrable (fun p => m p j) (body Ω)) :
    PlanarGreen (body Ω) m g (surface Ω) tr n :=
  fun i j _ hj => (h.flux_green hB ht j (hm j hj)).2 i

/-- Theorem 1.2(d) for a cylinder without x-normal faces. The spin trace is
specified by interior means and the only divergence input is scalar. -/
theorem surface_deriv (hB : Boundary Ω n) (h : Wall Ω m g) (ht : SpinTrace Ω m tr)
    (hm : ∀ j, j = 0 ∨ j = 1 → Integrable (fun p => m p j) (body Ω))
    (hn : ∀ᵐ p ∂surface Ω, n p 0 = 0) (Di Db : ℝ) :
    HasDerivAt (energy (body Ω) Di Db m g)
      (-2 * Di * (∫ p, across (m p) (g p) ∂body Ω) +
        Di * (∫ p, tr p 2 * tr p 0 * n p 1 ∂surface Ω) +
       (-2 * Db * (∫ p, along (m p) (g p) ∂body Ω) +
        Db * (∫ p, tr p 2 * tr p 1 * n p 1 ∂surface Ω))) 0 :=
  DMI.surface_deriv h.products (planarGreen hB h ht hm) hn Di Db

/-- Classical coordinate derivative used for the smooth reference only. -/
def partialsOf (u : Vec → ℝ) (p : Vec) (i : Fin 3) :=
  fderiv ℝ u p (EuclideanSpace.single i (1 : ℝ))

theorem partialsOf_spec {u : Vec → ℝ} (hu : ContDiff ℝ 1 u) :
    Partials Ω u (partialsOf u) := by
  intro i
  filter_upwards with p
  have hline : ContDiff ℝ 1 (line p i) := by unfold line; fun_prop
  refine ⟨u ∘ line p i, fun a b _ =>
    (hu.comp hline).contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards with t _
  have hd : HasDerivAt (line p i) (EuclideanSpace.single i (1 : ℝ)) t := by
    unfold line
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add p)
  exact ⟨rfl, ((hu.differentiable one_ne_zero) (line p i t)).hasFDerivAt.comp_hasDerivAt t hd⟩

/-- Reconstruct a component's mean trace from the scalar trace of its
integrable excess and an ordinary continuous reference. -/
theorem Wall.trace_component (h : Wall Ω m g) (hB : Boundary Ω n)
    (k : Fin 3) {u : Vec → ℝ} (hu : ContDiff ℝ 1 u)
    (hd : ∀ i, Integrable (fun p => partialsOf u p i) (body Ω))
    (he : Integrable (fun p => m p k - u p) (body Ω)) :
    ∃ s : Vec → ℝ, (∀ᵐ p ∂surface Ω, TraceAt Ω (fun x => m x k) p (s p)) ∧
      Integrable (fun p => s p - u p) (surface Ω) := by
  have hi (i : Fin 3) : Integrable (fun p => g p i k - partialsOf u p i) (body Ω) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (h.gradient i)).sub (hd i)
  obtain ⟨s, hs, ht, _⟩ := hB.green _ _ he hi ((h.partials k).sub (partialsOf_spec hu))
  refine ⟨fun p => s p + u p, ?_, by simpa using hs⟩
  filter_upwards [ht] with p hp
  simpa only [sub_add_cancel] using hp.add_continuous (fun _ _ => he.integrableOn) hu.continuous

/-- A continuously differentiable reference constant outside a bounded x
interval. Its interior profile need not have a fixed azimuth. -/
structure Reference (R : Vec → Vec) (L : ℝ) : Prop where
  regular : ContDiff ℝ 1 R
  left : ∀ p : Vec, p 0 < -L → R p = DMI.z
  right : ∀ p : Vec, L < p 0 → R p = -DMI.z

variable {R : Vec → Vec} {L : ℝ}

def slab (L : ℝ) : Set Vec := {p | |p 0| ≤ L}

theorem Reference.regular_comp (hr : Reference R L) (k : Fin 3) :
    ContDiff ℝ 1 (fun p => R p k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hr.regular

theorem Reference.constant_off (hr : Reference R L) {p : Vec} (hp : p ∉ slab L) :
    (R =ᶠ[𝓝 p] fun _ => DMI.z) ∨ (R =ᶠ[𝓝 p] fun _ => -DMI.z) := by
  have h : Continuous (fun q : Vec => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  change ¬ |p 0| ≤ L at hp
  rcases lt_abs.mp (lt_of_not_ge hp) with hpos | hneg
  · right
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hpos)] with q hq
    exact hr.right q hq
  · left
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds (lt_neg.mp hneg))] with q hq
    exact hr.left q hq

theorem integrable_on_slab {u : Vec → ℝ} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded (Ω ∩ slab L))
    (hu : Continuous u) (hz : ∀ p, p ∉ slab L → u p = 0) : Integrable u (body Ω) := by
  have hi : IntegrableOn u (closure (Ω ∩ slab L)) (body Ω) :=
    hu.continuousOn.integrableOn_compact hb.isCompact_closure
  apply hi.integrable_of_ae_notMem_eq_zero
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with p hp h
  exact hz p (fun hs => h (subset_closure ⟨hp,hs⟩))

theorem Reference.gradient (hr : Reference R L) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded (Ω ∩ slab L)) (k i : Fin 3) :
    Integrable (fun p => partialsOf (fun x => R x k) p i) (body Ω) := by
  refine integrable_on_slab hΩ hb
    (((hr.regular_comp k).continuous_fderiv one_ne_zero).clm_apply continuous_const) ?_
  intro p hp
  obtain ⟨c, hc⟩ : ∃ c : Vec, R =ᶠ[𝓝 p] fun _ => c := by
    rcases hr.constant_off hp with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have he : (fun x => R x k) =ᶠ[𝓝 p] fun _ => c k := by
    filter_upwards [hc] with x hx
    rw [hx]
  rw [partialsOf, he.fderiv_eq, fderiv_const_apply]
  rfl

theorem Reference.transverse (hr : Reference R L) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded (Ω ∩ slab L)) (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    Integrable (fun p => R p j) (body Ω) := by
  refine integrable_on_slab hΩ hb (hr.regular_comp j).continuous ?_
  intro p hp
  rcases hr.constant_off hp with h | h <;> rcases hj with rfl | rfl <;>
    simp [h.eq_of_nhds, DMI.z]

/-- On a body of bounded cross section, the L¹ excess supplies both the
transverse L¹ hypothesis and the spin trace. This construction also
identifies the integrable boundary excess. -/
theorem Wall.trace_of_excess (h : Wall Ω m g) (hB : Boundary Ω n)
    (hr : Reference R L) (hb : Bornology.IsBounded (Ω ∩ slab L))
    (he : Integrable (fun p => m p - R p) (body Ω)) :
    (∀ j, j = 0 ∨ j = 1 → Integrable (fun p => m p j) (body Ω)) ∧
    ∃ s : Vec → Vec, SpinTrace Ω m s ∧
      ∀ k, Integrable (fun p => s p k - R p k) (surface Ω) := by
  have hi (k : Fin 3) : Integrable (fun p => m p k - R p k) (body Ω) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp he
  constructor
  · intro j hj
    simpa only [sub_add_cancel] using (hi j).fun_add (hr.transverse hB.isOpen hb j hj)
  · choose s ht hs using fun k =>
      h.trace_component hB k (hr.regular_comp k) (hr.gradient hB.isOpen hb k) (hi k)
    exact ⟨fun p => WithLp.toLp 2 (fun k => s k p), ht, hs⟩

/-- A sphere-valued interior spin has a sphere-valued mean trace. This
uses trace multiplication on the three squares and uniqueness at the
boundary, without requiring any global L¹ bound on the axial square. -/
theorem SpinTrace.unit (ht : SpinTrace Ω m tr) (hΩ : IsOpen Ω) (h : Wall Ω m g) :
    ∀ᵐ p ∂surface Ω, ‖tr p‖ = 1 := by
  have hi (k : Fin 3) : BallL1 Ω (fun x => m x k * m x k) := fun q r =>
    (h.local_integrable k q r).bdd_mul (c := 1)
      (h.local_integrable k q r).aestronglyMeasurable (ae_restrict_of_ae (h.component_bound k))
  have he : (fun x => m x 0 * m x 0 + m x 1 * m x 1 + m x 2 * m x 2) =ᵐ[body Ω]
      fun _ => (1 : ℝ) := by
    filter_upwards [h.unit] with x hx
    rw [← DMI.dot, real_inner_self_eq_norm_sq, hx, one_pow]
  filter_upwards [ae_all_iff.mpr ht, ae_restrict_mem isClosed_frontier.measurableSet] with p hp hpΩ
  have hs (k : Fin 3) := (hp k).mul (h.local_integrable k) (h.local_integrable k)
    (h.component_bound k) (hp k)
  have ht' := (((hs 0).add (hs 1) (hi 0) (hi 1)).add (hs 2)
    (fun q r => (hi 0 q r).add (hi 1 q r)) (hi 2)).congr he
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, DMI.dot, one_pow]
  exact ht'.unique hΩ hpΩ (ballL1_continuous Ω continuous_const)
    (trace_continuous Ω continuous_const p)

theorem rotate_continuous (t : ℝ) : Continuous (DMI.rotate t) := by
  suffices h : Continuous (fun x => WithLp.ofLp (DMI.rotate t x)) from
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp [DMI.rotate] <;> fun_prop

/-- The rotated columns in the energy are genuine derivatives along the
spin rotation, with the spatial coordinate frame held fixed. -/
theorem Wall.rotated (h : Wall Ω m g) (t : ℝ) :
    Wall Ω (fun p => DMI.rotate t (m p)) (fun p i => DMI.rotate t (g p i)) := by
  refine ⟨(rotate_continuous t).comp_aestronglyMeasurable h.measurable, ?_, ?_, ?_⟩
  · filter_upwards [h.unit] with p hp
    rw [rotate_norm, hp]
  · intro i
    apply (h.gradient i).norm.mono'
      ((rotate_continuous t).comp_aestronglyMeasurable (h.gradient i).aestronglyMeasurable)
    exact Eventually.of_forall fun p => (rotate_norm t (g p i)).le
  · intro k
    fin_cases k
    · simpa [DMI.rotate, sub_eq_add_neg] using
        (h.partials 0).linear (h.partials 1) (Real.cos t) (-Real.sin t)
    · exact (h.partials 0).linear (h.partials 1) (Real.sin t) (Real.cos t)
    · exact h.partials 2

/-- Taking an interior trace commutes with the same spin rotation. -/
theorem SpinTrace.rotated (ht : SpinTrace Ω m tr) (h : Wall Ω m g) (t : ℝ) :
    SpinTrace Ω (fun p => DMI.rotate t (m p)) (fun p => DMI.rotate t (tr p)) := by
  intro k
  filter_upwards [ht 0, ht 1, ht 2] with p hx hy hz
  have hl := hx.linear hy (h.local_integrable 0) (h.local_integrable 1)
  fin_cases k
  · simpa [DMI.rotate, sub_eq_add_neg] using hl (Real.cos t) (-Real.sin t)
  · exact hl (Real.sin t) (Real.cos t)
  · exact hz

/-- A Euclidean cylinder over the transverse yz section. -/
def cylinder (S : Set (ℝ × ℝ)) : Set Vec := {p | (p 1, p 2) ∈ S}

/-- Lift of the cross-sectional outward normal to the side wall. -/
def sideNormal (N : ℝ × ℝ → ℝ × ℝ) (p : Vec) : Vec :=
  !₂[0, (N (p 1, p 2)).1, (N (p 1, p 2)).2]

theorem cylinder_bounded_slab {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S) (L : ℝ) :
    Bornology.IsBounded (cylinder S ∩ slab L) := by
  obtain ⟨B,hB⟩ := hS.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (L^2 + B^2 + B^2), ?_⟩
  rintro p ⟨hp, hx⟩
  change |p 0| ≤ L at hx
  have ht := hB (p 1, p 2) hp
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at ht
  rw [← Real.sqrt_sq (norm_nonneg p)]
  apply Real.sqrt_le_sqrt
  rw [← real_inner_self_eq_norm_sq, DMI.dot]
  nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2,
    sq_le_sq' (abs_le.mp ht.1).1 (abs_le.mp ht.1).2,
    sq_le_sq' (abs_le.mp ht.2).1 (abs_le.mp ht.2).2]

/-- Theorem 1.2(d), both surface terms on one and the same spin trace.
The geometry supplies the scalar Lipschitz trace and Gauss–Green theorem
with the lifted normal. The only tail data are an integrable excess from
a C¹ reference and integrable spatial derivatives. -/
theorem cylinder_deriv {S : Set (ℝ × ℝ)} {N : ℝ × ℝ → ℝ × ℝ}
    (hS : Bornology.IsBounded S) (hB : Boundary (cylinder S) (sideNormal N))
    (h : Wall (cylinder S) m g) (hr : Reference R L)
    (he : Integrable (fun p => m p - R p) (body (cylinder S))) :
    let μ := body (cylinder S)
    let σ := surface (cylinder S)
    ∃ s : Vec → Vec, SpinTrace (cylinder S) m s ∧
      (∀ᵐ p ∂σ, ‖s p‖ = 1) ∧
      (∀ k, Integrable (fun p => s p k - R p k) σ) ∧
      PlanarGreen μ m g σ s (sideNormal N) ∧
      ∀ Di Db : ℝ, (∀ t, Integrable (fun p => rotated Di Db t (m p) (g p)) μ) ∧
      HasDerivAt (energy μ Di Db m g)
        (-2 * Di * (∫ p, across (m p) (g p) ∂μ) +
          Di * (∫ p, s p 2 * s p 0 * (N (p 1,p 2)).1 ∂σ) +
         (-2 * Db * (∫ p, along (m p) (g p) ∂μ) +
          Db * (∫ p, s p 2 * s p 1 * (N (p 1,p 2)).1 ∂σ))) 0 := by
  obtain ⟨hm, s, ht, hs⟩ := h.trace_of_excess hB hr (cylinder_bounded_slab hS L) he
  refine ⟨s, ht, ht.unit hB.isOpen h, hs, planarGreen hB h ht hm, fun Di Db => ⟨h.products.integrable Di Db, ?_⟩⟩
  exact surface_deriv hB h ht hm (Eventually.of_forall fun _ => rfl) Di Db

/-- The separate interfacial and bulk torques, on a prescribed mean trace. -/
theorem surface_torques (hB : Boundary Ω n) (h : Wall Ω m g)
    (ht : SpinTrace Ω m tr) (hr : Reference R L)
    (hb : Bornology.IsBounded (Ω ∩ slab L))
    (he : Integrable (fun p => m p - R p) (body Ω))
    (hn : ∀ᵐ p ∂surface Ω, n p 0 = 0) (Di Db : ℝ) :
    HasDerivAt (energy (body Ω) Di 0 m g)
      (-2 * Di * (∫ p, across (m p) (g p) ∂body Ω) +
        Di * (∫ p, tr p 2 * tr p 0 * n p 1 ∂surface Ω)) 0 ∧
    HasDerivAt (energy (body Ω) 0 Db m g)
      (-2 * Db * (∫ p, along (m p) (g p) ∂body Ω) +
        Db * (∫ p, tr p 2 * tr p 1 * n p 1 ∂surface Ω)) 0 := by
  have hm := (h.trace_of_excess hB hr hb he).1
  constructor
  · simpa using surface_deriv hB h ht hm hn Di 0
  · simpa using surface_deriv hB h ht hm hn 0 Db

section Profile

open DMI.Strip

/-- The reference used for the two geometries may be a C¹ function of x
alone, constant at the oriented poles off a finite interval. -/
structure Profile (r : ℝ → Vec) (L : ℝ) : Prop where
  regular : ContDiff ℝ 1 r
  left : ∀ x, x ≤ -L → r x = DMI.z
  right : ∀ x, L ≤ x → r x = -DMI.z

variable {r : ℝ → Vec}

theorem Profile.reference (hr : Profile r L) : Reference (fun p => r (p 0)) L where
  regular := hr.regular.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  left p hp := hr.left (p 0) hp.le
  right p hp := hr.right (p 0) hp.le

theorem Profile.ends (hr : Profile r L) :
    Tendsto (fun x => r x 2) atBot (𝓝 1) ∧ Tendsto (fun x => r x 2) atTop (𝓝 (-1)) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-L)] with x hx
    simp [hr.left x hx, DMI.z]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop L] with x hx
    simp [hr.right x hx, DMI.z]

theorem Profile.transverse (hr : Profile r L) (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    Integrable (fun x => r x j) := by
  have hc : Continuous (fun x => r x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hr.regular.continuous
  apply (hc.integrableOn_Icc (a := -L) (b := L)).integrable_of_forall_notMem_eq_zero
  intro x hx
  rcases lt_or_ge x (-L) with h | h
  · rw [hr.left x h.le]
    rcases hj with rfl | rfl <;> simp [DMI.z]
  · rw [hr.right x (le_of_not_ge fun h' => hx ⟨h,h'⟩)]
    rcases hj with rfl | rfl <;> simp [DMI.z]

/-- The two signed lateral integrals for an oriented strip, using only
the integrable excess from a profile, unit length, integrable gradient
columns, and absolutely continuous x and y representatives. The third
column is only used in the rotation-invariant twist. -/
theorem strip_of_profile {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {a b : ℝ} {u : (Z × ℝ) × ℝ → Vec} {d : (Z × ℝ) × ℝ → Grad}
    (hab : a < b) (hr : Profile r L)
    (he : Integrable (fun p => u p - r p.1.2) (vol ν a b))
    (hu : ∀ᵐ p ∂vol ν a b, ‖u p‖ = 1)
    (hg : ∀ i, Integrable (fun p => d p i) (vol ν a b))
    (hx : Lines ν a b u d) (hy : Lateral ν a b u d) (Di Db : ℝ) :
    (∀ j, j = 0 ∨ j = 1 →
      Integrable (plane u a j) (ν.prod volume) ∧ Integrable (plane u b j) (ν.prod volume)) ∧
    HasDerivAt (energy (vol ν a b) Di Db u d)
      (-2 * Di * (∫ p, across (u p) (d p) ∂vol ν a b) +
        Di * lateralIntegral ν u a b 0 +
       (-2 * Db * (∫ p, along (u p) (d p) ∂vol ν a b) +
        Db * lateralIntegral ν u a b 1)) 0 := by
  have hm : Measurable (fun p : (Z × ℝ) × ℝ => r p.1.2) :=
    hr.regular.continuous.measurable.comp (measurable_snd.comp measurable_fst)
  have hu' : AEStronglyMeasurable u (vol ν a b) := by
    refine (he.aestronglyMeasurable.add hm.aestronglyMeasurable).congr ?_
    filter_upwards with p
    simp
  exact strip_faces_of_excess hab hr.ends.1 hr.ends.2 hr.transverse he hu' hu hg hx hy Di Db

end Profile

end MicromagneticDynamicsLaw.GreenDomain
