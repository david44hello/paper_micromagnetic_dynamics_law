-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherCoupled
public import MicromagneticDynamicsLaw.NoetherCylinder
public import MicromagneticDynamicsLaw.NoetherDMI
public import MicromagneticDynamicsLaw.NoetherExample
public import MicromagneticDynamicsLaw.NoetherPairing
public import MicromagneticDynamicsLaw.NoetherPeriodic
public import MicromagneticDynamicsLaw.NoetherPoisson
public import MicromagneticDynamicsLaw.NoetherSlab
public import MicromagneticDynamicsLaw.NoetherTime

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Lemma 2.3. A wall is represented by u = m - r and the weak
gradient G of m. The cross section is a measure space, so restricting
an exterior cross section to the slab preserves longitudinal symmetry.
The statements below separate the literal integral, its differentiable
L² representation, and the weak natural boundary pairing.

The slab entry points are Cylinder.periodic_noether and
Cylinder.periodic_time. TestSpace records the properties of smooth
scalar tests used to define weak derivatives and the gradient
projection. Cylinder.PeriodicTests describes the y action on tests.
Profile records the reference field bounds and parity. The exterior
field satisfies the weak divergence equation and its increments belong
to the closed gradient space. Anisotropy takes uniform estimates for
the first derivative on the sphere. Film.WeakRobin is the variational
natural boundary condition. Coupled.noether uses the same translation
argument in the common chart for two oppositely oriented walls. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

namespace Film

variable (F : Film ν K)

/-- The local density before integrating any divergence. -/
def density (u : Field ν) (G : Gradient ν) (p : ℝ × S) : ℝ :=
  F.A.A p.2 * (∑ i, ‖G i p‖^2) + F.Φ.density F.R u p + dmiDensity F.Di F.Db F.R u G p

/-- Internal excess as a single local integral plus excess stray energy. -/
def internal (u : Field ν) (G : Gradient ν) : ℝ :=
  (∫ p, F.density u G p ∂cyl ν) + F.D.stray F.R F.M F.μ₀ u

theorem exchange_int (G : Gradient ν) :
    Integrable (fun p => F.A.A p.2 * (∑ i, ‖G i p‖^2)) (cyl ν) := by
  simp_rw [Finset.mul_sum, ← real_inner_self_eq_norm_sq]
  exact integrable_finsetSum _ (fun i _ => (F.A.integral_weight (G i) (G i)).1)

theorem density_int {u : Field ν} {G : Gradient ν} (hs : OnSphere F.R u)
    (hg : ∀ i, Integrable (G i) (cyl ν)) : Integrable (F.density u G) (cyl ν) :=
  ((F.exchange_int G).add (F.Φ.integrable F.T hs)).add (dmiDensity_int F.T hs hg _ _)

theorem internal_eq {u : Field ν} {G : Gradient ν} (hs : OnSphere F.R u)
    (hg : ∀ i, Integrable (G i) (cyl ν)) {Y : Motion ν}
    (hp : PlanarProducts Y F.R u G) :
    F.internal u G = F.energy u G := by
  unfold internal density energy
  rw [integral_add ((F.exchange_int G).fun_add (F.Φ.integrable F.T hs))
      (dmiDensity_int F.T hs hg _ _), integral_add (F.exchange_int G) (F.Φ.integrable F.T hs),
    ← F.A.energy_eq, dmiDensity_eq F.T hs hg hp]
  rfl

theorem density_move (u : Field ν) (G : Gradient ν) (a : ℝ) :
    ∀ᵐ p ∂cyl ν, F.density (F.R.move a u) (moveGrad a G) p = F.density u G (shift a p) := by
  filter_upwards [F.R.move_ae a u, ae_all_iff.mpr (fun i => translate_ae a (G i))]
    with p h k
  simp only [density, Anisotropy.density, dmiDensity, term, moveGrad, k, h]
  rfl

/-- Direct change of variables for the local integral. -/
theorem local_invariant (u : Field ν) (G : Gradient ν) (a : ℝ) :
    (∫ p, F.density (F.R.move a u) (moveGrad a G) p ∂cyl ν) =
    ∫ p, F.density u G p ∂cyl ν :=
  (integral_congr_ae (F.density_move u G a)).trans (integral_shift ν a _)

variable [CompleteSpace K]

theorem internal_invariant (hc : F.D.Covariant F.R F.M)
    (u : Field ν) (G : Gradient ν) (hu : Integrable u (cyl ν)) (a : ℝ) :
    F.internal (F.R.move a u) (moveGrad a G) = F.internal u G := by
  unfold internal
  rw [F.local_invariant, F.D.stray_invariant _ _ hc _ _ _ hu]

/-- Translation identity from weak gradients. The L² difference
quotient limit and tangency of the longitudinal test are conclusions
of the argument. No boundary trace of A or m is required. -/
theorem weak_noether
    (J : TestSpace ν) (hc : F.D.Covariant F.R F.M)
    (hcont : ∀ w : Field ν, Continuous (fun a => translate ν a w))
    {u : Field ν} {G k : Gradient ν} {force : ℝ × S → Spin}
    (hu : Integrable u (cyl ν)) (hs : OnSphere F.R u)
    (hw : J.WeakGradient (F.R.wall u) G) (hk : H1 J.jets (G 0) k)
    (hr : F.WeakRobin J.jets u G force) :
    (∀ a, F.internal (F.R.move a u) (moveGrad a G) = F.internal u G) ∧
    F.variation u G (G 0) k = 0 ∧ (∫ p, ⟪force p, G 0 p⟫ ∂cyl ν) = 0 := by
  have hd := J.strong_wall F.T hcont hs hw hk
  have ht : Tangent F.R u (G 0) := by
    simpa using tangent_of_deriv hd.value (.of_forall fun a => hs.move a)
  have hz := (F.noether hc u G hu hs hd hk hr).2
  exact ⟨F.internal_invariant hc u G hu, (hr _ _ hk ht).2.trans hz, hz⟩

/-- Chain rule for the literal functional along an H¹ differentiable
path. The planar product rule need only hold near the test time. -/
theorem internal_chain_rule {u : ℝ → Field ν} {g : ℝ → Gradient ν} {v : Field ν}
    {k : Gradient ν} {t : ℝ} {force : ℝ × S → Spin}
    {tests : Set (Scalar ν × (Fin 3 → Scalar ν))} {Y : Motion ν}
    (hd : StrongDerivative u g v k t)
    (hs : ∀ᶠ s in 𝓝 t, OnSphere F.R (u s) ∧ (∀ i, Integrable (g s i) (cyl ν)) ∧
      PlanarProducts Y F.R (u s) (g s))
    (hv : H1 tests v k) (hw : F.WeakRobin tests (u t) (g t) force) :
    HasDerivAt (fun s => F.internal (u s) (g s))
      (∫ p, ⟪force p, v p⟫ ∂cyl ν) t :=
  (F.chain_rule hd (hs.mono fun _ h => h.1) hv hw).congr_of_eventuallyEq
    (hs.mono fun _ h => F.internal_eq h.1 h.2.1 h.2.2)

/-- For the original density, recover absolute continuity and the
integrated chain rule on the closed time interval. The Sobolev product
hypothesis identifies the L² representative at every time. -/
theorem internal_time_balance {a b : ℝ} (hab : a < b)
    {u : ℝ → Field ν} {g : ℝ → Gradient ν} {Y : Motion ν}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b)
    (hs : ∀ t ∈ Set.Icc a b, OnSphere F.R (u t) ∧ (∀ i, Integrable (g t i) (cyl ν)) ∧
      PlanarProducts Y F.R (u t) (g t))
    (v : ℝ → Field ν) (k : ℝ → Gradient ν) (force : ℝ → ℝ × S → Spin)
    (tests : Set (Scalar ν × (Fin 3 → Scalar ν)))
    (h : ∀ᵐ t, t ∈ Set.Ioo a b → StrongDerivative u g (v t) (k t) t ∧
      H1 tests (v t) (k t) ∧ F.WeakRobin tests (u t) (g t) (force t)) :
    AbsolutelyContinuousOnInterval (fun t => F.internal (u t) (g t)) a b ∧
    (∫ t in a..b, ∫ p, ⟪force t p, v t p⟫ ∂cyl ν) =
      F.internal (u b) (g b) - F.internal (u a) (g a) := by
  have he t (ht : t ∈ Set.Icc a b) : F.internal (u t) (g t) = F.energy (u t) (g t) :=
    F.internal_eq (hs t ht).1 (hs t ht).2.1 (hs t ht).2.2
  have h₁ := fun t ht => (hs t ht).1
  constructor
  · apply (F.ac hu hg (by rw [Set.uIcc_of_le hab.le]; exact h₁)).congr
    rw [Set.uIcc_of_le hab.le]
    exact fun t ht => (he t ht).symm
  · rw [he b (Set.right_mem_Icc.mpr hab.le), he a (Set.left_mem_Icc.mpr hab.le)]
    exact F.time_balance hab hu hg h₁ v k force tests h

end Film

/-- Lemma 2.3 with exterior space L²(ℝ × S), film ℝ × B.region,
and the orthogonal projection onto the closed span of test gradients.
J and X are the interior and exterior test families, respectively.
The analytic inputs are the weak exterior Poisson difference problem,
the reference bounds and parity, the smooth sphere estimates, and
the directional W¹,¹ product rule for the two planar fluxes. -/
theorem lemma2_3 (B : Slab ν) (J : TestSpace B.inside) (X : TestSpace ν)
    (F : Film B.inside (Field ν)) (hD : F.D = X.exterior B)
    (hP : X.PoissonDifference B F.R F.M)
    (hcont : ∀ w : Field B.inside, Continuous (fun a => translate B.inside a w))
    {u : Field B.inside} {G k : Gradient B.inside} {force : ℝ × S → Spin}
    (hu : Integrable u (cyl B.inside)) (hs : OnSphere F.R u)
    (hg : ∀ i, Integrable (G i) (cyl B.inside))
    {Y : Motion B.inside} (hp : PlanarProducts Y F.R u G)
    (hw : J.WeakGradient (F.R.wall u) G) (hk : H1 J.jets (G 0) k)
    (hr : F.WeakRobin J.jets u G force) :
    Integrable (F.density u G) (cyl B.inside) ∧ F.internal u G = F.energy u G ∧
    (∀ a, J.WeakGradient (F.R.wall (F.R.move a u)) (moveGrad a G) ∧
      F.D.stray F.R F.M F.μ₀ (F.R.move a u) = F.D.stray F.R F.M F.μ₀ u ∧
      F.internal (F.R.move a u) (moveGrad a G) = F.internal u G) ∧
    F.variation u G (G 0) k = 0 ∧ (∫ p, ⟪force p, G 0 p⟫ ∂cyl B.inside) = 0 := by
  have hc : F.D.Covariant F.R F.M := by
    rw [hD]
    exact X.covariant_of_poisson B _ _ hP
  obtain ⟨hi, hz⟩ := F.weak_noether J hc hcont hu hs hw hk hr
  exact ⟨F.density_int hs hg, F.internal_eq hs hg hp, fun a =>
    ⟨J.weakGradient_move hw a, F.D.stray_invariant _ _ hc _ _ _ hu, hi a⟩, hz⟩


omit [SigmaFinite ν] in
/-- The sphere constraint is closed in the affine L² chart. -/
theorem closed_sphere (R : Reference ν) : IsClosed {u | OnSphere R u} := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  obtain ⟨n, _, he⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [he, ae_all_iff.mpr (show ∀ i, OnSphere R (u i) from hu)] with p hp hq
  have e : Tendsto (fun i => ‖R.wall (u (n i)) p‖) atTop (𝓝 ‖R.wall v p‖) :=
    ((tendsto_const_nhds (x := R.r p)).add hp).norm
  exact tendsto_nhds_unique e (tendsto_const_nhds.congr' (.of_forall fun i => (hq (n i)).symm))

omit [SigmaFinite ν] in
/-- The continuous representative of a time trajectory lies in the
sphere constraint everywhere if it does so at almost every time. -/
theorem sphere_all {R : Reference ν} (T : Tails R) {a b : ℝ} (hab : a < b)
    {u : ℝ → Field ν} (hu : ContinuousOn u (Set.Icc a b))
    (hs : ∀ᵐ t, t ∈ Set.Icc a b → OnSphere R (u t)) :
    ∀ t ∈ Set.Icc a b, OnSphere R (u t) := by
  let C : Set (Field ν) := {w | OnSphere R w}
  have hn : C.Nonempty := by
    refine ⟨0, ?_⟩
    filter_upwards [T.unit, Lp.coeFn_zero Spin 2 (cyl ν)] with p hp hq
    unfold Reference.wall
    rw [hq, Pi.zero_apply, add_zero, hp]
  have h₀ : (fun t => Metric.infDist (u t) C) =ᵐ[volume.restrict (Set.Icc a b)]
      (fun _ => (0 : ℝ)) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (hs.mono fun t ht h =>
      Metric.infDist_zero_of_mem (show u t ∈ C from ht h))
  have he := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne h₀
    ((Metric.continuous_infDist_pt C).comp_continuousOn hu) continuousOn_const
  exact fun t ht => ((closed_sphere R).mem_iff_infDist_zero hn).mpr (he ht)

namespace Cylinder

variable {L : ℝ} [Fact (0 < L)] {h : ℝ}

/-- The periodic slab formulation with the physical longitudinal and
lateral translations, the reference tail construction, and the exterior
projection. The scalar test families and the analytic field inputs
are explicit. Planar integration by parts follows from the weak
gradient. The conclusion includes preservation of the integrable tails
and the separate local and stray energies. -/
theorem periodic_noether (P : Profile (sectionMeasure L h))
    (X : TestSpace (transverse L)) (J : TestSpace (sectionMeasure L h))
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
    (Di Db M μ₀ : ℝ)
    (H : ℝ × AddCircle L × ℝ → Spin)
    (hH : ∀ᵐ p ∂cyl (sectionMeasure L h), H p = P.H p)
    (hgrad : ∀ a, ∃ d ∈ X.gradientSpace, ∀ᵐ p ∂cyl (transverse L), H (shift a p) - H p = d p)
    (hdiv : X.Solenoidal ((slab L h).induction P.reference.r H M))
    {u : Field (sectionMeasure L h)} {G k : Gradient (sectionMeasure L h)}
    {force : ℝ × AddCircle L × ℝ → Spin}
    (hu : Integrable u (cyl (sectionMeasure L h))) (hs : OnSphere P.reference u)
    (hg : ∀ i, Integrable (G i) (cyl (sectionMeasure L h)))
    (hp : PeriodicTests J)
    (hw : J.WeakGradient (P.reference.wall u) G) (hk : H1 J.jets (G 0) k)
    (hr : (film L h P X A Φ Di Db M μ₀).WeakRobin J.jets u G force) :
    let F := film L h P X A Φ Di Db M μ₀
    let μ := cyl (sectionMeasure L h)
    Integrable (F.density u G) μ ∧ F.internal u G = F.energy u G ∧
    (∀ a, let w := F.R.move a u
          let g := moveGrad a G
          OnSphere F.R w ∧ Integrable w μ ∧ (∀ i, Integrable (g i) μ) ∧
          J.WeakGradient (F.R.wall w) g ∧ Integrable (F.density w g) μ ∧
          (∫ p, F.density w g p ∂μ) = (∫ p, F.density u G p ∂μ) ∧
          F.D.stray F.R M μ₀ w = F.D.stray F.R M μ₀ u ∧
          F.internal w g = F.internal u G) ∧
    F.variation u G (G 0) k = 0 ∧ Integrable (fun p => ⟪force p, G 0 p⟫) μ ∧
    (∫ p, ⟪force p, G 0 p⟫ ∂μ) = 0 := by
  let F := film L h P X A Φ Di Db M μ₀
  have hc := shift_continuous L h
  have hP := X.difference_of_reference (slab L h) P.reference M H hH hgrad hdiv
  have hflux := planar_products P J hp hu hs hg hw
  obtain ⟨hi, he, hm, hv, hz⟩ := lemma2_3 (slab L h) J X F rfl hP hc hu hs hg hflux hw hk hr
  have hd := J.strong_wall P.tails hc hs hw hk
  have ht : Tangent P.reference u (G 0) := by
    simpa using tangent_of_deriv hd.value (.of_forall fun a => hs.move a)
  refine ⟨hi, he, ?_, hv, (hr _ _ hk ht).1, hz⟩
  intro a
  have h₁ := hs.move a
  have h₂ : ∀ i, Integrable (moveGrad a G i) (cyl (sectionMeasure L h)) :=
    fun i => Reference.translate_int a (hg i)
  exact ⟨h₁, P.reference.move_int a hu, h₂, (hm a).1,
    F.density_int h₁ h₂, F.local_invariant u G a, (hm a).2⟩

/-- Time version on the periodic slab. With only a.e. wall-class
membership the L² energy supplies the absolutely continuous representative,
including its endpoint values. It agrees with the literal density integral
a.e. and has the weak pairing as derivative a.e. -/
theorem periodic_time {a b : ℝ} (hab : a < b)
    (P : Profile (sectionMeasure L h)) (X : TestSpace (transverse L))
    (J : TestSpace (sectionMeasure L h)) (hp : PeriodicTests J)
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ))
    (Di Db M μ₀ : ℝ)
    {u : ℝ → Field (sectionMeasure L h)} {g : ℝ → Gradient (sectionMeasure L h)}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b)
    (hs : ∀ᵐ t, t ∈ Set.Icc a b → OnSphere P.reference (u t) ∧
      Integrable (u t) (cyl (sectionMeasure L h)) ∧
      (∀ i, Integrable (g t i) (cyl (sectionMeasure L h))) ∧
      J.WeakGradient (P.reference.wall (u t)) (g t))
    (v : ℝ → Field (sectionMeasure L h)) (k : ℝ → Gradient (sectionMeasure L h))
    (force : ℝ → ℝ × AddCircle L × ℝ → Spin)
    (hd : ∀ᵐ t, t ∈ Set.Ioo a b → StrongDerivative u g (v t) (k t) t ∧ H1 J.jets (v t) (k t) ∧
      (film L h P X A Φ Di Db M μ₀).WeakRobin J.jets (u t) (g t) (force t)) :
    let F := film L h P X A Φ Di Db M μ₀
    let E := fun t => F.energy (u t) (g t)
    let W := fun t => ∫ p, ⟪force t p, v t p⟫ ∂cyl (sectionMeasure L h)
    AbsolutelyContinuousOnInterval E a b ∧
    (∀ᵐ t, t ∈ Set.Icc a b → F.internal (u t) (g t) = E t) ∧
    (∀ᵐ t, t ∈ Set.Ioo a b → HasDerivAt E (W t) t) ∧
    (∫ t in a..b, W t) = E b - E a := by
  let F := film L h P X A Φ Di Db M μ₀
  have hc := hu.continuousOn
  rw [Set.uIcc_of_le hab.le] at hc
  have he := sphere_all P.tails hab hc (hs.mono fun _ ht h => (ht h).1)
  refine ⟨F.ac hu hg (by rw [Set.uIcc_of_le hab.le]; exact he), ?_, ?_,
    F.time_balance hab hu hg he v k force J.jets hd⟩
  · filter_upwards [hs] with t ht
    intro hmem
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ht hmem
    exact F.internal_eq h₁ h₃ (planar_products P J hp h₂ h₁ h₃ h₄)
  · filter_upwards [hd] with t ht
    intro hmem
    obtain ⟨h₁,h₂,h₃⟩ := ht hmem
    exact F.chain_rule h₁ (Eventually.mono (Icc_mem_nhds hmem.1 hmem.2) he) h₂ h₃

end Cylinder

end MicromagneticDynamicsLaw.Noether
