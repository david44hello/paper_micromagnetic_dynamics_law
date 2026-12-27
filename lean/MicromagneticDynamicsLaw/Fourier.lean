-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.Noether
public import MicromagneticDynamicsLaw.FourierPoissonData

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Fourier

open MeasureTheory Real Set Filter
open scoped Topology FourierTransform RealInnerProductSpace

open MicromagneticDynamicsLaw.Noether Noether.Cylinder

namespace Periodic

variable {L : ℝ} [Fact (0 < L)]

/-! # Periodic Poisson identification for Theorem 1.2(c)(iv)

The Fourier multiplier, physical test equation and the two iterated
limits are proved in the imported Fourier modules. These conclusions
use the periodic gradient projection and the Noether zero extension.
Start with `Magnet` and `NormalizedPoisson` for physical normalization.
The only field data needed are the bounded weak solution and its two
end limits. The profile and the periodic gradient identification are
derived. The two scalar uniqueness theorems are `liouville` for planar
residuals and `cylinder_liouville` for bounded periodic distributions. -/

/-- Discharge the exterior gradient-space hypothesis of periodic Noether
directly from weak induction, curl and reference symmetries. -/
theorem gradient_difference {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {X : TestSpace (transverse L)} (hX : Realizes X) (hx : ContainsProducts X)
    {H : Point L → Spin} (hH : ReferenceField H)
    (hd : X.Solenoidal ((Cylinder.slab L h).induction P.reference.r H M))
    (a : ℝ) :
    ∃ d ∈ X.gradientSpace, ∀ᵐ p ∂μ L, H (shift a p) - H p = d p :=
  reference_gradient (liouville L) hX hx hH hd a

theorem Model.poisson {h : ℝ} (D : Model L h) :
    D.X.PoissonDifference (Cylinder.slab L h) D.P.reference D.M :=
  poisson_difference (liouville L) D.realizes D.products D.field D.inside D.sol

theorem Model.step {h : ℝ} (D : Model L h) (a : ℝ) :
    ∀ᵐ p ∂μ L, D.H (shift a p) - D.H p =
      (-D.M • (D.X.exterior (Cylinder.slab L h)).P (D.P.reference.step a)) p := by
  rw [realizes_P D.realizes]
  exact step_identification (liouville L) D.products D.field D.sol a

theorem Model.reference_x_eq {h : ℝ} (D : Model L h) (hh : 0 < h) :
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      D.P.H p 0 = -D.M * (sheetField (h/2) (deriv (profileZ D.P)) p.2.2 p.1).re :=
  reference_x (liouville L) hh D.reg D.compact D.products D.field D.inside D.sol

theorem Model.twisted_field {h : ℝ} (D : Model L h) (hh : 0 < h) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      D.planar hd p = sheetField (h/2) (deriv (normal d)) p.2.2 p.1 :=
  D.planar_eq (liouville L) hh hd

/-- The limit uses the reference field plus the restricted projection of
the actual normal excess. C is the common positive material factor. -/
theorem periodic_limit {ι : Type*} {l : Filter ι} {C : ℝ} (hC : 0 < C)
    {h d : ι → ℝ} (D : ∀ i, Model L (h i)) (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 < d i)
    (hR : Tendsto (fun i => h i / d i) l atTop) :
    Tendsto (fun i => limUnder (𝓝[>] 0) ((D i).ratio C (hd i))) l (𝓝 (log 2)) :=
  projected_limit (liouville L) hC D hh hd hR

theorem flip_inside (L : ℝ) [Fact (0 < L)] (h : ℝ) :
    MeasurePreserving (flipZ L) (cyl (sectionMeasure L h)) (cyl (sectionMeasure L h)) := by
  let B := Cylinder.slab L h
  have hp : (flipZ L) ⁻¹' B.film = B.film := Set.ext (flip_film h)
  have he := (flipZ_mp L).restrict_preimage B.film_meas
  rw [hp] at he
  rw [sectionMeasure, Slab.inside_eq]
  exact he

theorem realizes_interior {X : TestSpace (transverse L)} (hX : Realizes X) (h : ℝ)
    (u : Field (sectionMeasure L h)) :
    (X.exterior (Cylinder.slab L h)).interior u = (cylinder L h).interior u := by
  let B := Cylinder.slab L h
  change B.Z.toContinuousLinearMap.adjoint ((X.exterior B).P u) = _
  rw [realizes_P hX]
  rfl

/-- Equivariance after both zero extension and interior restriction. -/
theorem interior_reflection {X : TestSpace (transverse L)} (hX : Realizes X)
    {h : ℝ} (u v : Field (sectionMeasure L h))
    (hv : ∀ᵐ p ∂cyl (sectionMeasure L h), spinFlip (u (flipZ L p)) = v p) :
    let D := X.exterior (Cylinder.slab L h)
    ∀ᵐ p ∂cyl (sectionMeasure L h),
      spinFlip (D.interior u (flipZ L p)) = D.interior v p := by
  intro D
  let B := Cylinder.slab L h
  have he : reflect L (D.P u) = D.P v := by
    unfold D
    rw [realizes_P hX, realizes_P hX, flip_P u v hv]
  have hr (w : Field (sectionMeasure L h)) : ⇑(D.interior w) =ᵐ[cyl B.inside] D.P w :=
    B.adjoint_restrict _
  filter_upwards [B.restrict_ae (reflect_ae (D.P u)),
    (flip_inside L h).quasiMeasurePreserving.ae (hr u), hr v] with p hp hu' hv'
  rw [hu', hv', ← hp, he]

/-- The full term II pairing, including the reference, vanishes for an
even normal excess and an even planar rotation. -/
theorem Model.even_torque {h : ℝ} (D : Model L h) (hh : 0 < h)
    (u rot : Field (sectionMeasure L h))
    (hu : ∀ᵐ p ∂cyl (sectionMeasure L h), u p 0 = 0 ∧ u p 1 = 0 ∧
      u (flipZ L p) = u p)
    (hr : ∀ᵐ p ∂cyl (sectionMeasure L h), rot p 2 = 0 ∧ rot (flipZ L p) = rot p)
    (C : ℝ) :
    C * (∫ p, ⟪-D.M⁻¹ • D.P.H p +
      (D.X.exterior (Cylinder.slab L h)).interior u p, rot p⟫
        ∂cyl (sectionMeasure L h)) = 0 := by
  let B := Cylinder.slab L h
  let A := D.X.exterior B
  let F (p : Point L) := ⟪-D.M⁻¹ • D.P.H p + A.interior u p, rot p⟫
  have hneg : ∀ᵐ p ∂cyl B.inside, spinFlip (u (flipZ L p)) = (-u) p := by
    filter_upwards [hu, Lp.coeFn_neg u] with p hp hn
    rw [hp.2.2, hn, Pi.neg_apply]
    ext i; fin_cases i <;> simp [spinFlip, hp.1, hp.2.1]
  have href := D.reference_x_eq hh
  have hm := (flip_inside L h).quasiMeasurePreserving
  have he : (fun p => F (flipZ L p)) =ᵐ[cyl B.inside] (fun p => -F p) := by
    have hv := interior_reflection D.realizes u (-u) hneg
    change ∀ᵐ p ∂cyl B.inside, spinFlip (A.interior u (flipZ L p)) = A.interior (-u) p at hv
    rw [map_neg] at hv
    filter_upwards [hr, hv, Lp.coeFn_neg (A.interior u), href, hm.ae href,
      D.P.H_y, hm.ae D.P.H_y] with p hrot hfield hn hx hx' hy hy'
    rw [hn, Pi.neg_apply] at hfield
    have hv' := congrArg spinFlip hfield
    rw [spinFlip_invol, map_neg] at hv'
    unfold F
    rw [hrot.2, hv']
    simp [-flipZ_apply, PiLp.inner_apply, Fin.sum_univ_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
      hx', hx, hy, hy', hrot.1]
    simp [sheetField_odd, spinFlip]
    ring
  have hI := integral_congr_ae he
  rw [(flip_inside L h).integral_comp' F, integral_neg] at hI
  exact mul_eq_zero_of_right C (by change (∫ p, F p ∂cyl B.inside) = 0; linarith)

/-- Easy-axis cancellation on the periodic slab for bounded y-uniform
profiles. Their tails need not be in L². The unique gradient response
in finite exterior energy is zero. -/
theorem easy_axis_bounded {h : ℝ} {X : TestSpace (transverse L)} (hX : Realizes X)
    (g : ℝ → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) (hb : ∀ x z, |g x z| ≤ 1)
    (v : Ext L) (hv : v ∈ X.gradientSpace)
    (hd : ∀ w ∈ generators L, ⟪v,w⟫ =
      ∫ p, (Ioo (-h/2) (h/2)).indicator (g p.1) p.2.2 * w p 1 ∂μ L)
    (rot : Field (sectionMeasure L h)) (C : ℝ) :
    v = 0 ∧ C * ⟪rot, (Cylinder.slab L h).Z.toContinuousLinearMap.adjoint v⟫ = 0 := by
  let f := fun x z => (Ioo (-h/2) (h/2)).indicator (g x) z
  have hf : Measurable (Function.uncurry f) :=
    hg.indicator (measurable_snd measurableSet_Ioo)
  have hb' (x z : ℝ) : |f x z| ≤ 1 := by
    by_cases hz : z ∈ Ioo (-h/2) (h/2) <;> simp [f, hz, hb]
  rw [show X.gradientSpace = _ from hX] at hv
  have he := easy_axis_weak_unique f hf hb' hv hd
  simp [he]

/-- No comparison or density hypothesis for the supplied periodic test family is needed. -/
theorem testFamily_realizes (L : ℝ) [Fact (0 < L)] : Realizes (TestFamily.exterior L) := rfl

theorem testFamily_products (L : ℝ) [Fact (0 < L)] :
    ContainsProducts (TestFamily.exterior L) := product_mem L

/-- The full exterior membership premise in TestFamily.wall_noether. -/
theorem testFamily_gradient {h M : ℝ} {P : Profile (sectionMeasure L h)}
    {H : Point L → Spin} (hH : ReferenceField H)
    (hd : (TestFamily.exterior L).Solenoidal ((Cylinder.slab L h).induction P.reference.r H M))
    (a : ℝ) :
    ∃ d ∈ (TestFamily.exterior L).gradientSpace,
      ∀ᵐ p ∂μ L, H (shift a p) - H p = d p :=
  gradient_difference (testFamily_realizes L) (testFamily_products L) hH hd a

theorem profile_compact {h : ℝ} (P : Profile (sectionMeasure L h)) :
    HasCompactSupport (deriv (profileZ P)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -P.L) (b := P.L))
  intro x hx
  have hn := Function.mem_support.mp hx
  by_contra he
  apply hn
  rcases not_and_or.mp (mt mem_Icc.mpr he) with hl | hr
  · have ht : profileZ P =ᶠ[𝓝 x] (fun _ => ez 2) := by
      filter_upwards [gt_mem_nhds (lt_of_not_ge hl)] with t ht
      rw [profileZ, P.left t ht.le]
    rw [ht.deriv_eq, deriv_const]
  · have ht : profileZ P =ᶠ[𝓝 x] (fun _ => (-ez) 2) := by
      filter_upwards [lt_mem_nhds (lt_of_not_ge hr)] with t ht
      rw [profileZ, P.right t ht.le]
    rw [ht.deriv_eq, deriv_const]

/-- Data required for the y-uniform construction. The lateral component
and curl identity are consequences of the weak gradient equation.
Compact support of the profile derivative follows from the prescribed tails. -/
def fromPotential {h : ℝ} (P : Profile (sectionMeasure L h)) {M : ℝ} (hM : 0 < M)
    (hc : ContDiff ℝ 1 (profileZ P)) {H : Point L → Spin}
    (hr : ∀ᵐ p ∂cyl (sectionMeasure L h), H p = P.H p)
    (hp : Potential H) (hy : ∀ t : ℝ, ∀ᵐ p ∂μ L, H (side L t p) = H p)
    (hd : (TestFamily.exterior L).Solenoidal
      ((Cylinder.slab L h).induction P.reference.r H M)) : Model L h where
  P := P
  X := TestFamily.exterior L
  realizes := testFamily_realizes L
  products := testFamily_products L
  M := M
  positive := hM
  H := H
  field := hp.reference hy
  inside := hr
  sol := hd
  reg := hc
  compact := profile_compact P

/-- No y-invariance input is needed for a lifted x,z field. -/
def fromPlanar {h : ℝ} (P : Profile (sectionMeasure L h)) {M : ℝ} (hM : 0 < M)
    (hc : ContDiff ℝ 1 (profileZ P)) (F : ℝ → ℝ → Spin)
    (hr : ∀ᵐ p ∂cyl (sectionMeasure L h), F p.1 p.2.2 = P.H p)
    (hp : Potential (L := L) (fun p => F p.1 p.2.2))
    (hd : (TestFamily.exterior L).Solenoidal
      ((Cylinder.slab L h).induction P.reference.r (fun p => F p.1 p.2.2) M)) :
    Model L h :=
  fromPotential P hM hc hr hp (fun _ => Eventually.of_forall fun _ => rfl) hd

/-- Compatibility constructor for pre-existing profiles. The uniqueness
argument is supplied by `cylinder_liouville`. -/
def fromProfileMaxwell (hl : CylinderLiouville L) {h : ℝ} (P : Profile (sectionMeasure L h))
    {M : ℝ} (hM : 0 < M) (hc : ContDiff ℝ 1 (profileZ P)) {H : Point L → Spin}
    (hr : ∀ᵐ p ∂cyl (sectionMeasure L h), H p = P.H p)
    (hp : Potential H)
    (hd : (TestFamily.exterior L).Solenoidal
      ((Cylinder.slab L h).induction P.reference.r H M)) : Model L h :=
  fromPotential P hM hc hr hp (hp.uniform hl hd) hd

/-- Exact discharge of the gradient argument to TestFamily.wall_noether
for the intended x,z-only potential, with no field-identification input. -/
theorem planar_gradient {h M : ℝ} {P : Profile (sectionMeasure L h)}
    (F : ℝ → ℝ → Spin) (hp : Potential (L := L) (fun p => F p.1 p.2.2))
    (hd : (TestFamily.exterior L).Solenoidal
      ((Cylinder.slab L h).induction P.reference.r (fun p => F p.1 p.2.2) M))
    (a : ℝ) :
    ∃ d ∈ (TestFamily.exterior L).gradientSpace,
      ∀ᵐ p ∂μ L, F (p.1+a) p.2.2 - F p.1 p.2.2 = d p :=
  testFamily_gradient (hp.reference fun _ => Eventually.of_forall fun _ => rfl) hd a

/-- Construct the entire model from bounded normalized Maxwell data.
There is no input profile containing conclusions about the field. -/
def fromMaxwell {m : Magnet} {h M : ℝ} {H : Point L → Spin}
    (D : Maxwell m h M H) (hh : 0 < h) (hM : 0 < M) : Model L h :=
  D.model hh hM

/-- Scalar Poisson version, with the physical sign H = −M ∇U. -/
def fromPoisson {m : Magnet} {h M : ℝ} {U : Point L → ℝ} {H : Point L → Spin}
    (D : NormalizedPoisson m h M U H) (hh : 0 < h) (hM : 0 < M) : Model L h :=
  fromMaxwell D.maxwell hh hM

namespace NormalizedPoisson

variable {m : Magnet} {h M : ℝ} {U : Point L → ℝ} {H : Point L → Spin}
    (D : NormalizedPoisson m h M U H)

/-- The profile for the actual periodic Noether chart. -/
def profile (hh : 0 < h) := D.maxwell.profile hh

include D

/-- This supplies the precise gradient-space argument to
`TestFamily.wall_noether` for the newly constructed profile. -/
theorem gradient_membership (hh : 0 < h) (a : ℝ) :
    ∃ d ∈ (TestFamily.exterior L).gradientSpace,
      ∀ᵐ p ∂μ L, H (shift a p) - H p = d p :=
  testFamily_gradient (P := D.profile hh) D.maxwell.reference D.maxwell.sol a

theorem poisson_difference (hh : 0 < h) :
    (TestFamily.exterior L).PoissonDifference (Cylinder.slab L h) (D.profile hh).reference M :=
  (TestFamily.exterior L).difference_of_reference _ _ _ H
    (Eventually.of_forall fun _ => rfl) (D.gradient_membership hh) D.maxwell.sol

/-- The first component of the full field on each transverse slice,
up to the usual almost-everywhere identification in Fourier space. -/
theorem spectrum (hh : 0 < h) :
    ∀ᵐ s ∂transverse L, ∃ v : Line,
      (∀ᵐ x : ℝ, v x = (H (x,s) 0 : ℂ)) ∧
      (∀ᵐ ξ : ℝ, (𝓕 v : Line) ξ = physicalSpectrum m h M (2 * π * ξ) s.2) :=
  D.maxwell.physical_spectrum hh

theorem physical_estimates (hh : 0 < h) (hM : 0 < M) :
    MemLp (fun p => H p 0) 2 (cyl (sectionMeasure L h)) ∧
    ((∫ p, ‖H p 0‖ ^ 2 ∂cyl (sectionMeasure L h)) ≤
      M ^ 2 * (h/2) ^ 2 * ∫ p, ‖deriv m.z p.1‖ ^ 2 ∂cyl (sectionMeasure L h)) ∧
    (∀ᵐ p ∂μ L, H p 1 = 0) ∧
    (∀ᵐ p ∂μ L, H (flipX p) 2 = -H p 2) ∧
    (∀ᵐ p ∂μ L, H p 0 = -M * (sheetField (h/2) (deriv m.z) p.2.2 p.1).re) ∧
    ¬ MemLp (fun p => H p 0) 2 (upper L (h/2)) ∧
    Tendsto (fun k => k * physicalDensity m h M k) (𝓝[>] 0) (𝓝 (2 * M ^ 2 * (h/2)^2)) ∧
    ∃ b > 0, (∀ ε ∈ Ioc (0 : ℝ) b,
      M ^ 2 * (h/2) ^ 2 * log (b/ε) ≤ ∫ k in ε..b, physicalDensity m h M k) ∧
      Tendsto (fun ε => ∫ k in ε..b, physicalDensity m h M k) (𝓝[>] 0) atTop := by
  obtain ⟨hx,hy,hz,he⟩ := D.reference_properties hh
  exact ⟨hx, D.maxwell.interior_estimate hh, hy, hz, he, D.maxwell.exterior_logarithmic hh hM⟩

end NormalizedPoisson

/-- The thick-film limit directly from the family of physical reference
problems. No parity, Fourier identification, field-energy or uniqueness
premise needs to be supplied for these problems. -/
theorem normalized_limit {ι : Type*} {l : Filter ι} {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    {m : Magnet} {h d : ι → ℝ} {U : ι → Point L → ℝ} {H : ι → Point L → Spin}
    (D : ∀ i, NormalizedPoisson m (h i) M (U i) (H i))
    (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 < d i) (hR : Tendsto (fun i => h i / d i) l atTop) :
    Tendsto (fun i => limUnder (𝓝[>] 0)
      ((fromPoisson (D i) (hh i) hM).ratio C (hd i))) l (𝓝 (log 2)) :=
  periodic_limit hC (fun i => fromPoisson (D i) (hh i) hM) hh hd hR



/-- Translated fields in the entire exterior, using the projection that
occurs in the periodic film law and the profile built from the solution. -/
theorem NormalizedPoisson.projected_step {m : Magnet} {h M : ℝ} {U : Point L → ℝ}
    {H : Point L → Spin} (D : NormalizedPoisson m h M U H) (hh : 0 < h) (t : ℝ) :
    ∀ᵐ p ∂μ L, H (shift t p) - H p =
      (-M • ((TestFamily.exterior L).exterior (Cylinder.slab L h)).P
        ((D.profile hh).reference.step t)) p :=
  D.maxwell.increment t

end Periodic

end MicromagneticDynamicsLaw.Fourier
