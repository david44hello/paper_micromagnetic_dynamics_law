-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherLocal

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! From the energy and a weak natural boundary pairing to the
translation identity, and a chain rule along differentiable paths. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}

/-- A derivative in L² of a sphere-valued path is tangent. The proof
passes to an a.e. convergent subsequence of the strong difference
quotients. No pointwise differentiability of the path is assumed. -/
theorem tangent_of_deriv {u : ℝ → Field ν} {v : Field ν} {t : ℝ}
    (hd : HasDerivAt u v t) (hs : ∀ᶠ s in 𝓝 t, OnSphere R (u s)) :
    Tangent R (u t) v := by
  obtain ⟨a, ha, he⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hasDerivAt_iff_tendsto_slope.mp hd)).exists_seq_tendsto_ae'
  have hunit (n : ℕ) : ∀ᵐ p ∂cyl ν, OnSphere R (u (a n)) →
      ‖R.wall (u (a n)) p‖ = 1 := by
    by_cases h : OnSphere R (u (a n))
    · exact h.mono fun _ hp _ => hp
    · exact .of_forall fun _ hc => (h hc).elim
  have hdif (n : ℕ) : ∀ᵐ p ∂cyl ν, a n ≠ t →
      R.wall (u (a n)) p = R.wall (u t) p + (a n - t) • slope u t (a n) p := by
    filter_upwards [Lp.coeFn_smul (a n - t) (slope u t (a n)),
      Lp.coeFn_sub (u (a n)) (u t)] with p hp hq
    intro hn
    have eq : (a n - t) • slope u t (a n) = u (a n) - u t := by
      rw [slope_def_module, smul_inv_smul₀ (sub_ne_zero.mpr hn)]
    rw [eq, hq, Pi.smul_apply, Pi.sub_apply] at hp
    rw [← hp]
    unfold Reference.wall
    abel
  filter_upwards [he, hs.self_of_nhds, ae_all_iff.mpr hunit, ae_all_iff.mpr hdif]
    with p hp ht h1 h2
  let w (n : ℕ) := slope u t (a n) p
  have hw : Tendsto w atTop (𝓝 (v p)) := hp
  have heq : (fun n => ⟪R.wall (u t) p, w n⟫) =ᶠ[atTop]
      (fun n => -(a n - t) / 2 * ‖w n‖^2) := by
    filter_upwards [ha.eventually (eventually_mem_nhdsWithin),
      (ha.mono_right nhdsWithin_le_nhds).eventually hs] with n hn h
    have hx : a n - t ≠ 0 := sub_ne_zero.mpr hn
    have hnrm := norm_add_sq_real (R.wall (u t) p) ((a n - t) • w n)
    rw [← h2 n hn, h1 n h, ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right] at hnrm
    apply mul_left_cancel₀ hx
    linear_combination -hnrm / 2
  have hl := ((ha.mono_right nhdsWithin_le_nhds).sub_const t).neg.div_const (2 : ℝ)
  have hz : Tendsto (fun n => -(a n - t) / 2 * ‖w n‖^2) atTop (𝓝 0) := by
    simpa using hl.mul (hw.norm.pow 2)
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := R.wall (u t) p)).inner hw) (hz.congr' heq.symm)

variable [SigmaFinite ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

namespace Exterior

variable (D : Exterior ν K)

/-- The unprojected field in the film, with the bounded reference
part added to the restriction of the L² projected perturbation. -/
def field (R : Reference ν) (M : ℝ) (u : Field ν) (p : ℝ × S) : Spin :=
  R.H p - M • D.interior u p

def work (R : Reference ν) (M μ₀ : ℝ) (u v : Field ν) : ℝ :=
  -μ₀ * M * ∫ p, ⟪D.field R M u p, v p⟫ ∂cyl ν

theorem field_pair (T : Tails R) (M : ℝ) (u v : Field ν) (ht : Tangent R u v) :
    Integrable (fun p => ⟪D.field R M u p, v p⟫) (cyl ν) ∧
    (∫ p, ⟪D.field R M u p, v p⟫ ∂cyl ν) = R.pair v - M * ⟪D.P u, D.P v⟫ := by
  have hi := (T.tangent_pair ht).1
  have hj := (L2.integrable_inner (𝕜 := ℝ) (D.interior u) v).const_mul M
  simp only [field, inner_sub_left, real_inner_smul_left]
  exact ⟨hi.sub' hj, by rw [integral_sub hi hj, integral_const_mul, ← D.interior_pair]; rfl⟩

theorem deriv_stray (T : Tails R) (M μ₀ : ℝ) {u : ℝ → Field ν} {v : Field ν} {t : ℝ}
    (hu : HasDerivAt u v t) (hs : ∀ᶠ s in 𝓝 t, OnSphere R (u s)) :
    HasDerivAt (fun s => D.stray R M μ₀ (u s)) (D.work R M μ₀ (u t) v) t := by
  have ht := tangent_of_deriv hu hs
  have h := (D.P.hasFDerivAt.comp_hasDerivAt t hu).norm_sq.const_mul (μ₀ * M^2 / 2)
  refine (h.sub ((T.deriv_pair hu hs ht).const_mul (μ₀ * M))).congr_deriv ?_
  unfold work
  rw [(D.field_pair T M (u t) v ht).2]
  simp only [Function.comp_apply]
  ring

end Exterior

/-- Weak H¹ graph relative to a family of scalar test functions with
their gradients. In the slab use the smooth periodic tests compactly
supported away from the faces and infinity. There is no zero trace
condition on v. -/
def H1 (tests : Set (Scalar ν × (Fin 3 → Scalar ν)))
    (v : Field ν) (k : Gradient ν) : Prop :=
  ∀ φ ∈ tests, ∀ i j, ⟪component j v, φ.2 i⟫ = -⟪component j (k i), φ.1⟫

/-- Strong difference quotient input, componentwise in the graph norm.
For translations this is the usual longitudinal Sobolev theorem. -/
structure StrongDerivative (u : ℝ → Field ν) (g : ℝ → Gradient ν)
    (v : Field ν) (k : Gradient ν) (t : ℝ) : Prop where
  value : HasDerivAt u v t
  gradient : ∀ i, HasDerivAt (fun s => g s i) (k i) t

structure Film (ν : Measure S) [SigmaFinite ν] (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  R : Reference ν
  T : Tails R
  D : Exterior ν K
  A : Exchange ν
  Φ : Anisotropy S
  Di : ℝ
  Db : ℝ
  M : ℝ
  μ₀ : ℝ

namespace Film

variable (F : Film ν K)

/-- Internal excess in the affine chart, using the L² forms of DMI. -/
def energy (u : Field ν) (g : Gradient ν) : ℝ :=
  F.A.energy g + F.Φ.energy F.R u + F.T.chiral F.Di F.Db u g +
    F.D.stray F.R F.M F.μ₀ u

/-- Directional first variation paired with a tangent H¹ test. -/
def variation (u : Field ν) (g : Gradient ν) (v : Field ν) (k : Gradient ν) : ℝ :=
  F.A.variation g k + F.Φ.variation F.R u v +
    F.T.chiralVariation F.Di F.Db u g v k + F.D.work F.R F.M F.μ₀ u v

/-- The weak natural boundary condition. The representing tangent force
is tested against every tangent field in the weak H¹ graph. -/
def WeakRobin (tests : Set (Scalar ν × (Fin 3 → Scalar ν)))
    (u : Field ν) (g : Gradient ν) (force : ℝ × S → Spin) : Prop :=
  ∀ v k, H1 tests v k → Tangent F.R u v →
    Integrable (fun p => ⟪force p, v p⟫) (cyl ν) ∧
    F.variation u g v k = ∫ p, ⟪force p, v p⟫ ∂cyl ν

theorem invariant (hc : F.D.Covariant F.R F.M) (u : Field ν) (g : Gradient ν)
    (hu : Integrable u (cyl ν)) (a : ℝ) :
    F.energy (F.R.move a u) (moveGrad a g) = F.energy u g := by
  unfold energy
  rw [F.A.invariant, F.Φ.invariant, F.T.chiral_invariant,
    F.D.stray_invariant _ _ hc _ _ _ hu]

variable {u : ℝ → Field ν} {g : ℝ → Gradient ν} {v : Field ν} {k : Gradient ν} {t : ℝ}

theorem deriv_energy (hd : StrongDerivative u g v k t)
    (hs : ∀ᶠ s in 𝓝 t, OnSphere F.R (u s)) :
    HasDerivAt (fun s => F.energy (u s) (g s)) (F.variation (u t) (g t) v k) t :=
  (((F.A.deriv hd.gradient).add (F.Φ.deriv F.T hd.value hs)).add
    (F.T.deriv_chiral F.Di F.Db hd.value hd.gradient)).add
    (F.D.deriv_stray F.T F.M F.μ₀ hd.value hs)

variable {tests : Set (Scalar ν × (Fin 3 → Scalar ν))} {force : ℝ × S → Spin}

theorem chain_rule (hd : StrongDerivative u g v k t)
    (hs : ∀ᶠ s in 𝓝 t, OnSphere F.R (u s)) (hv : H1 tests v k)
    (hw : F.WeakRobin tests (u t) (g t) force) :
    HasDerivAt (fun s => F.energy (u s) (g s))
      (∫ p, ⟪force p, v p⟫ ∂cyl ν) t :=
  (F.deriv_energy hd hs).congr_deriv (hw _ _ hv (tangent_of_deriv hd.value hs)).2

/-- Lemma 2.3. The longitudinal derivative is column 0 of the gradient.
Here k is its weak gradient. No transverse second derivative occurs. -/
theorem noether (hc : F.D.Covariant F.R F.M) (m : Field ν) (G : Gradient ν)
    (hm : Integrable m (cyl ν)) (hs : OnSphere F.R m)
    (hd : StrongDerivative (fun a => F.R.move a m) (fun a => moveGrad a G) (G 0) k 0)
    (hv : H1 tests (G 0) k) (hw : F.WeakRobin tests m G force) :
    (∀ a, F.energy (F.R.move a m) (moveGrad a G) = F.energy m G) ∧
    (∫ p, ⟪force p, G 0 p⟫ ∂cyl ν) = 0 := by
  have hi := F.invariant hc m G hm
  refine ⟨hi, ?_⟩
  have hd' := F.chain_rule hd (.of_forall fun a => hs.move a) hv (force := force)
    (by simpa using hw)
  exact hd'.unique ((hasDerivAt_const (0 : ℝ) (F.energy m G)).congr_of_eventuallyEq
    (.of_forall hi))

end Film

end MicromagneticDynamicsLaw.Noether
