-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherTranslation

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! First variations on the unit sphere in an affine L² chart.
A uniform quadratic remainder on the sphere suffices for arbitrary
strongly differentiable L² paths, without differentiating the densities
at off-sphere points. -/

open scoped ENNReal
open Asymptotics

section Estimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic error in the Hilbert norm is negligible to first order. -/
theorem deriv_of_remainder {f : ℝ → ℝ} {u : ℝ → E} {v g : E} {t C : ℝ}
    (hd : HasDerivAt u v t)
    (he : ∀ᶠ s in 𝓝 t, |f s - f t - ⟪g, u s - u t⟫| ≤ C * ‖u s - u t‖^2) :
    HasDerivAt f ⟪g, v⟫ t := by
  have hs : (fun s => ‖u s - u t‖ ^ 2) =o[𝓝 t] (fun s => s - t) := by
    simpa using (hd.sub_const (u t)).norm_sq.isLittleO
  have hb : (fun s => f s - f t - ⟪g, u s - u t⟫) =O[𝓝 t] (fun s => ‖u s - u t‖^2) := by
    apply IsBigO.of_bound C
    simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using he
  have hl := ((hasDerivAt_const t g).inner ℝ hd).isLittleO
  apply HasDerivAt.of_isLittleO
  have h := (hb.trans_isLittleO hs).add hl
  simpa only [← inner_sub_right, inner_zero_left, add_zero, sub_add_sub_cancel] using h

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Integrate a pointwise estimate with an L² coefficient. -/
theorem integral_remainder {f h : X → ℝ} (hf : Integrable f μ) (hh : Integrable h μ)
    (g u v : Lp E 2 μ) (C : ℝ)
    (he : ∀ᵐ p ∂μ, |f p - h p - ⟪g p, v p - u p⟫| ≤ C * ‖v p - u p‖^2) :
    |(∫ p, f p ∂μ) - (∫ p, h p ∂μ) - ⟪g, v-u⟫| ≤ C * ‖v-u‖^2 := by
  rw [← integral_sub hf hh, L2.inner_def, ← integral_sub (hf.sub' hh)
    (L2.integrable_inner g (v-u)), ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono_ae ((hf.sub' hh).sub (L2.integrable_inner g (v-u))).abs
    ((L2.integrable_inner (𝕜 := ℝ) (v-u) (v-u)).const_mul C)
  filter_upwards [he, Lp.coeFn_sub v u] with p hp hq
  change |f p - h p - ⟪g p, (v-u) p⟫| ≤ C * ⟪(v-u) p, (v-u) p⟫
  rw [real_inner_self_eq_norm_sq, hq, Pi.sub_apply]
  exact hp

/-- Multiplication by a bounded measurable real coefficient. -/
def weight (b : Lp ℝ ∞ μ) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => b • u
      map_add' := Lp.add_smul b
      map_smul' := fun c u => (Lp.smul_comm c b u).symm }
    ‖b‖ (fun u => Lp.norm_smul_le b u)

theorem weight_ae (b : Lp ℝ ∞ μ) (u : Lp E 2 μ) :
    ∀ᵐ p ∂μ, weight b u p = b p • u p := Lp.coeFn_lpSMul b u

theorem weight_symm (b : Lp ℝ ∞ μ) (u v : Lp E 2 μ) :
    ⟪weight b u, v⟫ = ⟪weight b v, u⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_ae b u, weight_ae b v] with p h k
  rw [h, k, real_inner_smul_left, real_inner_smul_left, real_inner_comm]

theorem deriv_weight {u : ℝ → Lp E 2 μ} {v : Lp E 2 μ} {t : ℝ}
    (b : Lp ℝ ∞ μ) (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => ⟪weight b (u s), u s⟫) (2 * ⟪weight b (u t), v⟫) t := by
  have d := ((weight b).hasFDerivAt.comp_hasDerivAt t hu).inner ℝ hu
  refine d.congr_deriv ?_
  simp only [Function.comp_apply, weight_symm b v, two_mul]

end Estimates

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- The L² tail information used for first variations. The axis field
takes values ±e_z. The coefficient b may be H_z times the axis sign.
Then the residual is L² by the interior estimate for H_x and the
compact transition of the reference. -/
structure Tails (R : Reference ν) where
  axis : ℝ × S → Spin
  axis_norm : ∀ p, ‖axis p‖ = 1
  axis_x : ∀ p, axis p 0 = 0
  axis_y : ∀ p, axis p 1 = 0
  core : Field ν
  core_eq : ∀ᵐ p ∂cyl ν, R.r p - axis p = core p
  meas : AEStronglyMeasurable R.r (cyl ν)
  unit : ∀ᵐ p ∂cyl ν, ‖R.r p‖ = 1
  b : Lp ℝ ∞ (cyl ν)
  residual : Field ν
  residual_eq : ∀ᵐ p ∂cyl ν, R.H p - b p • R.r p = residual p

def OnSphere (R : Reference ν) (u : Field ν) : Prop :=
  ∀ᵐ p ∂cyl ν, ‖R.wall u p‖ = 1

def Tangent (R : Reference ν) (u v : Field ν) : Prop :=
  ∀ᵐ p ∂cyl ν, ⟪R.wall u p, v p⟫ = 0

variable {R : Reference ν}

theorem OnSphere.move [SigmaFinite ν] {u : Field ν} (h : OnSphere R u) (a : ℝ) :
    OnSphere R (R.move a u) := by
  filter_upwards [R.move_ae a u, (shift_mp ν a).quasiMeasurePreserving.ae h] with p hp hq
  rw [hp]
  exact hq

namespace Tails

variable (T : Tails R)

/-- On the unit sphere the possibly non-L² reference term has an
exact quadratic representation in u = m-r. -/
theorem pair_eq {u : Field ν} (h : OnSphere R u) :
    R.pair u = ⟪T.residual, u⟫ - (1/2 : ℝ) * ⟪weight T.b u, u⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul,
    ← integral_sub (L2.integrable_inner T.residual u)
      ((L2.integrable_inner (𝕜 := ℝ) (weight T.b u) u).const_mul _)]
  apply integral_congr_ae
  filter_upwards [T.residual_eq, T.unit, h, weight_ae T.b u] with p hr hu hm hw
  unfold Reference.wall at hm
  have hs := norm_add_sq_real (R.r p) (u p)
  rw [hm, hu] at hs
  rw [← hr, hw, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linear_combination -(T.b p / 2) * hs

/-- Tangency removes the radial multiplier. In particular the original
reference-field work is integrable even for tests in L² only. -/
theorem tangent_pair {u v : Field ν} (h : Tangent R u v) :
    Integrable (fun p => ⟪R.H p, v p⟫) (cyl ν) ∧
    R.pair v = ⟪T.residual - weight T.b u, v⟫ := by
  have e : (fun p => ⟪R.H p, v p⟫) =ᵐ[cyl ν]
      (fun p => ⟪(T.residual - weight T.b u) p, v p⟫) := by
    filter_upwards [T.residual_eq, h, weight_ae T.b u, Lp.coeFn_sub T.residual (weight T.b u)]
      with p hr ht hw hs
    rw [hs, Pi.sub_apply, ← hr, hw, sub_sub, ← smul_add, inner_sub_left,
      real_inner_smul_left, show ⟪R.r p + u p, v p⟫ = 0 from ht, mul_zero, sub_zero]
  exact ⟨(L2.integrable_inner _ _).congr e.symm, integral_congr_ae e⟩

include T in
theorem deriv_pair {u : ℝ → Field ν} {v : Field ν} {t : ℝ}
    (hu : HasDerivAt u v t) (hs : ∀ᶠ s in 𝓝 t, OnSphere R (u s))
    (ht : Tangent R (u t) v) :
    HasDerivAt (fun s => R.pair (u s)) (R.pair v) t := by
  have h := ((hasDerivAt_const t T.residual).inner ℝ hu).sub
    ((deriv_weight T.b hu).const_mul (1/2 : ℝ))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (hs.mono fun _ hp => T.pair_eq hp)
  rw [(T.tangent_pair ht).2, inner_sub_left, inner_zero_left]
  ring

end Tails


/-- Pointwise smooth-anisotropy estimates on the sphere. The two poles
have the same subtracted energy and are critical. The estimates are the
uniform Taylor and Lipschitz bounds for a smooth density on the compact
cross section times the sphere. -/
structure Anisotropy (S : Type*) [MeasurableSpace S] where
  Φ : S → Spin → ℝ
  grad : S → Spin → Spin
  meas : Measurable (Function.uncurry Φ)
  grad_meas : Measurable (Function.uncurry grad)
  pole : ∀ s m, ‖m‖ = 1 → m 0 = 0 → m 1 = 0 → Φ s m = 0 ∧ grad s m = 0
  C : ℝ
  lipschitz : ∀ s m n, ‖m‖ = 1 → ‖n‖ = 1 →
    ‖grad s n - grad s m‖ ≤ C * ‖n - m‖
  remainder : ∀ s m n, ‖m‖ = 1 → ‖n‖ = 1 →
    |Φ s n - Φ s m - ⟪grad s m, n-m⟫| ≤ C * ‖n - m‖^2

namespace Anisotropy

variable (F : Anisotropy S) (T : Tails R)

def density (R : Reference ν) (u : Field ν) (p : ℝ × S) : ℝ := F.Φ p.2 (R.wall u p)

def energy (R : Reference ν) (u : Field ν) : ℝ := ∫ p, F.density R u p ∂cyl ν

def variation (R : Reference ν) (u v : Field ν) : ℝ :=
  ∫ p, ⟪F.grad p.2 (R.wall u p), v p⟫ ∂cyl ν

theorem invariant [SigmaFinite ν] (a : ℝ) (u : Field ν) :
    F.energy R (R.move a u) = F.energy R u := by
  unfold energy
  rw [← integral_shift ν a (F.density R u)]
  apply integral_congr_ae
  filter_upwards [R.move_ae a u] with p hp
  unfold density
  rw [hp]
  rfl

include T

theorem offset_ae (u : Field ν) :
    ∀ᵐ p ∂cyl ν, R.wall u p - T.axis p = (T.core + u) p := by
  filter_upwards [T.core_eq, Lp.coeFn_add T.core u] with p h k
  rw [k, Pi.add_apply, ← h]
  unfold Reference.wall
  abel

theorem meas_wall (u : Field ν) :
    AEMeasurable (fun p : ℝ × S => (p.2, R.wall u p)) (cyl ν) :=
  measurable_snd.aemeasurable.prodMk (T.meas.add (Lp.aestronglyMeasurable u)).aemeasurable

theorem integrable {u : Field ν} (hu : OnSphere R u) :
    Integrable (F.density R u) (cyl ν) := by
  have hsq := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (T.core + u))).mp (Lp.memLp _)
  refine (hsq.const_mul F.C).mono'
    (F.meas.comp_aemeasurable (meas_wall T u)).aestronglyMeasurable ?_
  filter_upwards [hu, offset_ae T u] with p hp hq
  obtain ⟨h, k⟩ := F.pole p.2 (T.axis p) (T.axis_norm p) (T.axis_x p) (T.axis_y p)
  have e := F.remainder p.2 (T.axis p) (R.wall u p) (T.axis_norm p) hp
  rw [h, k, inner_zero_left, sub_zero, sub_zero, hq] at e
  exact e

theorem gradient_mem {u : Field ν} (hu : OnSphere R u) :
    MemLp (fun p => F.grad p.2 (R.wall u p)) 2 (cyl ν) := by
  refine (Lp.memLp (T.core + u)).of_le_mul (c := F.C)
    (F.grad_meas.comp_aemeasurable (meas_wall T u)).aestronglyMeasurable ?_
  filter_upwards [hu, offset_ae T u] with p hp hq
  have e := F.lipschitz p.2 (T.axis p) (R.wall u p) (T.axis_norm p) hp
  rw [(F.pole p.2 (T.axis p) (T.axis_norm p) (T.axis_x p) (T.axis_y p)).2,
    sub_zero, hq] at e
  exact e

theorem deriv {u : ℝ → Field ν} {v : Field ν} {t : ℝ}
    (hu : HasDerivAt u v t) (hs : ∀ᶠ s in 𝓝 t, OnSphere R (u s)) :
    HasDerivAt (fun s => F.energy R (u s)) (F.variation R (u t) v) t := by
  have hm := F.gradient_mem T hs.self_of_nhds
  let g := hm.toLp _
  have he : F.variation R (u t) v = ⟪g, v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with p hp
    exact congrArg (fun w => ⟪w, v p⟫) hp.symm
  rw [he]
  apply deriv_of_remainder (C := F.C) hu
  filter_upwards [hs] with s h
  apply integral_remainder (F.integrable T h) (F.integrable T hs.self_of_nhds)
  filter_upwards [hm.coeFn_toLp, h, hs.self_of_nhds] with p hp h1 h2
  have e := F.remainder p.2 _ _ h2 h1
  have eq : R.wall (u s) p - R.wall (u t) p = u s p - u t p := by
    simp [Reference.wall]
  rw [eq] at e
  change g p = _ at hp
  rw [hp]
  exact e

end Anisotropy

end MicromagneticDynamicsLaw.Noether
