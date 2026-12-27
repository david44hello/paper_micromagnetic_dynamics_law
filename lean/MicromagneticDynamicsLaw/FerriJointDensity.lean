-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeCore

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriJoint

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace

open Ferri.Bridge

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}

/-- Uniform estimates for a transverse density on a pair of physical unit spins.
The common value at the two antiparallel ends has been subtracted. Only the
Lipschitz estimate from a critical end and the joint Taylor remainder are used.
The two components of G represent the physical first variations on the spheres. -/
structure Density (S : Type*) [MeasurableSpace S] where
  Φ : S × Noether.Spin × Noether.Spin → ℝ
  G : S × Noether.Spin × Noether.Spin → Noether.Spin × Noether.Spin
  meas : Measurable Φ
  grad_meas : Measurable G
  C : ℝ
  nonneg : 0 ≤ C
  ends : ∀ s (e : Noether.Spin), ‖e‖ = 1 → e 0 = 0 → e 1 = 0 → Φ (s,e,-e) = 0
  critical : ∀ s (e m n : Noether.Spin), ‖e‖ = 1 → e 0 = 0 → e 1 = 0 → ‖m‖ = 1 → ‖n‖ = 1 →
    ‖G (s,m,n)‖ ≤ C * (‖m-e‖ + ‖n-(-e)‖)
  taylor : ∀ s (m n v z : Noether.Spin), ‖m‖ = 1 → ‖n‖ = 1 → ‖v‖ = 1 → ‖z‖ = 1 →
    |Φ (s,v,z) - Φ (s,m,n) - (⟪(G (s,m,n)).1, v-m⟫ + ⟪(G (s,m,n)).2, z-n⟫)| ≤
      C * (‖v-m‖^2 + ‖z-n‖^2)

/-- The two original layer terms can both be disabled. -/
def zeroLayer (S : Type*) [MeasurableSpace S] : Anisotropy S where
  Φ := fun _ _ => 0
  grad := fun _ _ => 0
  meas := measurable_const
  grad_meas := measurable_const
  pole := by simp
  C := 0
  lipschitz := by simp
  remainder := by simp

namespace Density

variable (F : Density S)

theorem grad_end (s : S) (e : Noether.Spin) (he : ‖e‖ = 1) (hx : e 0 = 0) (hy : e 1 = 0) :
    F.G (s,e,-e) = 0 := by
  have h := F.critical s e e (-e) he hx hy he (by rw [norm_neg, he])
  simpa using h

/-- Physical states of the two layers, in the common affine chart. -/
def state (R : Reference ν) (u w : Space ν) (p : ℝ × S) :=
  (p.2, R.wall u p, -R.wall w p)

def energy (R : Reference ν) (u w : Space ν) :=
  ∫ p, F.Φ (state R u w p) ∂cyl ν

theorem invariant [SigmaFinite ν] (a : ℝ) (u w : Space ν) :
    F.energy R (R.move a u) (R.move a w) = F.energy R u w := by
  unfold energy
  rw [← integral_shift ν a (fun p => F.Φ (state R u w p))]
  apply integral_congr_ae
  filter_upwards [R.move_ae a u, R.move_ae a w] with p h k
  unfold state
  rw [h, k]
  rfl

variable (U : Tails R) {u w : Space ν}

include U in
theorem measurable_state (u w : Space ν) : AEMeasurable (state R u w) (cyl ν) :=
  measurable_snd.aemeasurable.prodMk
    ((Anisotropy.meas_wall U u).snd.prodMk (Anisotropy.meas_wall U w).snd.neg)

include U in
theorem integrable (hu : OnSphere R u) (hw : OnSphere R w) :
    Integrable (fun p => F.Φ (state R u w p)) (cyl ν) := by
  have sq (v : Space ν) := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  refine (((sq (U.core + u)).add (sq (U.core + w))).const_mul F.C).mono'
    (F.meas.comp_aemeasurable (measurable_state U u w)).aestronglyMeasurable ?_
  filter_upwards [hu, hw, Anisotropy.offset_ae U u, Anisotropy.offset_ae U w]
    with p hm hn ha hb
  have e := F.taylor p.2 (U.axis p) (-U.axis p) (R.wall u p) (-R.wall w p)
    (U.axis_norm p) (by rw [norm_neg, U.axis_norm]) hm (by rw [norm_neg, hn])
  rw [F.ends _ _ (U.axis_norm p) (U.axis_x p) (U.axis_y p),
    F.grad_end _ _ (U.axis_norm p) (U.axis_x p) (U.axis_y p),
    neg_sub_neg, norm_sub_rev (U.axis p), ha, hb] at e
  simpa [state] using e

/-- A scalar L² majorant for the size of the joint gradient. -/
def magnitude (v : Space ν) : Scalar ν := ((Lp.memLp v).norm).toLp _

theorem magnitude_ae (v : Space ν) : ∀ᵐ p ∂cyl ν, magnitude v p = ‖v p‖ :=
  ((Lp.memLp v).norm).coeFn_toLp

theorem magnitude_norm (v : Space ν) : ‖magnitude v‖ = ‖v‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [magnitude_ae v] with p hp
  simp [hp]

def majorant (U : Tails R) (u w : Space ν) : Scalar ν :=
  magnitude (U.core + u) + magnitude (U.core + w)

theorem grad_le (hu : OnSphere R u) (hw : OnSphere R w) :
    ∀ᵐ p ∂cyl ν, ‖F.G (state R u w p)‖ ≤ F.C * ‖majorant U u w p‖ := by
  filter_upwards [hu, hw, Anisotropy.offset_ae U u, Anisotropy.offset_ae U w,
    magnitude_ae (U.core + u), magnitude_ae (U.core + w),
    Lp.coeFn_add (magnitude (U.core + u)) (magnitude (U.core + w))]
    with p hm hn ha hb hs ht hd
  have e := F.critical p.2 (U.axis p) (R.wall u p) (-R.wall w p) (U.axis_norm p)
    (U.axis_x p) (U.axis_y p) hm (by rw [norm_neg, hn])
  rw [neg_sub_neg, norm_sub_rev (U.axis p), ha, hb] at e
  unfold majorant
  rw [hd, Pi.add_apply, hs, ht, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact e

include U in
theorem grad_mem (hu : OnSphere R u) (hw : OnSphere R w) :
    MemLp (fun p => (F.G (state R u w p)).1) 2 (cyl ν) ∧
    MemLp (fun p => (F.G (state R u w p)).2) 2 (cyl ν) := by
  have h := F.grad_meas.comp_aemeasurable (measurable_state U u w)
  constructor
  · apply (Lp.memLp (majorant U u w)).of_le_mul (c := F.C) h.fst.aestronglyMeasurable
    filter_upwards [F.grad_le U hu hw] with p hp
    exact (norm_fst_le _).trans hp
  · apply (Lp.memLp (majorant U u w)).of_le_mul (c := F.C) h.snd.aestronglyMeasurable
    filter_upwards [F.grad_le U hu hw] with p hp
    exact (norm_snd_le _).trans hp

/-- Physical work against (v,−z) in the chart storing the negative second spin. -/
def variation (R : Reference ν) (u w v z : Space ν) :=
  (∫ p, ⟪(F.G (state R u w p)).1, v p⟫ ∂cyl ν) +
  (∫ p, ⟪(F.G (state R u w p)).2, -z p⟫ ∂cyl ν)

/-- The two physical components of the variational derivative belong to L². -/
def gradient (hu : OnSphere R u) (hw : OnSphere R w) : Space ν × Space ν :=
  ((F.grad_mem U hu hw).1.toLp _, (F.grad_mem U hu hw).2.toLp _)

theorem gradient_ae (hu : OnSphere R u) (hw : OnSphere R w) :
    ∀ᵐ p ∂cyl ν, ((F.gradient U hu hw).1 p, (F.gradient U hu hw).2 p) =
      F.G (state R u w p) := by
  filter_upwards [(F.grad_mem U hu hw).1.coeFn_toLp, (F.grad_mem U hu hw).2.coeFn_toLp]
    with p h k
  exact Prod.ext h k

theorem pairing (hu : OnSphere R u) (hw : OnSphere R w) (v z : Space ν) :
    F.variation R u w v z =
      ⟪(F.gradient U hu hw).1, v⟫ + ⟪(F.gradient U hu hw).2, -z⟫ := by
  rw [variation, L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [F.gradient_ae U hu hw] with p hp
    rw [← hp]
  · apply integral_congr_ae
    filter_upwards [F.gradient_ae U hu hw, Lp.coeFn_neg z] with p hp hz
    rw [← hp, hz, Pi.neg_apply]

theorem gradient_bound (hu : OnSphere R u) (hw : OnSphere R w) :
    ‖F.gradient U hu hw‖ ≤ F.C * (‖U.core + u‖ + ‖U.core + w‖) := by
  have h : ‖majorant U u w‖ ≤ ‖U.core + u‖ + ‖U.core + w‖ := by
    unfold majorant
    exact (norm_add_le _ _).trans (by rw [magnitude_norm, magnitude_norm])
  apply le_trans _ (mul_le_mul_of_nonneg_left h F.nonneg)
  rw [Prod.norm_def]
  apply max_le
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [F.gradient_ae U hu hw, F.grad_le U hu hw] with p hp he
    rw [← hp] at he
    exact (norm_fst_le _).trans he
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [F.gradient_ae U hu hw, F.grad_le U hu hw] with p hp he
    rw [← hp] at he
    exact (norm_snd_le _).trans he

/-- The integrated two-variable Taylor inequality on the affine constraint. -/
theorem remainder {v z : Space ν} (hu : OnSphere R u) (hw : OnSphere R w)
    (hv : OnSphere R v) (hz : OnSphere R z) :
    let g := F.gradient U hu hw
    |F.energy R v z - F.energy R u w - (⟪g.1, v-u⟫ + ⟪g.2, -(z-w)⟫)| ≤
      F.C * (‖v-u‖^2 + ‖z-w‖^2) := by
  intro g
  have h₁ := F.integrable U hv hz
  have h₂ := F.integrable U hu hw
  have i₁ := L2.integrable_inner (𝕜 := ℝ) g.1 (v-u)
  have i₂ := L2.integrable_inner (𝕜 := ℝ) g.2 (z-w)
  have j₁ := L2.integrable_inner (𝕜 := ℝ) (v-u) (v-u)
  have j₂ := L2.integrable_inner (𝕜 := ℝ) (z-w) (z-w)
  rw [energy, energy, ← integral_sub h₁ h₂, inner_neg_right, ← sub_eq_add_neg,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [L2.inner_def]
  rw [← integral_sub i₁ i₂, ← integral_sub (h₁.sub' h₂) (i₁.sub' i₂),
    ← integral_add j₁ j₂, ← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono_ae ((h₁.sub' h₂).sub (i₁.sub' i₂)).abs
    ((j₁.add j₂).const_mul F.C)
  filter_upwards [hu, hw, hv, hz, F.gradient_ae U hu hw, Lp.coeFn_sub v u, Lp.coeFn_sub z w]
    with p hm hn ha hb hg hr hs
  have e := F.taylor p.2 (R.wall u p) (-R.wall w p) (R.wall v p) (-R.wall z p)
    hm (by rw [norm_neg, hn]) ha (by rw [norm_neg, hb])
  have e₁ : R.wall v p - R.wall u p = (v-u) p := by
    rw [hr, Pi.sub_apply]; simp [Reference.wall]
  have e₂ : -R.wall z p - -R.wall w p = -(z-w) p := by
    rw [hs, Pi.sub_apply, neg_sub_neg, neg_sub]
    simp [Reference.wall]
  change (g.1 p, g.2 p) = (F.G (p.2, R.wall u p, -R.wall w p)) at hg
  rw [e₁, e₂, ← hg, inner_neg_right, ← sub_eq_add_neg, norm_neg] at e
  simp only [Pi.sub_apply, Pi.add_apply, real_inner_self_eq_norm_sq]
  exact e

end Density

end MicromagneticDynamicsLaw.FerriJoint
