-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Translations on a cylinder, an orthogonal projection, and a reference wall. -/

abbrev Spin := EuclideanSpace ℝ (Fin 3)

variable {S : Type*} [MeasurableSpace S]

/-- Volume on the cylinder with transverse measure ν. -/
abbrev cyl (ν : Measure S) : Measure (ℝ × S) := volume.prod ν

abbrev Field (ν : Measure S) := Lp Spin 2 (cyl ν)

def shift (a : ℝ) : (ℝ × S) ≃ᵐ (ℝ × S) :=
  (MeasurableEquiv.addRight a).prodCongr (MeasurableEquiv.refl _)

def flipX : (ℝ × S) ≃ᵐ (ℝ × S) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl _)

@[simp] theorem shift_apply (a : ℝ) (p : ℝ × S) : shift a p = (p.1 + a, p.2) := rfl
@[simp] theorem flipX_apply (p : ℝ × S) : flipX p = (-p.1, p.2) := rfl

variable (ν : Measure S) [SigmaFinite ν]

theorem shift_mp (a : ℝ) : MeasurePreserving (shift a) (cyl ν) (cyl ν) :=
  (measurePreserving_add_right (volume : Measure ℝ) a).prod (MeasurePreserving.id ν)

theorem flipX_mp : MeasurePreserving flipX (cyl ν) (cyl ν) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id ν)

theorem integral_shift (a : ℝ) (f : ℝ × S → ℝ) :
    (∫ p, f (shift a p) ∂cyl ν) = ∫ p, f p ∂cyl ν :=
  (shift_mp ν a).integral_comp' f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pullback by (x,s) ↦ (x+a,s), as an isometry on actual L² classes. -/
def translate (a : ℝ) : Lp E 2 (cyl ν) →ₗᵢ[ℝ] Lp E 2 (cyl ν) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (shift_mp ν a)

variable {ν}

theorem translate_ae (a : ℝ) (u : Lp E 2 (cyl ν)) :
    ∀ᵐ p ∂cyl ν, translate ν a u p = u (shift a p) :=
  Lp.coeFn_compMeasurePreserving u (shift_mp ν a)

@[simp] theorem translate_zero (u : Lp E 2 (cyl ν)) : translate ν 0 u = u := by
  apply Lp.ext
  filter_upwards [translate_ae 0 u] with p hp
  simpa using hp

theorem translate_add (a b : ℝ) (u : Lp E 2 (cyl ν)) :
    translate ν a (translate ν b u) = translate ν (a+b) u := by
  apply Lp.ext
  filter_upwards [translate_ae a (translate ν b u), translate_ae (a+b) u,
    (shift_mp ν a).quasiMeasurePreserving.ae (translate_ae b u)] with p hp hq hr
  rw [hp, hq, hr]
  simp [add_assoc]

section Projection

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A symmetry preserving a subspace in both directions commutes with its
orthogonal projection. -/
theorem project_commute (W : Submodule ℝ K) [W.HasOrthogonalProjection]
    (U V : K →ₗᵢ[ℝ] K) (hinv : ∀ w, U (V w) = w)
    (hu : ∀ w ∈ W, U w ∈ W) (hv : ∀ w ∈ W, V w ∈ W) (u : K) :
    W.starProjection (U u) = U (W.starProjection u) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hu _ (W.orthogonalProjectionOnto u).property)
  intro w hw
  rw [← map_sub, ← hinv w, U.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _ (hv w hw)

end Projection


/-- We require L² only for increments of the reference. The signed z
profile is odd, and the reference stray field has zero y component and
odd z component. These are parity inputs to the integral computation. -/
structure Reference (ν : Measure S) where
  r : ℝ × S → Spin
  H : ℝ × S → Spin
  step : ℝ → Field ν
  step_eq : ∀ a, ∀ᵐ p ∂cyl ν, step a p = r (shift a p) - r p
  step_int : ∀ a, Integrable (step a) (cyl ν)
  r_x : ∀ p, r p 0 = 0
  r_z : ∀ p, r (flipX p) 2 = -r p 2
  H_y : ∀ᵐ p ∂cyl ν, H p 1 = 0
  H_z : ∀ᵐ p ∂cyl ν, H (flipX p) 2 = -H p 2
  H_meas : AEStronglyMeasurable H (cyl ν)
  bound : ℝ
  H_bdd : ∀ᵐ p ∂cyl ν, ‖H p‖ ≤ bound

namespace Reference

variable (R : Reference ν)

def wall (u : Field ν) (p : ℝ × S) : Spin := R.r p + u p

def move (a : ℝ) (u : Field ν) : Field ν :=
  translate ν a u + R.step a

theorem move_ae (a : ℝ) (u : Field ν) :
    ∀ᵐ p ∂cyl ν, R.wall (R.move a u) p = R.wall u (shift a p) := by
  filter_upwards [Lp.coeFn_add (translate ν a u) (R.step a), R.step_eq a, translate_ae a u]
    with p hp hq hr
  unfold wall move
  rw [hp, Pi.add_apply, hq, hr]
  abel

@[simp] theorem move_zero (u : Field ν) : R.move 0 u = u := by
  apply Lp.ext
  filter_upwards [R.move_ae 0 u] with p hp
  simpa [wall] using hp

theorem move_add (a b : ℝ) (u : Field ν) : R.move a (R.move b u) = R.move (a+b) u := by
  apply Lp.ext
  filter_upwards [R.move_ae a (R.move b u), R.move_ae (a+b) u,
    (shift_mp ν a).quasiMeasurePreserving.ae (R.move_ae b u)] with p hp hq hr
  rw [hr] at hp
  apply add_left_cancel (a := R.r p)
  change R.wall _ p = R.wall _ p
  rw [hp, hq]
  simp [add_assoc]

theorem translate_int (a : ℝ) {u : Field ν} (hu : Integrable u (cyl ν)) :
    Integrable (translate ν a u) (cyl ν) :=
  ((shift_mp ν a).integrable_comp hu.aestronglyMeasurable).2 hu |>.congr
    (EventuallyEq.symm (translate_ae a u))

theorem move_int (a : ℝ) {u : Field ν} (hu : Integrable u (cyl ν)) :
    Integrable (R.move a u) (cyl ν) :=
  ((translate_int a hu).add (R.step_int a)).congr (Lp.coeFn_add _ _).symm

omit [SigmaFinite ν] in
theorem pair_int {u : Field ν} (hu : Integrable u (cyl ν)) :
    Integrable (fun p => ⟪R.H p, u p⟫) (cyl ν) := by
  refine (hu.norm.const_mul R.bound).mono' (R.H_meas.inner hu.aestronglyMeasurable) ?_
  filter_upwards [R.H_bdd] with p hp
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

def pair (u : Field ν) : ℝ := ∫ p, ⟪R.H p, u p⟫ ∂cyl ν

omit [SigmaFinite ν] in
theorem pair_add {u v : Field ν} (hu : Integrable u (cyl ν)) (hv : Integrable v (cyl ν)) :
    R.pair (u+v) = R.pair u + R.pair v := by
  unfold pair
  rw [← integral_add (R.pair_int hu) (R.pair_int hv)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u v] with p hp
  rw [hp, Pi.add_apply, inner_add_right]

/-- Simultaneous reflection of the field and the reference profile. -/
theorem reflect_pair : ∀ᵐ p ∂cyl ν, ∀ q, ⟪R.H (flipX p), R.r (flipX q)⟫ = ⟪R.H p, R.r q⟫ := by
  filter_upwards [R.H_y, R.H_z, (flipX_mp ν).quasiMeasurePreserving.ae R.H_y] with p h k l
  intro q
  simp [PiLp.inner_apply, Fin.sum_univ_succ, -flipX_apply, R.r_x, R.r_z, h, k, l]


/-- Substitution x ↦ -x-a flips the sign of the reference work. -/
theorem reflected_step (a : ℝ) :
    (∫ p, ⟪R.H (shift a p), R.step a p⟫ ∂cyl ν) = -R.pair (R.step a) := by
  let j := (shift (S := S) a).trans flipX
  have hm : MeasurePreserving j (cyl ν) (cyl ν) := (flipX_mp ν).comp (shift_mp ν a)
  unfold pair
  rw [← hm.integral_comp' (fun p => ⟪R.H p, R.step a p⟫), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [R.step_eq a, hm.quasiMeasurePreserving.ae (R.step_eq a),
    (shift_mp ν a).quasiMeasurePreserving.ae R.reflect_pair] with p h k l
  have e : shift a (flipX (shift a p)) = flipX p := by
    simp [neg_add_rev]
  change R.step a (flipX (shift a p)) = _ at k
  change ⟪_, _⟫ = -⟪R.H (flipX (shift a p)), R.step a (flipX (shift a p))⟫
  change _ = R.r (shift a (flipX (shift a p))) - R.r (flipX (shift a p)) at k
  rw [h, k, e, inner_sub_right, inner_sub_right, l, l]
  ring

end Reference

/-- A Hilbert exterior with the zero extension Z, its translations U,
and the subspace W of gradients. Commutation of the projection follows
from invariance of the subspace. -/
structure Exterior (ν : Measure S) [SigmaFinite ν] (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  Z : Field ν →L[ℝ] K
  U : ℝ → K →ₗᵢ[ℝ] K
  inverse : ∀ a w, U a (U (-a) w) = w
  extend_shift : ∀ a u, Z (translate ν a u) = U a (Z u)
  W : Submodule ℝ K
  proj : W.HasOrthogonalProjection
  stable : ∀ a w, w ∈ W → U a w ∈ W

namespace Exterior

attribute [instance] proj

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (D : Exterior ν K)

def P : Field ν →L[ℝ] K := D.W.starProjection.comp D.Z

def interior : Field ν →L[ℝ] Field ν := D.Z.adjoint.comp D.P

omit [CompleteSpace K] in
theorem P_shift (a : ℝ) (u : Field ν) : D.P (translate ν a u) = D.U a (D.P u) := by
  change D.W.starProjection (D.Z _) = _
  rw [D.extend_shift]
  exact project_commute _ _ _ (D.inverse a) (D.stable a) (D.stable (-a)) (D.Z u)

theorem interior_pair (u v : Field ν) : ⟪D.interior u, v⟫ = ⟪D.P u, D.P v⟫ := by
  change ⟪D.Z.adjoint (D.P u), v⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left]
  apply sub_eq_zero.mp
  rw [← inner_sub_right, real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero _ _ (D.W.orthogonalProjectionOnto (D.Z u)).property

variable (R : Reference ν) (M : ℝ)

/-- The interior change of reference field is the restricted projected
increment multiplied by -M. The slab construction derives this identity
from the exterior weak equation and finite-energy gradient differences. -/
def Covariant : Prop :=
  ∀ a, ∀ᵐ p ∂cyl ν, R.H (shift a p) = R.H p - M • D.interior (R.step a) p

theorem shifted_pair (hc : D.Covariant R M) (a : ℝ) (v : Field ν)
    (hv : Integrable v (cyl ν)) :
    (∫ p, ⟪R.H (shift a p), v p⟫ ∂cyl ν) =
    R.pair v - M * ⟪D.P (R.step a), D.P v⟫ := by
  rw [← D.interior_pair, L2.inner_def, ← integral_const_mul]
  unfold Reference.pair
  rw [← integral_sub (R.pair_int hv)
    ((L2.integrable_inner (𝕜 := ℝ) (D.interior (R.step a)) v).const_mul M)]
  apply integral_congr_ae
  filter_upwards [hc a] with p h
  rw [h, inner_sub_left, real_inner_smul_left]

/-- The full excess stray energy in the affine chart m = r + u. -/
def stray (μ₀ : ℝ) (u : Field ν) : ℝ :=
  μ₀ * M^2 / 2 * ‖D.P u‖^2 - μ₀ * M * R.pair u

theorem stray_cocycle (hc : D.Covariant R M) (μ₀ a : ℝ) (u : Field ν)
    (hu : Integrable u (cyl ν)) :
    D.stray R M μ₀ (R.move a u) = D.stray R M μ₀ u + D.stray R M μ₀ (R.step a) := by
  have h := D.shifted_pair R M hc a (translate ν a u) (Reference.translate_int a hu)
  have e : R.pair u = R.pair (translate ν a u) - M * ⟪D.P (R.step a), D.P (translate ν a u)⟫ := by
    rw [← h]
    unfold Reference.pair
    rw [← integral_shift ν a (fun p => ⟪R.H p, u p⟫)]
    apply integral_congr_ae
    filter_upwards [translate_ae a u] with p hp
    rw [hp]
  unfold stray Reference.move
  rw [R.pair_add (Reference.translate_int a hu) (R.step_int a), e, map_add,
    norm_add_sq_real, real_inner_comm (D.P (translate ν a u)), D.P_shift,
    LinearIsometry.norm_map]
  ring

theorem stray_reference (hc : D.Covariant R M) (μ₀ a : ℝ) :
    D.stray R M μ₀ (R.step a) = 0 := by
  have h := D.shifted_pair R M hc a (R.step a) (R.step_int a)
  rw [R.reflected_step, real_inner_self_eq_norm_sq] at h
  unfold stray
  linear_combination μ₀ * M / 2 * h

theorem stray_invariant (hc : D.Covariant R M) (μ₀ a : ℝ) (u : Field ν)
    (hu : Integrable u (cyl ν)) :
    D.stray R M μ₀ (R.move a u) = D.stray R M μ₀ u := by
  rw [D.stray_cocycle R M hc μ₀ a u hu, D.stray_reference R M hc, add_zero]

end Exterior

end MicromagneticDynamicsLaw.Noether
