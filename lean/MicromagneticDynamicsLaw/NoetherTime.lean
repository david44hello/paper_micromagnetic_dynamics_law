-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherLaw

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Absolute continuity and the integrated time chain rule. -/

open Set
open scoped Interval NNReal

variable {a b : ℝ}

section AC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : ℝ → E}

omit [InnerProductSpace ℝ E] in
theorem ac_square (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖u t‖ ^ 2) a b := by
  have h : AbsolutelyContinuousOnInterval (fun t => ‖u t‖) a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hu
  simp only [sq]
  exact h.mul h

theorem ac_pair (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪u t, v t⟫) a b := by
  have h := (((ac_square (hu.add hv)).sub (ac_square hu)).sub (ac_square hv)).const_mul
    (1/2 : ℝ)
  apply h.congr
  intro t _
  simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq_real]
  ring

theorem ac_fixed (w : E) (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪w, u t⟫) a b :=
  (innerSL ℝ w).lipschitzWith.comp_absolutelyContinuousOnInterval hu

end AC

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {R : Reference ν}
variable {u : ℝ → Field ν} {g : ℝ → Gradient ν}

namespace Anisotropy

/-- The anisotropy functional is Lipschitz on bounded L² subsets
of the affine unit-sphere constraint. -/
theorem energy_lipschitz (F : Anisotropy S) (T : Tails R) (B : ℝ) :
    LipschitzOnWith (|F.C| * (‖T.core‖ + 3 * |B|)).toNNReal (F.energy R)
      {w | OnSphere R w ∧ ‖w‖ ≤ B} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro v hv w hw
  have hm := F.gradient_mem T hw.1
  let q := hm.toLp _
  have hq : ‖q‖ ≤ |F.C| * (‖T.core‖ + |B|) := by
    have h : ‖q‖ ≤ F.C * ‖T.core + w‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hm.coeFn_toLp, hw.1, offset_ae T w] with p hp h₁ h₂
      have e := F.lipschitz p.2 (T.axis p) _ (T.axis_norm p) h₁
      rw [(F.pole p.2 (T.axis p) (T.axis_norm p) (T.axis_x p) (T.axis_y p)).2,
        sub_zero, h₂] at e
      change q p = _ at hp
      rw [hp]
      exact e
    exact h.trans (mul_le_mul (le_abs_self _) ((norm_add_le _ _).trans
      (add_le_add le_rfl (hw.2.trans (le_abs_self B)))) (norm_nonneg _) (abs_nonneg _))
  have he : |F.energy R v - F.energy R w - ⟪q, v-w⟫| ≤ F.C * ‖v-w‖^2 := by
    apply integral_remainder (F.integrable T hv.1) (F.integrable T hw.1)
    filter_upwards [hm.coeFn_toLp, hv.1, hw.1] with p hp h₁ h₂
    have e := F.remainder p.2 _ _ h₂ h₁
    have eq : R.wall v p - R.wall w p = v p - w p := by simp [Reference.wall]
    rw [eq] at e
    change q p = _ at hp
    rw [hp]
    exact e
  have hd : ‖v-w‖ ≤ 2 * |B| := by
    have h := norm_sub_le v w
    linarith [hv.2, hw.2, le_abs_self B]
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc
    _ ≤ |F.energy R v - F.energy R w - ⟪q, v-w⟫| + |⟪q, v-w⟫| := by
      simpa using abs_add_le (F.energy R v - F.energy R w - ⟪q, v-w⟫) ⟪q, v-w⟫
    _ ≤ |F.C| * (2 * |B| * ‖v-w‖) + |F.C| * (‖T.core‖ + |B|) * ‖v-w‖ := by
      apply add_le_add
      · apply he.trans
        rw [sq]
        exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
          (by positivity) (abs_nonneg _)
      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    _ = _ := by ring

theorem ac (F : Anisotropy S) (T : Tails R) (hu : AbsolutelyContinuousOnInterval u a b)
    (hs : ∀ t ∈ uIcc a b, OnSphere R (u t)) :
    AbsolutelyContinuousOnInterval (fun t => F.energy R (u t)) a b := by
  obtain ⟨B, hB⟩ := hu.exists_bound
  exact (F.energy_lipschitz T B).comp_absolutelyContinuousOnInterval
    (fun t ht => ⟨hs t ht, hB t ht⟩) hu

end Anisotropy

theorem Tails.ac_reference (T : Tails R) (hu : AbsolutelyContinuousOnInterval u a b)
    (hs : ∀ t ∈ uIcc a b, OnSphere R (u t)) :
    AbsolutelyContinuousOnInterval (fun t => R.pair (u t)) a b := by
  have hw : AbsolutelyContinuousOnInterval (fun t => weight T.b (u t)) a b :=
    (weight (E := Spin) T.b).lipschitzWith.comp_absolutelyContinuousOnInterval hu
  exact ((ac_fixed T.residual hu).sub ((ac_pair hw hu).const_mul (1/2 : ℝ))).congr
    (fun t ht => (T.pair_eq (hs t ht)).symm)

theorem Exchange.ac (A : Exchange ν)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b) :
    AbsolutelyContinuousOnInterval (fun t => A.energy (g t)) a b := by
  have h (i : Fin 3) : AbsolutelyContinuousOnInterval
      (fun t => ⟪weight A.coeff (g t i), g t i⟫) a b :=
    ac_pair ((weight (E := Spin) A.coeff).lipschitzWith.comp_absolutelyContinuousOnInterval (hg i)) (hg i)
  simp only [energy, Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem Tails.ac_chiral (T : Tails R) (Di Db : ℝ) (hu : AbsolutelyContinuousOnInterval u a b)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b) :
    AbsolutelyContinuousOnInterval (fun t => T.chiral Di Db (u t) (g t)) a b := by
  have hc : AbsolutelyContinuousOnInterval (fun t => T.core + u t) a b :=
    (isometry_add_left T.core).lipschitzWith.comp_absolutelyContinuousOnInterval hu
  have x (i : Fin 3) : AbsolutelyContinuousOnInterval (fun t => T.transverse i (u t)) a b :=
    (component i).lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have d (i j : Fin 3) :
      AbsolutelyContinuousOnInterval (fun t => component j (g t i)) a b :=
    (component j).lipschitzWith.comp_absolutelyContinuousOnInterval (hg i)
  have hi := ((ac_pair (x 0) (d 0 2)).add (ac_pair (x 1) (d 1 2))).const_mul (-2 * Di)
  have hb := ((((ac_pair (x 0) (d 1 2)).sub (ac_pair (x 1) (d 0 2))).const_mul 2).add
    ((ac_pair (x 1) (d 2 0)).sub (ac_pair (x 0) (d 2 1)))).const_mul Db
  exact hi.add hb

namespace Film

variable [SigmaFinite ν] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (F : Film ν K)

/-- Absolute continuity needs only AC of the four L² components and
the pointwise sphere constraint along the interval. -/
theorem ac (hu : AbsolutelyContinuousOnInterval u a b)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b)
    (hs : ∀ t ∈ uIcc a b, OnSphere F.R (u t)) :
    AbsolutelyContinuousOnInterval (fun t => F.energy (u t) (g t)) a b := by
  have h := ac_square (F.D.P.lipschitzWith.comp_absolutelyContinuousOnInterval hu)
  have hd := (h.const_mul (F.μ₀ * F.M^2 / 2)).sub
    ((F.T.ac_reference hu hs).const_mul (F.μ₀ * F.M))
  exact (((F.A.ac hg).add (F.Φ.ac F.T hu hs)).add (F.T.ac_chiral F.Di F.Db hu hg)).add hd

variable [CompleteSpace K]

/-- Integrated weak chain rule. The time Sobolev representative and
its a.e. strong derivative in the H¹ graph are explicit inputs. -/
theorem time_balance (hab : a < b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hg : ∀ i, AbsolutelyContinuousOnInterval (fun t => g t i) a b)
    (hs : ∀ t ∈ Icc a b, OnSphere F.R (u t))
    (v : ℝ → Field ν) (k : ℝ → Gradient ν) (force : ℝ → ℝ × S → Spin)
    (tests : Set (Scalar ν × (Fin 3 → Scalar ν)))
    (h : ∀ᵐ t, t ∈ Ioo a b → StrongDerivative u g (v t) (k t) t ∧
      H1 tests (v t) (k t) ∧ F.WeakRobin tests (u t) (g t) (force t)) :
    (∫ t in a..b, ∫ p, ⟪force t p, v t p⟫ ∂cyl ν) =
      F.energy (u b) (g b) - F.energy (u a) (g a) := by
  have ha := F.ac hu hg (by rwa [uIcc_of_le hab.le])
  rw [← ha.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by simp [ae_iff]
  filter_upwards [h, hne] with t ht htb
  rw [uIoc_of_le hab.le]
  intro hmem
  have hm : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
  obtain ⟨hd, hv, hw⟩ := ht hm
  have he : ∀ᶠ s in 𝓝 t, OnSphere F.R (u s) :=
    Eventually.mono (Icc_mem_nhds hm.1 hm.2) hs
  exact (F.chain_rule hd he hv hw).deriv.symm

end Film

end MicromagneticDynamicsLaw.Noether
