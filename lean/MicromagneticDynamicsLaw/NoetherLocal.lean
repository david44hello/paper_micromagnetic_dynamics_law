-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherVariation

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Exchange with a bounded measurable coefficient and the two DMI
functionals in their divergence-free L² forms. Indices 0,1,2 denote
x,y,z. The first gradient index is the direction of differentiation. -/

open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

abbrev Gradient (ν : Measure S) := Fin 3 → Field ν

def moveGrad [SigmaFinite ν] (a : ℝ) (g : Gradient ν) : Gradient ν :=
  fun i => translate ν a (g i)

@[simp] theorem moveGrad_zero [SigmaFinite ν] (g : Gradient ν) : moveGrad 0 g = g := by
  funext i
  exact translate_zero _

/-- A transverse coefficient and its essentially bounded realization. -/
structure Exchange (ν : Measure S) where
  A : S → ℝ
  coeff : Lp ℝ ∞ (cyl ν)
  eq : ∀ᵐ p ∂cyl ν, coeff p = A p.2

namespace Exchange

variable (A : Exchange ν)

def energy (g : Gradient ν) : ℝ := ∑ i, ⟪weight A.coeff (g i), g i⟫

def variation (g k : Gradient ν) : ℝ := ∑ i, 2 * ⟪weight A.coeff (g i), k i⟫

theorem integral_weight (u v : Field ν) :
    Integrable (fun p => A.A p.2 * ⟪u p, v p⟫) (cyl ν) ∧
    ⟪weight A.coeff u, v⟫ = ∫ p, A.A p.2 * ⟪u p, v p⟫ ∂cyl ν := by
  have e : (fun p => ⟪weight A.coeff u p, v p⟫) =ᵐ[cyl ν]
      (fun p => A.A p.2 * ⟪u p, v p⟫) := by
    filter_upwards [weight_ae A.coeff u, A.eq] with p h k
    rw [h, k, real_inner_smul_left]
  exact ⟨(L2.integrable_inner _ _).congr e, integral_congr_ae e⟩

theorem energy_eq (g : Gradient ν) : A.energy g =
    ∫ p, A.A p.2 * (∑ i, ‖g i p‖^2) ∂cyl ν := by
  simp_rw [Finset.mul_sum, ← real_inner_self_eq_norm_sq]
  rw [integral_finsetSum _ (fun i _ => (A.integral_weight (g i) (g i)).1)]
  exact Finset.sum_congr rfl fun i _ => (A.integral_weight (g i) (g i)).2

theorem variation_eq (g k : Gradient ν) : A.variation g k =
    ∫ p, 2 * A.A p.2 * (∑ i, ⟪g i p, k i p⟫) ∂cyl ν := by
  simp_rw [mul_assoc, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    ((A.integral_weight (g i) (k i)).1.const_mul (2 : ℝ)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, (A.integral_weight _ _).2]

theorem invariant [SigmaFinite ν] (a : ℝ) (g : Gradient ν) :
    A.energy (moveGrad a g) = A.energy g := by
  apply Finset.sum_congr rfl
  intro i _
  rw [(A.integral_weight _ _).2, (A.integral_weight _ _).2,
    ← integral_shift ν a (fun p => A.A p.2 * ⟪g i p, g i p⟫)]
  apply integral_congr_ae
  filter_upwards [translate_ae a (g i)] with p hp
  unfold moveGrad
  rw [hp]
  rfl

theorem deriv {g : ℝ → Gradient ν} {k : Gradient ν} {t : ℝ}
    (hg : ∀ i, HasDerivAt (fun s => g s i) (k i) t) :
    HasDerivAt (fun s => A.energy (g s)) (A.variation (g t) k) t :=
  HasDerivAt.fun_sum fun i _ => deriv_weight _ (hg i)

end Exchange

abbrev Scalar (ν : Measure S) := Lp ℝ 2 (cyl ν)

def component (i : Fin 3) : Field ν →L[ℝ] Scalar ν :=
  (EuclideanSpace.proj i).compLpL 2 (cyl ν)

theorem lift_ae (L : Spin →L[ℝ] ℝ) (u : Field ν) :
    ∀ᵐ p ∂cyl ν, L.compLpL 2 (cyl ν) u p = L (u p) :=
  L.coeFn_compLp u

theorem component_ae (i : Fin 3) (u : Field ν) :
    ∀ᵐ p ∂cyl ν, component i u p = u p i :=
  lift_ae (EuclideanSpace.proj i) u

theorem component_shift [SigmaFinite ν] (a : ℝ) (i : Fin 3) (u : Field ν) :
    component i (translate ν a u) = translate ν a (component i u) := by
  apply Lp.ext
  filter_upwards [component_ae i (translate ν a u), translate_ae a u,
    translate_ae a (component i u), (shift_mp ν a).quasiMeasurePreserving.ae (component_ae i u)]
    with p h k l m
  rw [h, k, l, m]

/-- The exact L² forms after removal of the planar divergence terms.
The arguments x,y are the first two components of the full wall m. -/
def dmi (Di Db : ℝ) (x y : Scalar ν) (g : Gradient ν) : ℝ :=
  -2 * Di * (⟪x, component 2 (g 0)⟫ + ⟪y, component 2 (g 1)⟫) +
  Db * (2 * (⟪x, component 2 (g 1)⟫ - ⟪y, component 2 (g 0)⟫) +
    (⟪y, component 0 (g 2)⟫ - ⟪x, component 1 (g 2)⟫))

theorem dmi_invariant [SigmaFinite ν] (Di Db a : ℝ) (x y : Scalar ν) (g : Gradient ν) :
    dmi Di Db (translate ν a x) (translate ν a y) (moveGrad a g) = dmi Di Db x y g := by
  simp only [dmi, moveGrad, component_shift, LinearIsometry.inner_map_map]

theorem deriv_component {u : ℝ → Field ν} {v : Field ν} {t : ℝ} (i : Fin 3)
    (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => component i (u s)) (component i v) t :=
  (component i).hasFDerivAt.comp_hasDerivAt t hu

theorem deriv_dmi (Di Db : ℝ) {x y : ℝ → Scalar ν} {g : ℝ → Gradient ν}
    {v w : Scalar ν} {k : Gradient ν} {t : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y w t)
    (hg : ∀ i, HasDerivAt (fun s => g s i) (k i) t) :
    HasDerivAt (fun s => dmi Di Db (x s) (y s) (g s))
      (dmi Di Db v w (g t) + dmi Di Db (x t) (y t) k) t := by
  have dx := deriv_component 2 (hg 0)
  have dy := deriv_component 2 (hg 1)
  have hi := ((hx.inner ℝ dx).add (hy.inner ℝ dy)).const_mul (-2 * Di)
  have hb := ((((hx.inner ℝ dy).sub (hy.inner ℝ dx)).const_mul 2).add
    ((hy.inner ℝ (deriv_component 0 (hg 2))).sub
      (hx.inner ℝ (deriv_component 1 (hg 2))))).const_mul Db
  refine (hi.add hb).congr_deriv ?_
  unfold dmi
  ring

namespace Tails

variable {R : Reference ν} (T : Tails R)

/-- Only the transverse components are taken from the localized field
m-axis = core+u. -/
def transverse (i : Fin 3) (u : Field ν) : Scalar ν := component i (T.core + u)

theorem transverse_ae (i : Fin 3) (hi : i = 0 ∨ i = 1) (u : Field ν) :
    ∀ᵐ p ∂cyl ν, T.transverse i u p = R.wall u p i := by
  filter_upwards [Anisotropy.offset_ae T u, component_ae i (T.core + u)] with p h k
  unfold transverse
  rw [k, ← h]
  rcases hi with rfl | rfl
  · simp [T.axis_x]
  · simp [T.axis_y]

theorem transverse_shift [SigmaFinite ν] (i : Fin 3) (hi : i = 0 ∨ i = 1)
    (a : ℝ) (u : Field ν) :
    T.transverse i (R.move a u) = translate ν a (T.transverse i u) := by
  apply Lp.ext
  filter_upwards [T.transverse_ae i hi (R.move a u), R.move_ae a u,
    translate_ae a (T.transverse i u),
    (shift_mp ν a).quasiMeasurePreserving.ae (T.transverse_ae i hi u)] with p h k l m
  rw [h, k, l, m]

def chiral (Di Db : ℝ) (u : Field ν) (g : Gradient ν) : ℝ :=
  dmi Di Db (T.transverse 0 u) (T.transverse 1 u) g

def chiralVariation (Di Db : ℝ) (u : Field ν) (g : Gradient ν) (v : Field ν)
    (k : Gradient ν) : ℝ :=
  dmi Di Db (component 0 v) (component 1 v) g + T.chiral Di Db u k

theorem chiral_invariant [SigmaFinite ν] (Di Db a : ℝ) (u : Field ν) (g : Gradient ν) :
    T.chiral Di Db (R.move a u) (moveGrad a g) = T.chiral Di Db u g := by
  unfold chiral
  rw [T.transverse_shift 0 (.inl rfl), T.transverse_shift 1 (.inr rfl), dmi_invariant]

theorem deriv_chiral (Di Db : ℝ) {u : ℝ → Field ν} {v : Field ν} {g : ℝ → Gradient ν}
    {k : Gradient ν} {t : ℝ} (hu : HasDerivAt u v t)
    (hg : ∀ i, HasDerivAt (fun s => g s i) (k i) t) :
    HasDerivAt (fun s => T.chiral Di Db (u s) (g s))
      (T.chiralVariation Di Db (u t) (g t) v k) t :=
  deriv_dmi Di Db (deriv_component 0 (hu.const_add T.core))
    (deriv_component 1 (hu.const_add T.core)) hg

end Tails

end MicromagneticDynamicsLaw.Noether
