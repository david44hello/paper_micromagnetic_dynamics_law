-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.NoetherSobolev

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Noether

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-! Simultaneous translations of a pair of walls with opposite ends.
Store the two spins as n₁ = m₁ and n₂ = -m₂. Thus nᵢ = r + uᵢ,
gᵢ = ∇nᵢ and the physical tangent variations are (v₁,-v₂).
The second anisotropy is pulled back by the antipodal map.
The reference field in this section has unit source strength. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The simultaneous translation principle for an arbitrary space of
states. It applies to a pair of states and to constraint manifolds since
it uses only the derivative of the energy along the orbit. -/
theorem orbit_work {X : Type*} (E : X → ℝ) (T : ℝ → X → X) (x : X) {W : ℝ}
    (hi : ∀ a, E (T a x) = E x)
    (hd : HasDerivAt (fun a => E (T a x)) W 0) : W = 0 :=
  hd.unique ((hasDerivAt_const (0 : ℝ) (E x)).congr_of_eventuallyEq (.of_forall hi))

namespace Exterior

variable (D : Exterior ν K) (R : Reference ν)

theorem moved_pair (hc : D.Covariant R 1) (a : ℝ) (u : Field ν)
    (hu : Integrable u (cyl ν)) :
    R.pair (R.move a u) =
      R.pair u + ⟪D.P (R.step a), D.P (translate ν a u)⟫ + R.pair (R.step a) := by
  have h := D.shifted_pair R 1 hc a (translate ν a u) (Reference.translate_int a hu)
  have e : (∫ p, ⟪R.H (shift a p), translate ν a u p⟫ ∂cyl ν) = R.pair u := by
    unfold Reference.pair
    rw [← integral_shift ν a (fun p => ⟪R.H p, u p⟫)]
    apply integral_congr_ae
    filter_upwards [translate_ae a u] with p hp
    rw [hp]
  rw [e, one_mul] at h
  unfold Reference.move
  rw [R.pair_add (Reference.translate_int a hu) (R.step_int a), h, sub_add_cancel]

/-- The quadratic form of the total magnetization perturbation. -/
def totalSource (M N : ℝ) (u w : Field ν) : Field ν := M • u - N • w

def jointStray (M N μ₀ : ℝ) (u w : Field ν) : ℝ :=
  μ₀ / 2 * ‖D.P (totalSource M N u w)‖^2 -
  μ₀ * (M-N) * (M * R.pair u - N * R.pair w)

def jointWork (M N μ₀ : ℝ) (u w v z : Field ν) : ℝ :=
  μ₀ * ⟪D.P (totalSource M N u w), D.P (totalSource M N v z)⟫ -
  μ₀ * (M-N) * (M * R.pair v - N * R.pair z)

omit [CompleteSpace K] in
theorem moved_source (M N a : ℝ) (u w : Field ν) :
    totalSource M N (R.move a u) (R.move a w) =
      translate ν a (totalSource M N u w) + (M-N) • R.step a := by
  unfold totalSource Reference.move
  rw [map_sub, map_smul, map_smul, smul_add, smul_add, sub_smul]
  abel

theorem joint_invariant (hc : D.Covariant R 1) (M N μ₀ a : ℝ) (u w : Field ν)
    (hu : Integrable u (cyl ν)) (hw : Integrable w (cyl ν)) :
    D.jointStray R M N μ₀ (R.move a u) (R.move a w) = D.jointStray R M N μ₀ u w := by
  have h := D.shifted_pair R 1 hc a (R.step a) (R.step_int a)
  rw [R.reflected_step, real_inner_self_eq_norm_sq, one_mul] at h
  have he : ‖D.P (R.step a)‖^2 = 2 * R.pair (R.step a) := by linarith
  have hi : ⟪D.P (translate ν a (totalSource M N u w)), D.P (R.step a)⟫ =
      M * ⟪D.P (R.step a), D.P (translate ν a u)⟫ -
        N * ⟪D.P (R.step a), D.P (translate ν a w)⟫ := by
    rw [real_inner_comm]
    simp only [totalSource, map_sub, map_smul, inner_sub_right, real_inner_smul_right]
  have hn : ‖D.P (translate ν a (totalSource M N u w))‖ = ‖D.P (totalSource M N u w)‖ := by
    rw [D.P_shift, LinearIsometry.norm_map]
  unfold jointStray
  rw [moved_source, map_add, map_smul, norm_add_sq_real, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, he, real_inner_smul_right, hi, hn,
    D.moved_pair R hc a u hu, D.moved_pair R hc a w hw]
  ring

omit [CompleteSpace K] in
theorem joint_deriv (T : Tails R) (M N μ₀ : ℝ) {u w : ℝ → Field ν}
    {v z : Field ν} {t : ℝ} (hu : HasDerivAt u v t) (hw : HasDerivAt w z t)
    (hs : ∀ᶠ s in 𝓝 t, OnSphere R (u s)) (hr : ∀ᶠ s in 𝓝 t, OnSphere R (w s)) :
    HasDerivAt (fun s => D.jointStray R M N μ₀ (u s) (w s))
      (D.jointWork R M N μ₀ (u t) (w t) v z) t := by
  have h : HasDerivAt (fun s => totalSource M N (u s) (w s)) (totalSource M N v z) t :=
    (hu.const_smul M).sub (hw.const_smul N)
  have hp := (D.P.hasFDerivAt.comp_hasDerivAt t h).norm_sq.const_mul (μ₀ / 2)
  have hq := (((T.deriv_pair hu hs (tangent_of_deriv hu hs)).const_mul M).sub
    ((T.deriv_pair hw hr (tangent_of_deriv hw hr)).const_mul N)).const_mul (μ₀ * (M-N))
  refine (hp.sub hq).congr_deriv ?_
  simp only [Function.comp_apply, jointWork]
  ring

end Exterior

namespace Exchange

variable (A : Exchange ν)

def mixed (g h : Gradient ν) : ℝ := ∑ i, ⟪weight A.coeff (g i), h i⟫

theorem mixed_invariant (g h : Gradient ν) (a : ℝ) :
    A.mixed (moveGrad a g) (moveGrad a h) = A.mixed g h := by
  apply Finset.sum_congr rfl
  intro i _
  rw [(A.integral_weight _ _).2, (A.integral_weight _ _).2,
    ← integral_shift ν a (fun p => A.A p.2 * ⟪g i p, h i p⟫)]
  apply integral_congr_ae
  filter_upwards [translate_ae a (g i), translate_ae a (h i)] with p hp hq
  unfold moveGrad
  rw [hp, hq]
  rfl

omit [SigmaFinite ν] in
theorem mixed_deriv {g h : ℝ → Gradient ν} {k l : Gradient ν} {t : ℝ}
    (hg : ∀ i, HasDerivAt (fun s => g s i) (k i) t)
    (hh : ∀ i, HasDerivAt (fun s => h s i) (l i) t) :
    HasDerivAt (fun s => A.mixed (g s) (h s))
      (A.mixed (g t) l + A.mixed k (h t)) t := by
  unfold mixed
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact ((weight (E := Spin) A.coeff).hasFDerivAt.comp_hasDerivAt t (hg i)).inner ℝ (hh i)

end Exchange

/-- Local terms on a single sublattice in the common chart. -/
structure Material (ν : Measure S) where
  A : Exchange ν
  Φ : Anisotropy S
  Di : ℝ
  Db : ℝ

namespace Material

variable {R : Reference ν} (L : Material ν) (T : Tails R)

def energy (u : Field ν) (g : Gradient ν) : ℝ :=
  L.A.energy g + L.Φ.energy R u + T.chiral L.Di L.Db u g

def variation (u : Field ν) (g : Gradient ν) (v : Field ν) (k : Gradient ν) : ℝ :=
  L.A.variation g k + L.Φ.variation R u v + T.chiralVariation L.Di L.Db u g v k

theorem invariant (u : Field ν) (g : Gradient ν) (a : ℝ) :
    L.energy T (R.move a u) (moveGrad a g) = L.energy T u g := by
  unfold energy
  rw [L.A.invariant, L.Φ.invariant, T.chiral_invariant]

omit [SigmaFinite ν] in
theorem deriv {u : ℝ → Field ν} {g : ℝ → Gradient ν} {v : Field ν} {k : Gradient ν} {t : ℝ}
    (hd : StrongDerivative u g v k t) (hs : ∀ᶠ s in 𝓝 t, OnSphere R (u s)) :
    HasDerivAt (fun s => L.energy T (u s) (g s)) (L.variation T (u t) (g t) v k) t :=
  ((L.A.deriv hd.gradient).add (L.Φ.deriv T hd.value hs)).add
    (T.deriv_chiral L.Di L.Db hd.value hd.gradient)

end Material


/-- Exchange, DMI and anisotropy on each sublattice, mutual exchange,
antiferromagnetic coupling and the stray field of the total source. -/
structure Coupled (ν : Measure S) [SigmaFinite ν] (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  R : Reference ν
  T : Tails R
  D : Exterior ν K
  L : Material ν
  B : Material ν
  A₁₂ : Exchange ν
  Jaf : ℝ
  M : ℝ
  N : ℝ
  μ₀ : ℝ

namespace Coupled

variable (C : Coupled ν K)

def energy (u w : Field ν) (g h : Gradient ν) : ℝ :=
  C.L.energy C.T u g + C.B.energy C.T w h -
    2 * C.A₁₂.mixed g h + C.Jaf / 2 * ‖u-w‖^2 +
    C.D.jointStray C.R C.M C.N C.μ₀ u w

def variation (u w : Field ν) (g h : Gradient ν) (v z : Field ν) (k l : Gradient ν) : ℝ :=
  C.L.variation C.T u g v k + C.B.variation C.T w h z l -
    2 * (C.A₁₂.mixed g l + C.A₁₂.mixed k h) + C.Jaf * ⟪u-w, v-z⟫ +
    C.D.jointWork C.R C.M C.N C.μ₀ u w v z

/-- The exchange sign and the second force sign implement m₂ = -n₂. -/
def WeakRobin (tests : Set (Scalar ν × (Fin 3 → Scalar ν)))
    (u w : Field ν) (g h : Gradient ν) (f₁ f₂ : ℝ × S → Spin) : Prop :=
  ∀ v z k l, H1 tests v k → H1 tests z l → Tangent C.R u v → Tangent C.R w z →
    Integrable (fun p => ⟪f₁ p, v p⟫) (cyl ν) ∧
    Integrable (fun p => ⟪f₂ p, -z p⟫) (cyl ν) ∧
    C.variation u w g h v z k l =
      (∫ p, ⟪f₁ p, v p⟫ ∂cyl ν) + ∫ p, ⟪f₂ p, -z p⟫ ∂cyl ν

omit [CompleteSpace K] in
theorem coupling_eq {u w : Field ν} (hu : OnSphere C.R u) (hw : OnSphere C.R w) :
    C.Jaf / 2 * ‖u-w‖^2 =
      ∫ p, C.Jaf * (1 + ⟪C.R.wall u p, -C.R.wall w p⟫) ∂cyl ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hu, hw, Lp.coeFn_sub u w] with p h k l
  have eq : (u-w) p = C.R.wall u p - C.R.wall w p := by
    rw [l, Pi.sub_apply]
    simp [Reference.wall]
  rw [eq, real_inner_self_eq_norm_sq, norm_sub_sq_real, h, k, inner_neg_right]
  ring

theorem invariant (hc : C.D.Covariant C.R 1) {u w : Field ν} (g h : Gradient ν)
    (hu : Integrable u (cyl ν)) (hw : Integrable w (cyl ν)) (a : ℝ) :
    C.energy (C.R.move a u) (C.R.move a w) (moveGrad a g) (moveGrad a h) =
    C.energy u w g h := by
  have e : C.R.move a u - C.R.move a w = translate ν a (u-w) := by
    unfold Reference.move
    rw [map_sub, add_sub_add_right_eq_sub]
  unfold energy
  rw [C.L.invariant, C.B.invariant, C.A₁₂.mixed_invariant, e, LinearIsometry.norm_map,
    C.D.joint_invariant _ hc _ _ _ _ _ _ hu hw]

omit [CompleteSpace K] in
theorem deriv {u w : ℝ → Field ν} {g h : ℝ → Gradient ν} {v z : Field ν}
    {k l : Gradient ν} {t : ℝ} (hd : StrongDerivative u g v k t)
    (he : StrongDerivative w h z l t) (hs : ∀ᶠ s in 𝓝 t, OnSphere C.R (u s))
    (hr : ∀ᶠ s in 𝓝 t, OnSphere C.R (w s)) :
    HasDerivAt (fun s => C.energy (u s) (w s) (g s) (h s))
      (C.variation (u t) (w t) (g t) (h t) v z k l) t := by
  have hi := ((C.L.deriv C.T hd hs).add (C.B.deriv C.T he hr)).sub
    ((C.A₁₂.mixed_deriv hd.gradient he.gradient).const_mul 2)
  have hj := (hd.value.sub he.value).norm_sq.const_mul (C.Jaf / 2)
  have hm := C.D.joint_deriv C.R C.T C.M C.N C.μ₀ hd.value he.value hs hr
  refine ((hi.add hj).add hm).congr_deriv ?_
  simp only [variation, Pi.sub_apply]
  ring

/-- Simultaneous translation in both layers. Neither the total source
nor the work is divided by the magnetization difference M-N. -/
theorem noether (J : TestSpace ν) (hc : C.D.Covariant C.R 1)
    (hcont : ∀ v : Field ν, Continuous (fun a => translate ν a v))
    {u w : Field ν} {g h k l : Gradient ν} {f₁ f₂ : ℝ × S → Spin}
    (hu : Integrable u (cyl ν)) (hw : Integrable w (cyl ν))
    (hs : OnSphere C.R u) (hr : OnSphere C.R w)
    (hg : J.WeakGradient (C.R.wall u) g) (hh : J.WeakGradient (C.R.wall w) h)
    (hk : H1 J.jets (g 0) k) (hl : H1 J.jets (h 0) l)
    (hb : C.WeakRobin J.jets u w g h f₁ f₂) :
    (∀ a, C.energy (C.R.move a u) (C.R.move a w) (moveGrad a g) (moveGrad a h) =
      C.energy u w g h) ∧
    (∫ p, ⟪f₁ p, g 0 p⟫ ∂cyl ν) + (∫ p, ⟪f₂ p, -h 0 p⟫ ∂cyl ν) = 0 := by
  have hi := C.invariant hc g h hu hw
  have hd := J.strong_wall C.T hcont hs hg hk
  have he := J.strong_wall C.T hcont hr hh hl
  have ht : Tangent C.R u (g 0) := by
    simpa using tangent_of_deriv hd.value (.of_forall fun a => hs.move a)
  have ht' : Tangent C.R w (h 0) := by
    simpa using tangent_of_deriv he.value (.of_forall fun a => hr.move a)
  have hder := C.deriv hd he (.of_forall fun a => hs.move a) (.of_forall fun a => hr.move a)
  have hz := hder.unique ((hasDerivAt_const (0 : ℝ) (C.energy u w g h)).congr_of_eventuallyEq
    (.of_forall hi))
  refine ⟨hi, ?_⟩
  rw [← (hb _ _ _ _ hk hl ht ht').2.2]
  simpa using hz

end Coupled

end MicromagneticDynamicsLaw.Noether
