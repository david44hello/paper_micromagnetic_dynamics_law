-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-! ## Spin geometry and the differential identity -/

section

open WithLp
open scoped Matrix

abbrev Spin := EuclideanSpace ℝ (Fin 3)

/-- The usual cross product, as a continuous bilinear map. -/
def spinCross : Spin →L[ℝ] Spin →L[ℝ] Spin :=
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  let B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct).toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ Spin _ Spin e.symm.toContinuousLinearMap).comp
    (((B.comp e.toContinuousLinearMap).flip.comp e.toContinuousLinearMap).flip)

theorem spinCross_apply (a b : Spin) : ofLp (spinCross a b) = ofLp a ⨯₃ ofLp b := rfl

def triple (a b c : Spin) : ℝ := ⟪a, spinCross b c⟫

theorem spin_dot (a b : Spin) : ⟪a, b⟫ = ofLp a ⬝ᵥ ofLp b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

theorem triple_swap (a b c : Spin) : triple a b c = -triple a c b := by
  simp only [triple, spin_dot, spinCross_apply, ← dotProduct_neg]
  rw [cross_anticomm]

/-- Three vectors in the tangent plane of a unit spin have zero volume. -/
theorem triple_tangent {m a b c : Spin} (hu : ‖m‖ = 1)
    (ha : ⟪m, a⟫ = 0) (hb : ⟪m, b⟫ = 0) (hc : ⟪m, c⟫ = 0) :
    triple a b c = 0 := by
  have hz : spinCross m (spinCross b c) = 0 := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    change ofLp (spinCross m (spinCross b c)) = 0
    rw [spinCross_apply, spinCross_apply, cross_cross_eq_smul_sub_smul', ← spin_dot,
      ← spin_dot, hc, real_inner_comm m b, hb, zero_smul, zero_smul, sub_self]
  have h : ⟪spinCross m (spinCross b c), spinCross m a⟫ = 0 := by
    rw [hz, inner_zero_left]
  rw [spin_dot, spinCross_apply, spinCross_apply m a, cross_dot_cross, ← spin_dot, ← spin_dot,
    ← spin_dot, ← spin_dot, real_inner_self_eq_norm_sq, hu, ha, one_pow, one_mul, zero_mul,
    sub_zero, real_inner_comm] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional partial derivative in a constant direction. -/
def D (v : E) (u : E → F) (p : E) := fderiv ℝ u p v

theorem smooth_D {u : E → F} (hu : ContDiff ℝ 2 u) (v : E) : ContDiff ℝ 1 (D v u) :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem mixed {u : E → F} (hu : ContDiff ℝ 2 u) (p v w : E) :
    D v (D w u) p = D w (D v u) p := by
  have h : DifferentiableAt ℝ (fderiv ℝ u) p :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) p
  unfold D
  rw [fderiv_clm_apply h (differentiableAt_const w),
    fderiv_clm_apply h (differentiableAt_const v)]
  simpa using hu.contDiffAt.isSymmSndFDerivAt (x := p) (by simp) v w

theorem tangent_D {u : E → Spin} (hu : Differentiable ℝ u) (unit : ∀ p, ‖u p‖ = 1)
    (p v : E) : ⟪u p, D v u p⟫ = 0 := by
  have h : (fun s => ⟪u s, u s⟫) = fun _ => (1 : ℝ) := by
    ext s
    rw [real_inner_self_eq_norm_sq, unit, one_pow]
  have k := fderiv_inner_apply ℝ (hu p) (hu p) v
  rw [h, real_inner_comm (u p) _] at k
  simp at k
  unfold D
  linarith

/-- Normalized oriented area in directions v,w. -/
def area (u : E → Spin) (v w : E) (p : E) : ℝ :=
  (4 * Real.pi)⁻¹ * triple (u p) (D v u p) (D w u p)

theorem smooth_area {u : E → Spin} (hu : ContDiff ℝ 2 u) (v w : E) :
    ContDiff ℝ 1 (area u v w) := by
  exact contDiff_const.mul ((hu.of_le (by norm_num)).inner ℝ
    ((spinCross.contDiff.comp (smooth_D hu v)).clm_apply (smooth_D hu w)))

theorem D_triple {a b c : E → Spin} {p : E} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (hc : DifferentiableAt ℝ c p) (r : E) :
    D r (fun s => triple (a s) (b s) (c s)) p =
      triple (D r a p) (b p) (c p) + triple (a p) (D r b p) (c p) +
        triple (a p) (b p) (D r c p) := by
  have hb' := spinCross.hasFDerivAt.comp p hb.hasFDerivAt
  have hh := hb'.clm_apply hc.hasFDerivAt
  simp only [Function.comp_def] at hh
  unfold D triple
  rw [fderiv_inner_apply ℝ ha hh.differentiableAt r, hh.fderiv]
  change ⟪a p, spinCross (b p) (D r c p) + spinCross (D r b p) (c p)⟫ + _ = _
  rw [inner_add_right]
  unfold D
  ring

theorem D_area {u : E → Spin} (hu : ContDiff ℝ 2 u) (unit : ∀ s, ‖u s‖ = 1)
    (p r v w : E) :
    D r (area u v w) p = (4 * Real.pi)⁻¹ *
      (triple (u p) (D r (D v u) p) (D w u p) + triple (u p) (D v u p) (D r (D w u) p)) := by
  have h := hu.differentiable (by norm_num)
  have hv := (smooth_D hu v).differentiable (by simp) p
  have hw := (smooth_D hu w).differentiable (by simp) p
  have htr : DifferentiableAt ℝ (fun s => triple (u s) (D v u s) (D w u s)) p :=
    (h p).inner ℝ ((spinCross.differentiableAt.comp p hv).clm_apply hw)
  change fderiv ℝ (fun s => (4 * Real.pi)⁻¹ * triple (u s) (D v u s) (D w u s)) p r = _
  rw [(htr.hasFDerivAt.const_mul _).fderiv]
  refine congrArg ((4 * Real.pi)⁻¹ * ·) ?_
  exact (D_triple (h p) hv hw r).trans (by
    rw [triple_tangent (unit p) (tangent_D h unit p r) (tangent_D h unit p v)
      (tangent_D h unit p w), zero_add])

/-- Theorem 1.3(a). The area current is closed in any three constant directions. -/
theorem continuity_identity {u : E → Spin} (hu : ContDiff ℝ 2 u)
    (unit : ∀ s, ‖u s‖ = 1) (p t x y : E) :
    D t (area u x y) p + D x (area u y t) p + D y (area u t x) p = 0 := by
  rw [D_area hu unit, D_area hu unit, D_area hu unit, mixed hu p t x,
    mixed hu p t y, mixed hu p x y,
    triple_swap (u p) (D x (D t u) p), triple_swap (u p) (D y (D x u) p),
    triple_swap (u p) (D y (D t u) p)]
  ring

end

/-! ## Coordinate derivatives and the area current -/

section

abbrev Plane := ℝ × ℝ
/-- Space coordinates in the order z, (x,y). -/
abbrev Space := ℝ × Plane
/-- A time and a point of space. -/
abbrev Event := ℝ × Space

def ex : Plane := (1, 0)
def ey : Plane := (0, 1)
def T : Event := (1, 0)
def X : Event := (0, 0, ex)
def Y : Event := (0, 0, ey)

theorem time_partial {f : Event → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) (p : Space) :
    HasDerivAt (fun r => f (r,p)) (D T f (t,p)) t :=
  ((hf.differentiable (by simp)) (t,p)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))

theorem x_partial {f : Event → ℝ} (hf : ContDiff ℝ 1 f) (t z x y : ℝ) :
    HasDerivAt (fun r => f (t,z,r,y)) (D X f (t,z,x,y)) x :=
  ((hf.differentiable (by simp)) (t,z,x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk ((hasDerivAt_const x z).prodMk
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))))

theorem y_partial {f : Event → ℝ} (hf : ContDiff ℝ 1 f) (t z x y : ℝ) :
    HasDerivAt (fun r => f (t,z,x,r)) (D Y f (t,z,x,y)) y :=
  ((hf.differentiable (by simp)) (t,z,x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y z).prodMk
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))))

theorem continuous_D {f : Event → ℝ} (hf : ContDiff ℝ 1 f) (v : Event) :
    Continuous (D v f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- A classical continuity equation with no transverse current. -/
structure Current where
  q : Event → ℝ
  jx : Event → ℝ
  jy : Event → ℝ
  cq : ContDiff ℝ 1 q
  cx : ContDiff ℝ 1 jx
  cy : ContDiff ℝ 1 jy
  law : ∀ p, D T q p + D X jx p + D Y jy p = 0

/-- A twice continuously differentiable unit magnetization. -/
structure Texture where
  m : Event → Spin
  smooth : ContDiff ℝ 2 m
  unit : ∀ p, ‖m p‖ = 1

def Texture.current (u : Texture) : Current where
  q := area u.m X Y
  jx := area u.m Y T
  jy := area u.m T X
  cq := smooth_area u.smooth X Y
  cx := smooth_area u.smooth Y T
  cy := smooth_area u.smooth T X
  law p := continuity_identity u.smooth u.unit p T X Y

theorem Texture.pointwise (u : Texture) (t z x y : ℝ) :
    deriv (fun r => u.current.q (r,z,x,y)) t +
    deriv (fun r => u.current.jx (t,z,r,y)) x +
    deriv (fun r => u.current.jy (t,z,x,r)) y = 0 := by
  rw [(time_partial u.current.cq _ _).deriv, (x_partial u.current.cx _ _ _ _).deriv,
    (y_partial u.current.cy _ _ _ _).deriv]
  exact u.current.law _

theorem periodic_area {u : Event → Spin} {a : Event} (hp : Function.Periodic u a)
    (v w : Event) : Function.Periodic (area u v w) a := by
  intro p
  have h : fderiv ℝ u (p + a) = fderiv ℝ u p := by
    rw [← fderiv_comp_add_right, show (fun s => u (s + a)) = u from funext hp]
  unfold area D
  rw [h, hp p]

/-- Charge per unit thickness, with the slice integral taken over the full volume. -/
def Current.charge (J : Current) (μ : Measure Space) (h t : ℝ) : ℝ :=
  (∫ p, J.q (t,p) ∂μ) / h

def Current.flux (J : Current) (μ : Measure Space) (t : ℝ) : Plane :=
  (∫ p, J.jx (t,p) ∂μ, ∫ p, J.jy (t,p) ∂μ)

/-- Unfolded guiding velocity for nonzero charge. -/
def Current.guiding (J : Current) (μ : Measure Space) (h Q t : ℝ) : Plane :=
  (h * Q)⁻¹ • J.flux μ t

theorem Current.flux_guiding (J : Current) (μ : Measure Space) {h Q : ℝ}
    (hh : 0 < h) (hQ : Q ≠ 0) (t : ℝ) :
    J.flux μ t = (h * Q) • J.guiding μ h Q t := by
  rw [guiding, smul_smul, mul_inv_cancel₀ (mul_ne_zero hh.ne' hQ), one_smul]

def Texture.pontryagin (u : Texture) (v : Event) (p : Event) : ℝ :=
  triple (u.m p) (D v u.m p) (D T u.m p)

def Texture.Ptop (u : Texture) (μ : Measure Space) (t : ℝ) : Plane :=
  (∫ p, u.pontryagin X (t,p) ∂μ, ∫ p, u.pontryagin Y (t,p) ∂μ)

theorem Texture.flux_eq (u : Texture) (μ : Measure Space) (t : ℝ) :
    u.current.flux μ t = ((4 * Real.pi)⁻¹ * (u.Ptop μ t).2,
      -(4 * Real.pi)⁻¹ * (u.Ptop μ t).1) := by
  have hy : u.current.jy = fun s => -(4 * Real.pi)⁻¹ * u.pontryagin X s := by
    funext s
    change (4 * Real.pi)⁻¹ * triple (u.m s) (D T u.m s) (D X u.m s) = _
    rw [triple_swap, mul_neg, neg_mul]
    rfl
  unfold Current.flux Ptop
  rw [hy]
  exact Prod.ext (integral_const_mul _ _) (integral_const_mul _ _)

/-- Theorem 1.3(a), both components of P = g ẑ × v, for the actual integrated current.
The measure can be the slab volume or its restriction to one periodic cell. -/
theorem Texture.guiding_law (u : Texture) (μ : Measure Space) {h Q : ℝ}
    (hh : 0 < h) (hQ : Q ≠ 0) (t : ℝ) :
    let v := u.current.guiding μ h Q t
    u.Ptop μ t = (4 * Real.pi * Q * h) • (-v.2, v.1) := by
  dsimp only [Current.guiding]
  rw [u.flux_eq]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    field_simp [Real.pi_pos.ne', hh.ne', hQ]

end

end MicromagneticDynamicsLaw.Dynamics
