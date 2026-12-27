-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.RotateHall

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.RotateHall

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics hiding Plane Spin
open Skyrmion

namespace TiltedCell

/-- The unit shear of the square lattice, preceded by translation at v.
The profile is evaluated at time zero. -/
def shear (v : Plane) : Event →L[ℝ] Event :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (0, p.2.1, p.2.2.1 + p.2.2.2 - (v.1 + v.2) * p.1,
        p.2.2.2 - v.2 * p.1)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp [smul_eq_mul] <;> ring }

theorem shear_apply (v : Plane) (p : Event) :
    shear v p = (0, p.2.1, p.2.2.1 + p.2.2.2 - (v.1 + v.2) * p.1,
      p.2.2.2 - v.2 * p.1) := rfl

def profile (v : Plane) := Wave.traveling.m ∘ shear v

theorem smooth (v : Plane) : ContDiff ℝ 2 (profile v) :=
  Wave.traveling.smooth.comp (shear v).contDiff

theorem periodic (v : Plane) : PeriodicCell (profile v) Wave.cell := by
  let a : Event := (0,0,Wave.cell.b-Wave.cell.a,0)
  let b : Event := (0,0,0,Wave.cell.d-Wave.cell.c)
  have ha : shear v a = a := by simp [a, shear_apply]
  have hb : shear v b = a + b := by simp [a, b, shear_apply, Wave.cell, Prod.mk_add_mk]
  refine ⟨by simp [Wave.cell]; positivity, by simp [Wave.cell]; positivity, ?_, ?_⟩
  · intro p
    change Wave.traveling.m (shear v (p+a)) = _
    rw [map_add, ha, Wave.periodic_x]
    rfl
  · intro p
    change Wave.traveling.m (shear v (p+b)) = _
    rw [map_add, hb, ← add_assoc, Wave.periodic_y, Wave.periodic_x]
    rfl

/-- A smooth moving texture tested at time zero on the unit-thickness cell. -/
def film (v : Plane) : Slice where
  m := profile v
  h := 1
  R := 1
  t := 0
  S := Wave.cell.cell 1
  smooth := ⟨one_pos, one_pos, fun _ _ => (smooth v).contDiffAt,
    fun _ _ => Wave.traveling.unit _⟩
  time := ⟨le_rfl, zero_le_one⟩
  domain := .inr ⟨Wave.cell, rfl, periodic v⟩

theorem derivative (v : Plane) (e p : Event) :
    D e (profile v) p = D (shear v e) Wave.traveling.m (shear v p) := by
  unfold D profile
  rw [fderiv_comp p (Wave.traveling.smooth.differentiable (by norm_num) _)
    (shear v).differentiableAt, (shear v).fderiv]
  rfl

theorem dx (v : Plane) (z x y : ℝ) :
    D X (profile v) (0,z,x,y) = D X Wave.wave (0,z,x+y,y) := by
  rw [derivative, show shear v X = X by simp [shear_apply, X, ex]]
  simp [shear_apply, Wave.traveling]

theorem dy (v : Plane) (z x y : ℝ) :
    D Y (profile v) (0,z,x,y) =
      D X Wave.wave (0,z,x+y,y) + D Y Wave.wave (0,z,x+y,y) := by
  rw [derivative, show shear v Y = X + Y by simp [shear_apply, X, Y, ex, ey, Prod.mk_add_mk]]
  simp [shear_apply, Wave.traveling, D, map_add]

theorem translates (v : Plane) (p : Space) (u : ℝ) :
    profile v ((0,p) + u • (T + v.1 • X + v.2 • Y)) = profile v (0,p) := by
  have e : shear v (T + v.1 • X + v.2 • Y) = 0 := by
    ext <;> simp [shear_apply, X, Y, T, ex, ey, smul_eq_mul]
  unfold profile
  simp only [Function.comp_apply, map_add (shear v) (0,p), map_smul, e, smul_zero, add_zero]

theorem rigid (v : Plane) : (film v).Rigid v := by
  apply Slice.rigid_of_translation
  exact Eventually.of_forall fun p u _ => translates v p (u - (film v).t)

theorem area_wave (z x y x' : ℝ) :
    area Wave.wave X Y (0,z,x',y) = area Wave.wave X Y (0,z,x,y) := by
  rcases le_total 0 (Real.sin y) with h|h
  · rw [Wave.area_local (Wave.wave_pos _ h), Wave.area_local (Wave.wave_pos _ h),
      Wave.chart_q, Wave.chart_q]
  · rw [Wave.area_local (Wave.wave_neg _ h), Wave.area_local (Wave.wave_neg _ h),
      Wave.chart_q, Wave.chart_q]

theorem area_eq (v : Plane) (z x y : ℝ) :
    area (profile v) X Y (0,z,x,y) = Wave.traveling.current.q (0,z,x,y) := by
  change _ = area Wave.wave X Y (0,z,x,y)
  rw [← area_wave z x y (x+y), area, area, dx, dy]
  have e : profile v (0,z,x,y) = Wave.wave (0,z,x+y,y) := by
    simp [profile, shear_apply, Wave.traveling]
  rw [e]
  have zero (m u : Vec) : triple m u u = 0 := by linarith [triple_swap m u u]
  have add (m u w : Vec) : triple m u (u+w) = triple m u u + triple m u w := by
    rw [triple, map_add, inner_add_right]
    rfl
  rw [add, zero, zero_add]

theorem charge (v : Plane) : (film v).Q = -1 := by
  change (∫ p, area (profile v) X Y (0,p) ∂Wave.cellVolume) / 1 = -1
  rw [div_one, ← Wave.integrated_q 0]
  apply integral_congr_ae
  exact Eventually.of_forall fun ⟨z,x,y⟩ => area_eq v z x y

theorem wave_orthogonal (z x y : ℝ) :
    ⟪D X Wave.wave (0,z,x,y), D Y Wave.wave (0,z,x,y)⟫ = 0 := by
  obtain ⟨k,h⟩ := Wave.local_chart (0,z,x,y)
  have hd (e : Event) : D e Wave.wave (0,z,x,y) = D e (Wave.chart k) (0,z,x,y) := by
    unfold D
    rw [h.fderiv_eq]
  rw [hd, hd, Wave.chart_x, Wave.chart_y]
  simp [spin_dot, Wave.V, Wave.W, Wave.vec, dotProduct, Fin.sum_univ_succ]
  ring

theorem positive (v : Plane) : (film v).frame.D.Pos := by
  apply ((film v).frame.psd (film v).p).pos
  change (film v).frame.g ≠ 0
  rw [(film v).gyro_eq, charge]
  exact gyro_ne (by norm_num) one_pos

/-- The original cell coordinates are provably not principal coordinates. -/
theorem mixed (v : Plane) : 0 < (film v).frame.D.xy := by
  have h : (film v).frame.D.xy = (film v).frame.D.xx := by
    let F := film v
    change ⟪F.x,F.y⟫ = ⟪F.x,F.x⟫
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [F.coe X (by simp), F.coe Y (by simp)] with p hx hy
    rw [Slice.x, Slice.y, hx, hy]
    rcases p with ⟨z,x,y⟩
    change ⟪D X (profile v) (0,z,x,y), D Y (profile v) (0,z,x,y)⟫ =
      ⟪D X (profile v) (0,z,x,y), D X (profile v) (0,z,x,y)⟫
    rw [dx, dy, inner_add_right, wave_orthogonal, add_zero]
  rw [h]
  exact (positive v).1

theorem common (v w : Plane) : (film v).frame.D = (film w).frame.D := by
  have hx : (film v).x = (film w).x := by
    apply Lp.ext
    filter_upwards [(film v).coe X (by simp), (film w).coe X (by simp)] with p hv hw
    refine hv.trans (Eq.trans ?_ hw.symm)
    rcases p with ⟨z,x,y⟩
    exact (dx v z x y).trans (dx w z x y).symm
  have hy : (film v).y = (film w).y := by
    apply Lp.ext
    filter_upwards [(film v).coe Y (by simp), (film w).coe Y (by simp)] with p hv hw
    refine hv.trans (Eq.trans ?_ hw.symm)
    rcases p with ⟨z,x,y⟩
    exact (dy v z x y).trans (dy w z x y).symm
  simp only [Frame.D, Slice.frame, Slice.instant, Instant.frame, hx, hy]
  rfl

/-- Unit damping and spin density, no current or SOT. The effective field
is chosen pointwise to produce the specified rigid time derivative. -/
def response (v : Plane) : Response (film v) where
  s := 1
  γ := 1
  α := 1
  β := 0
  u := 0
  pol := 0
  d := 0
  hd := MemLp.zero
  H p := J (profile v (0,p)) (D T (profile v) (0,p)) + D T (profile v) (0,p)
  equation := by
    filter_upwards [ae_restrict_mem (film v).measurable] with p hp
    have hm : ‖profile v (0,p)‖ = 1 := Wave.traveling.unit _
    have ht : ⟪profile v (0,p), D T (profile v) (0,p)⟫ = 0 :=
      (film v).tangent ((film v).sub hp) T
    change Gilbert (profile v (0,p)) (D T (profile v) (0,p))
      ((0:Plane).1 • D X (profile v) (0,p) + (0:Plane).2 • D Y (profile v) (0,p))
      (J (profile v (0,p)) (D T (profile v) (0,p)) + D T (profile v) (0,p))
      0 1 0 1 ((0 : Space → ℝ) p)
    simp [Gilbert, J_sq_tangent _ _ hm ht]

/-- Assign the entire tangent variation to the pinning field. The zero
internal functional satisfies the shift tests on this slice. -/
theorem tested (v : Plane) : (response v).SpatialTest (response v).total := by
  let F := film v
  let L := response v
  refine ⟨fun _ => 0, 0, 0, ⟨fun _ _ => rfl, ?_⟩, F.control_cell (C := Wave.cell) rfl _ _⟩
  intro u _
  apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_deriv
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [L.total_ae] with p hp
  simp [Response.internalGradient, show (response v).total p =
    (response v).effectiveVariation p from hp, MicromagneticDynamicsLaw.tangent]

/-- Solve the unit-damping rigid force equation. -/
def solve (A : Tensor) (g : ℝ) (f : Plane) : Plane :=
  (A.det + g ^ 2)⁻¹ • (A.adj.act f + g • eps f)

theorem solved {A : Tensor} (hp : A.Pos) (g : ℝ) (f : Plane) :
    Force A 1 g (solve A g f) f := by
  have hn := (add_pos_of_pos_of_nonneg hp.2 (sq_nonneg g)).ne'
  unfold Tensor.det at hn
  unfold Force
  rw [one_smul]
  ext <;> simp [solve, Tensor.det, Tensor.adj, Tensor.act, eps, smul_eq_mul] <;>
    field_simp <;> ring

def velocityFor (f : Plane) : Plane :=
  solve (film 0).frame.D (gyro (-1) 1) f

def drive (v : Plane) : Plane := (response v).drive (response v).total

theorem realizes (f : Plane) : drive (velocityFor f) = f := by
  let v := velocityFor f
  have he := (response v).rigid_force (show 0 < (response v).s from one_pos) (tested v) (rigid v)
  rw [common v 0, charge] at he
  exact Eq.trans he.symm (solved (positive 0) (gyro (-1) 1) f)

/-- Two simultaneous tests of the finite-window theorem on genuinely
tilted axes. Both motions use the same periodic cell and charge -1.
The velocities are fixed by the requested eigenvector drives. -/
theorem tilted_pair :
    ∃ (U : Axes) (v w : Plane) (d₁ d₂ : ℝ),
      (film v).Q = -1 ∧ (film w).Q = -1 ∧
      (film w).frame.D = (film v).frame.D ∧ 0 < (film v).frame.D.xy ∧
      0 < d₂ ∧ d₂ ≤ d₁ ∧
      (film v).frame.D.act U.e₁ = d₁ • U.e₁ ∧ (film v).frame.D.act U.e₂ = d₂ • U.e₂ ∧
      drive v = U.e₁ ∧ drive w = U.e₂ ∧
      (film v).guiding = v ∧ (film w).guiding = w ∧
      HallLaw (film v).frame.D 1 (-1) 1 d₁ d₂ U.e₁ U.e₂ v w := by
  obtain ⟨U, a, b, hb, hba, _, _, hx, hy⟩ := Axes.diagonalize (positive 0)
  let v := velocityFor U.e₁
  let w := velocityFor U.e₂
  have hf : drive v = U.e₁ := realizes _
  have hk : drive w = U.e₂ := realizes _
  rw [← common v 0] at hx hy
  have h₁ : drive v ≠ 0 := by
    rw [hf]
    intro e
    have h := U.oriented.1
    simp [e, dot] at h
  have h₂ : drive w ≠ 0 := by
    rw [hk]
    intro e
    have h := U.oriented.2.1
    simp [e, dot] at h
  have ho : dot (drive v) (drive w) = 0 := by rw [hf, hk]; exact U.oriented.2.2.1
  have hv : (film v).frame.D.act (drive v) = a • drive v := by rw [hf, hx]
  have hw : (film v).frame.D.act (drive w) = b • drive w := by rw [hk, hy]
  have h := OnWindow.rigid_hall (L := response v) (K := response w) one_pos one_pos one_pos rfl
    (tested v) (tested w) (rigid v) (rigid w) (by rw [charge]; norm_num)
    ((charge w).trans (charge v).symm) rfl (common w v) h₁ h₂ ho hv hw
  refine ⟨U, v, w, a, b, charge v, charge w, common w v, mixed v, hb, hba, hx, hy, hf, hk,
    h.1, h.2.1, ?_⟩
  rw [← hf, ← hk, ← charge v]
  exact h.2.2

end TiltedCell

namespace ExactTests

/-- At the integrated Gram level a tilted, stretched tensor can attain the
mean ceiling while the first tangent exceeds it. This is an algebraic example
separate from the periodic solution above. -/
theorem tilted_equality :
    let f : Plane := (1, 1)
    let k : Plane := (-1, 1)
    let v : Plane := (3/16, -1/16)
    let w : Plane := (-1/8, 3/8)
    HallLaw ⟨5, 3, 5⟩ 1 1 (1 / Real.pi) 8 2 f k v w ∧
    Real.tan (angle f v) = -2 ∧ Real.tan (angle k w) = -1/2 ∧ mean f k v w = 1 := by
  intro f k v w
  let A : Gram := ⟨⟨5, 3, 5⟩, 4, 0, 0, 0⟩
  have hp : A.PSD := by
    intro a b t u
    have e : A.form a b t u =
        (2*a.1+2*a.2+b.1-b.2)^2 + (-a.1+a.2+2*b.1+2*b.2)^2 := by
      simp [A, Gram.form, Tensor.quad, Tensor.act, dot, cross]
      ring
    rw [e]
    positivity
  have hg : gyro 1 (1 / Real.pi) = 4 := by unfold gyro; field_simp
  have hh : HallLaw A.D 1 1 (1 / Real.pi) 8 2 f k v w := by
    apply RotateHall.signed_hall hp one_pos (by positivity) one_ne_zero hg.symm
    all_goals norm_num [f, k, v, w, A, dot, Force, Tensor.act, eps, smul_eq_mul, Prod.ext_iff]
  refine ⟨hh, ?_, ?_, ?_⟩
  · rw [hh.first, hg]; norm_num
  · rw [hh.second, hg]; norm_num
  · simpa using hh.equality.mpr (by rw [hg]; norm_num [A, Tensor.det])

/-- With the same tilted tensor but zero gyro coefficient a cell-axis drive
has a nonzero Hall tangent, while the actual principal drive has zero angle. -/
theorem neutral_oblique :
    let D : Tensor := ⟨5, 3, 5⟩
    NeutralLaw D 1 (1,0) (5/16,-3/16) ∧ Real.tan (angle (1,0) (5/16,-3/16)) = -3/5 ∧
    NeutralLaw D 1 (1,1) (1/8,1/8) ∧ angle (1,1) (1/8,1/8) = 0 := by
  intro D
  have hp : D.Pos := by constructor <;> norm_num [D, Tensor.det]
  have h := neutral (f := (1,0)) (v := (5/16,-3/16)) hp one_pos
    (by norm_num [Force, D, Tensor.act, Prod.ext_iff])
  have h' := neutral (f := (1,1)) (v := (1/8,1/8)) hp one_pos
    (by norm_num [Force, D, Tensor.act, Prod.ext_iff])
  refine ⟨h, ?_, h', h'.axis (by norm_num [Prod.ext_iff]) 8 ?_⟩
  · rw [h.tangent (by norm_num [Prod.ext_iff])]
    norm_num [D, Tensor.act, Tensor.adj, Tensor.quad, dot, cross]
  · norm_num [D, Tensor.act, Prod.ext_iff, smul_eq_mul]

end ExactTests

end MicromagneticDynamicsLaw.RotateHall
