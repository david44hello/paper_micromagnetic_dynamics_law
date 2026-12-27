-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.SkyrmionEllipse

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.Skyrmion

/-- Integrated gyro coefficient for charge Q and thickness h. -/
def gyro (Q h : ℝ) : ℝ := 4 * Real.pi * Q * h

theorem gyro_ne {Q h : ℝ} (hQ : Q ≠ 0) (hh : 0 < h) : gyro Q h ≠ 0 := by
  unfold gyro
  positivity

theorem gyro_abs {h : ℝ} (hh : 0 < h) (Q : ℝ) :
    |gyro Q h| = 4 * Real.pi * |Q| * h := by
  simp [gyro, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh]

namespace Gram

/-- Pure adiabatic translation and power balances after the total energy rate
has vanished and the positive spin density has been cancelled. -/
structure Adiabatic (A : Gram) (α : ℝ) (u : Plane) : Prop where
  balance : A.P + A.g • eps u + α • A.C = 0
  power : α * A.Dt + dot u A.P = 0

variable {A : Gram} {α Q h : ℝ} {u v : Plane}

theorem PSD.bp_charge (hp : A.PSD) (hh : 0 < h) (hq : A.g = gyro Q h) :
    4 * Real.pi * |Q| * h ≤ Real.sqrt A.D.det := by
  rw [← gyro_abs hh Q, ← hq]
  exact hp.bp_sqrt

theorem Adiabatic.correlation (ha : A.Adiabatic α u) (hα : 0 < α) (hf : A.Flux v) :
    A.C = (A.g / α) • eps (v - u) := by
  have he := ha.balance
  rw [show A.P = _ from hf] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [eps, smul_eq_mul] at hx hy
  ext <;> simp [eps, smul_eq_mul] <;> field_simp <;> linarith

theorem Adiabatic.work (ha : A.Adiabatic α u) (hf : A.Flux v) :
    α * A.Dt = A.g * cross u v := by
  have he := ha.power
  rw [show A.P = _ from hf] at he
  simp [dot, eps, smul_eq_mul] at he
  unfold cross
  linarith

theorem Adiabatic.dt (ha : A.Adiabatic α u) (hα : 0 < α) (hf : A.Flux v) :
    A.Dt = A.g / α * cross u v := by
  field_simp
  linarith [ha.work hf]

/-- The velocity polynomial is exactly the cleared Schur deficit, with no
nonzero determinant assumption. -/
theorem Adiabatic.deficit (ha : A.Adiabatic α u) (hα : 0 < α) (hf : A.Flux v) :
    ellipse A.D A.g (A.g / α) u v = A.numerator - A.gap * A.Dt := by
  unfold numerator
  rw [ha.correlation hα hf, ha.dt hα hf, show A.P = _ from hf]
  simp [ellipse, gap, Tensor.adj, Tensor.quad, Tensor.act, dot, cross, eps, smul_eq_mul]
  ring

theorem Adiabatic.mem (ha : A.Adiabatic α u) (hp : A.PSD) (hα : 0 < α) (hf : A.Flux v) :
    v ∈ region A.D A.g (A.g / α) u := by
  change ellipse _ _ _ _ _ ≤ 0
  rw [ha.deficit hα hf]
  exact sub_nonpos.mpr hp.cleared

/-- All kinematic conclusions for a charged limit. The set assertions apply to
the entire ellipse, independently of the realized limiting velocity. -/
structure VelocityLaw (A : Gram) (α Q : ℝ) (u v : Plane) : Prop where
  tensor : A.D.Pos
  bp : A.g^2 ≤ A.D.det
  flux : A.Flux v
  correlation : A.C = (A.g / α) • eps (v - u)
  power : α * A.Dt = A.g * cross u v
  dissipation : 0 < A.Dt
  moves : v ≠ 0
  hall : 0 < Q * cross u v
  inside : v ∈ region A.D A.g (A.g / α) u
  closed : IsClosed (region A.D A.g (A.g / α) u)
  excludes_zero : (0 : Plane) ∉ region A.D A.g (A.g / α) u
  boundary : thieleVelocity A.D (A.g / α) u ∈ frontier (region A.D A.g (A.g / α) u)
  full : A.g^2 < A.D.det →
    center A.D A.g (A.g / α) u ∈ interior (region A.D A.g (A.g / α) u)
  collapse : A.D.det = A.g^2 →
    region A.D A.g (A.g / α) u = {thieleVelocity A.D (A.g / α) u} ∧
    v = thieleVelocity A.D (A.g / α) u ∧ A.C = A.D.act v ∧ A.Dt = A.D.quad v

theorem Adiabatic.law (ha : A.Adiabatic α u) (hp : A.PSD) (hα : 0 < α)
    (hh : 0 < h) (hQ : Q ≠ 0) (hq : A.g = gyro Q h) (hu : u ≠ 0) (hf : A.Flux v) :
    A.VelocityLaw α Q u v := by
  have hg : A.g ≠ 0 := hq.symm ▸ gyro_ne hQ hh
  have hb := div_ne_zero hg hα.ne'
  have hD := hp.pos hg
  have hi := ha.mem hp hα hf
  have hx := zero_excluded hD hg hb hu
  have hd : 0 < A.Dt := (ha.dt hα hf).symm ▸ region_strict hD hg hb hu hi
  have hall : 0 < Q * cross u v := by
    have he : 4 * Real.pi * h * (Q * cross u v) = α * A.Dt := by
      rw [ha.work hf, hq]
      unfold gyro
      ring
    exact pos_of_mul_pos_right (he.symm ▸ mul_pos hα hd) (by positivity : 0 ≤ 4 * Real.pi * h)
  refine ⟨hD, hp.bp, hf, ha.correlation hα hf, ha.work hf, hd, fun e ↦ hx (e ▸ hi), hall,
    hi, region_closed .., hx, rigid_boundary hD hg _ _, center_interior hD hg hb hu, ?_⟩
  intro he
  have heq := region_rank_drop (b := A.g / α) (u := u) hD he
  have hv : v = thieleVelocity A.D (A.g / α) u := by
    rw [heq] at hi
    exact hi
  exact ⟨heq, hv, hp.rank_drop hg hf he, (ha.dt hα hf).trans
    ((thiele_iff hD).mpr hv).work.symm⟩

end Gram

end MicromagneticDynamicsLaw.Skyrmion
