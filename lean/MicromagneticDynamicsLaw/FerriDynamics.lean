-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriWindow

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Two time-indexed spatial slices, excess energy E, cross-sectional area S
and axial field B = μ₀ H_z. -/
structure Flow (H : Type*) where
  a : Material
  b : Material
  S : ℝ
  area : 0 < S
  B : ℝ
  q : ℝ → Slice H
  l : ℝ → Slice H
  E : ℝ → ℝ

namespace Flow
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (f : Flow H)

def F := 2*f.S*f.B*(f.a.M-f.b.M)
def v₁ (t : ℝ) := (f.q t).flux / (2*f.S)
def v₂ (t : ℝ) := -(f.l t).flux / (2*f.S)
def veff (t : ℝ) := (f.a.M*f.v₁ t-f.b.M*f.v₂ t)/(f.a.M-f.b.M)
def δ (T : ℝ) := (f.E T - f.E 0) / T
def corrected (T : ℝ) := avg T f.veff - (f.E T - f.E 0)/(f.F*T)

def x (t : ℝ) := (f.q t).Dx
def y (t : ℝ) := (f.l t).Dx
def p₁ (t : ℝ) := (f.q t).P
def p₂ (t : ℝ) := (f.l t).P
def D (t : ℝ) := Dα f.a f.b (f.x t) (f.y t)
def I (t : ℝ) := Dinv f.a f.b (f.x t) (f.y t)
def P (t : ℝ) := Pnet f.a f.b (f.p₁ t) (f.p₂ t)
def C (t : ℝ) := Dα f.a f.b (f.q t).C (f.l t).C
def W (t : ℝ) := Dα f.a f.b (f.q t).Dt (f.l t).Dt
def rate (t : ℝ) := ⟪(f.q t).g, (f.q t).p⟫ + ⟪(f.l t).g, (f.l t).p⟫
def τ (t : ℝ) := (f.q t).torque + (f.l t).torque
def drag (t : ℝ) := Dα f.a f.b (f.q t).az (f.l t).az

/-- The last two hypotheses give the signed integral of ∂ₓm_z on
each sublattice. Only the sum of the internal translation tests vanishes. -/
structure Solves (t : ℝ) : Prop where
  geom₁ : (f.q t).Geometry
  geom₂ : (f.l t).Geometry
  llg₁ : (f.q t).LLG f.a f.B
  llg₂ : (f.l t).LLG f.b f.B
  stationarity : ⟪(f.q t).g, (f.q t).x⟫ + ⟪(f.l t).g, (f.l t).x⟫ = 0
  ends₁ : ⟪(f.q t).z, (f.q t).x⟫ = -(2*f.S)
  ends₂ : ⟪(f.l t).z, (f.l t).x⟫ = 2*f.S

variable {f} {t T : ℝ}

theorem Solves.force (h : f.Solves t) : f.P t + f.C t = f.F := by
  have e₁ := (Slice.tests h.geom₁ h.llg₁).1
  have e₂ := (Slice.tests h.geom₂ h.llg₂).1
  rw [h.ends₁] at e₁
  rw [h.ends₂] at e₂
  unfold P C Pnet Dα p₁ p₂ F
  linarith only [e₁, e₂, h.stationarity]

theorem Solves.power (h : f.Solves t) :
    f.W t = 2*f.S*f.B*(f.a.M*f.v₁ t - f.b.M*f.v₂ t) - f.rate t := by
  have e₁ := (Slice.tests h.geom₁ h.llg₁).2.1
  have e₂ := (Slice.tests h.geom₂ h.llg₂).2.1
  unfold W Dα v₁ v₂ rate
  rw [e₁, e₂]
  field_simp [f.area.ne']
  ring

theorem Solves.spin (h : f.Solves t) :
    2*f.S*(f.a.s*f.v₁ t - f.b.s*f.v₂ t) = f.τ t + f.drag t := by
  have e₁ := (Slice.tests h.geom₁ h.llg₁).2.2
  have e₂ := (Slice.tests h.geom₂ h.llg₂).2.2
  unfold v₁ v₂ τ drag Dα
  field_simp [f.area.ne']
  linarith only [e₁, e₂]

/-- The energy chain rule is stated in integrated form to allow absolutely
continuous energy histories. No balance or Bessel estimate is assumed. -/
structure OnWindow (f : Flow H) (T : ℝ) : Prop where
  pos : 0 < T
  solves : ∀ᵐ t ∂window T, f.Solves t
  ix : Integrable f.x (window T)
  iy : Integrable f.y (window T)
  ip₁ : Integrable f.p₁ (window T)
  ip₂ : Integrable f.p₂ (window T)
  iv₁ : Integrable f.v₁ (window T)
  iv₂ : Integrable f.v₂ (window T)
  ir : Integrable f.rate (window T)
  iτ : Integrable f.τ (window T)
  chain : (∫ t, f.rate t ∂window T) = f.E T - f.E 0


namespace OnWindow

instance (T : ℝ) : IsFiniteMeasure (window T) := by
  unfold window
  infer_instance

theorem iP (h : f.OnWindow T) : Integrable f.P (window T) :=
  (h.ip₁.const_mul f.a.s).add (h.ip₂.const_mul f.b.s)

theorem iC (h : f.OnWindow T) : Integrable f.C (window T) :=
  ((integrable_const f.F).sub h.iP).congr
    (h.solves.mono fun _ ht => sub_eq_iff_eq_add'.mpr ht.force.symm)

theorem force (h : f.OnWindow T) : avg T f.P + avg T f.C = f.F := by
  rw [← avg_add h.iP h.iC]
  exact (avg_congr (h.solves.mono fun _ ht => ht.force)).trans (avg_const h.pos _)

theorem iW (h : f.OnWindow T) : Integrable f.W (window T) :=
  (((((h.iv₁.const_mul f.a.M).sub (h.iv₂.const_mul f.b.M)).const_mul
    (2*f.S*f.B))).sub h.ir).congr (h.solves.mono fun _ ht => ht.power.symm)

theorem power (h : f.OnWindow T) :
    avg T f.W = 2*f.S*f.B*(f.a.M*avg T f.v₁ - f.b.M*avg T f.v₂) - f.δ T := by
  have hi : Integrable (fun t => f.a.M*f.v₁ t - f.b.M*f.v₂ t) (window T) :=
    (h.iv₁.const_mul _).sub (h.iv₂.const_mul _)
  have he : avg T f.rate = f.δ T := by unfold avg δ; rw [h.chain]
  have eq : f.W =ᵐ[window T] (fun t =>
      2*f.S*f.B*(f.a.M*f.v₁ t-f.b.M*f.v₂ t)-f.rate t) :=
    h.solves.mono fun _ ht => ht.power
  rw [avg_congr eq, avg_sub (hi.const_mul _) h.ir, avg_mul,
    avg_sub (h.iv₁.const_mul _) (h.iv₂.const_mul _), avg_mul, avg_mul, he]

theorem effective (h : f.OnWindow T) :
    avg T f.veff = (f.a.M*avg T f.v₁ - f.b.M*avg T f.v₂)/(f.a.M-f.b.M) := by
  unfold veff
  simp only [div_eq_inv_mul]
  rw [avg_mul, avg_sub (h.iv₁.const_mul _) (h.iv₂.const_mul _), avg_mul, avg_mul]

theorem corrected_power (h : f.OnWindow T) (hF : 0 < f.F) :
    avg T f.W = f.F * f.corrected T := by
  have hm : f.a.M-f.b.M ≠ 0 := by
    intro he
    unfold F at hF
    rw [he, mul_zero] at hF
    exact lt_irrefl _ hF
  unfold corrected
  have corr : f.F * ((f.E T - f.E 0)/(f.F*T)) = f.δ T := by
    unfold δ
    field_simp [hF.ne', h.pos.ne']
  rw [h.power, h.effective, mul_sub f.F, corr]
  unfold F
  field_simp [hm]

theorem spin (h : f.OnWindow T) :
    2*f.S*(f.a.s*avg T f.v₁ - f.b.s*avg T f.v₂) = avg T f.τ + avg T f.drag := by
  have hi : Integrable (fun t => f.a.s*f.v₁ t - f.b.s*f.v₂ t) (window T) :=
    (h.iv₁.const_mul _).sub (h.iv₂.const_mul _)
  have eq : (fun t => 2*f.S*(f.a.s*f.v₁ t - f.b.s*f.v₂ t)) =ᵐ[window T]
      (fun t => f.τ t + f.drag t) := h.solves.mono fun _ ht => ht.spin
  have hd : Integrable f.drag (window T) :=
    (((hi.const_mul _).congr eq).sub h.iτ).congr
      (Eventually.of_forall fun _ => add_sub_cancel_left _ _)
  have he := avg_congr eq
  rw [avg_add h.iτ hd, avg_mul, avg_sub (h.iv₁.const_mul _) (h.iv₂.const_mul _),
    avg_mul, avg_mul] at he
  exact he

theorem meanD (h : f.OnWindow T) :
    avg T f.D = Dα f.a f.b (avg T f.x) (avg T f.y) := by
  unfold D Dα
  rw [avg_add (h.ix.const_mul _) (h.iy.const_mul _), avg_mul, avg_mul]

theorem meanI (h : f.OnWindow T) :
    avg T f.I = Dinv f.a f.b (avg T f.x) (avg T f.y) := by
  unfold I Dinv
  rw [avg_add (h.ix.const_mul _) (h.iy.const_mul _), avg_mul, avg_mul]

theorem meanP (h : f.OnWindow T) :
    avg T f.P = Pnet f.a f.b (avg T f.p₁) (avg T f.p₂) := by
  unfold P Pnet
  rw [avg_add (h.ip₁.const_mul _) (h.ip₂.const_mul _), avg_mul, avg_mul]

theorem quadratic (h : f.OnWindow T) :
    Quadratic (avg T f.D) (avg T f.I) (f.F - avg T f.P) (avg T f.P) (avg T f.W) := by
  have e : f.F - avg T f.P = avg T f.C := sub_eq_iff_eq_add'.mpr h.force.symm
  rw [e]
  exact avg_quadratic h.pos
    ((h.ix.const_mul f.a.w).add (h.iy.const_mul f.b.w))
    ((h.ix.const_mul f.a.u).add (h.iy.const_mul f.b.u)) h.iC h.iP h.iW
    (h.solves.mono fun _ ht => weighted_product_bessel _ _ ht.geom₁ ht.geom₂)

/-- Finite-window floor with energy drift and unequal sublattice velocities. -/
theorem finite_floor (h : f.OnWindow T) (hF : 0 < f.F) :
    0 < avg T f.D ∧ 0 < avg T f.I ∧
    (f.F-avg T f.P)^2 / avg T f.D + (avg T f.P)^2 / avg T f.I ≤ f.F*f.corrected T ∧
    floorValue f.F (avg T f.D) (avg T f.I) (avg T f.P) ≤ f.corrected T := by
  have hq := h.quadratic
  rw [h.meanD, h.meanI, h.corrected_power hF] at hq
  rw [h.meanD, h.meanI]
  exact mobility _ _ (avg_nonneg h.pos fun t => (f.q t).dx_nonneg)
    (avg_nonneg h.pos fun t => (f.l t).dx_nonneg) hF hq

end OnWindow
end Flow

end MicromagneticDynamicsLaw.Ferri
