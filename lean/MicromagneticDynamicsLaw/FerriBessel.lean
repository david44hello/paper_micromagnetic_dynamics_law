-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Positive magnetic moment, gyromagnetic ratio and Gilbert damping. -/
structure Material where
  M : ℝ
  γ : ℝ
  α : ℝ
  hM : 0 < M
  hγ : 0 < γ
  hα : 0 < α

namespace Material
variable (a : Material)

def s := a.M / a.γ
def w := a.α * a.s
def u := a.s / a.α

theorem hs : 0 < a.s := div_pos a.hM a.hγ
theorem hw : 0 < a.w := mul_pos a.hα a.hs
theorem hu : 0 < a.u := div_pos a.hs a.hα

end Material

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The spatial and temporal derivatives, their rotations by m × ·, the
projected axis, azimuthal generator and tangential internal energy gradient.
They may all live in spatial L² even on an infinite cylinder. -/
structure Slice (E : Type*) where
  x : E
  p : E
  jx : E
  jp : E
  z : E
  r : E
  g : E

namespace Slice
variable (q : Slice H)

def Dx := ⟪q.x, q.x⟫
def Dt := ⟪q.p, q.p⟫
def C := -⟪q.x, q.p⟫
def P := ⟪q.jx, q.p⟫
def flux := ⟪q.z, q.p⟫
def torque := ⟪q.g, q.r⟫
def az := ⟪q.r, q.p⟫

theorem dx_nonneg : 0 ≤ q.Dx := real_inner_self_nonneg

/-- Tangent-plane identities used in the Hilbert space argument. -/
structure Geometry : Prop where
  orth : ⟪q.x, q.jx⟫ = 0
  iso : ⟪q.jx, q.jx⟫ = q.Dx
  skew : ⟪q.jp, q.x⟫ = -q.P
  power : ⟪q.jp, q.p⟫ = 0
  axial : ⟪q.jp, q.r⟫ = -q.flux
  perp : ⟪q.z, q.r⟫ = 0

/-- Positive weighted square of the residual after projection on −x and Jx/α. -/
theorem residual (h : q.Geometry) (a : Material) (b c : ℝ) :
    2*b*(a.w*q.C) + 2*c*(a.s*q.P) - b^2*(a.w*q.Dx) - c^2*(a.u*q.Dx) ≤
      a.w*q.Dt := by
  let y := q.p + b • q.x - (c/a.α) • q.jx
  have hy : 0 ≤ a.w * ⟪y,y⟫ := mul_nonneg a.hw.le real_inner_self_nonneg
  have eq : a.w * ⟪y,y⟫ = a.w*q.Dt -
      (2*b*(a.w*q.C) + 2*c*(a.s*q.P) - b^2*(a.w*q.Dx) - c^2*(a.u*q.Dx)) := by
    simp only [y, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm q.x q.p,
      real_inner_comm q.jx q.p, real_inner_comm q.x q.jx, h.orth, h.iso]
    unfold Material.w Material.u C P Dt Dx
    field_simp [a.hα.ne']
    ring
  exact sub_nonneg.mp (eq ▸ hy)

end Slice

variable (a b : Material)

def Dα (x y : ℝ) := a.w*x + b.w*y
def Dinv (x y : ℝ) := a.u*x + b.u*y
def Pnet (p q : ℝ) := a.s*p + b.s*q

/-- A form of Bessel's inequality stable under integration, limits and zero norms. -/
def Quadratic (D I C P W : ℝ) : Prop :=
  ∀ r t : ℝ, 2*r*C + 2*t*P - r^2*D - t^2*I ≤ W

/-- The two factors may have different real inner product spaces. -/
theorem weighted_product_bessel {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {q : Slice H} {l : Slice K} (hq : q.Geometry) (hl : l.Geometry) :
    Quadratic (Dα a b q.Dx l.Dx) (Dinv a b q.Dx l.Dx)
      (Dα a b q.C l.C) (Pnet a b q.P l.P) (Dα a b q.Dt l.Dt) := by
  intro r t
  unfold Dα Dinv Pnet
  linarith only [q.residual hq a r t, l.residual hl b r t]

/-- The two positive weights rule out either denominator vanishing alone.
Testing along the diagonal of the quadratic rules out simultaneous vanishing. -/
theorem positive_denominators {x y F P W : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : 0 < F) (h : Quadratic (Dα a b x y) (Dinv a b x y) (F-P) P W) :
    0 < Dα a b x y ∧ 0 < Dinv a b x y := by
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hz
    have ht := h ((W+1)/F) ((W+1)/F)
    simp only [Dα, Dinv, hz.1, hz.2, mul_zero, add_zero, sub_zero] at ht
    have hzero := h 0 0
    ring_nf at hzero
    field_simp [hF.ne'] at ht
    nlinarith
  unfold Dα Dinv
  rcases nz with h | h
  · exact ⟨add_pos_of_pos_of_nonneg (mul_pos a.hw (hx.lt_of_ne' h)) (mul_nonneg b.hw.le hy),
      add_pos_of_pos_of_nonneg (mul_pos a.hu (hx.lt_of_ne' h)) (mul_nonneg b.hu.le hy)⟩
  · exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg a.hw.le hx) (mul_pos b.hw (hy.lt_of_ne' h)),
      add_pos_of_nonneg_of_pos (mul_nonneg a.hu.le hx) (mul_pos b.hu (hy.lt_of_ne' h))⟩

theorem Quadratic.bessel {D I C P W : ℝ} (h : Quadratic D I C P W)
    (hD : 0 < D) (hI : 0 < I) : C^2/D + P^2/I ≤ W := by
  convert h (C/D) (P/I) using 1
  field_simp
  ring

def floorValue (F D I P : ℝ) : ℝ :=
  F / (D+I) + (D+I)/(F*D*I) * (P - I/(D+I)*F)^2

/-- Theorem 1.5(a), including positivity and the sharper two-term form
before completion of the square. -/
theorem mobility {x y F P v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hF : 0 < F)
    (h : Quadratic (Dα a b x y) (Dinv a b x y) (F-P) P (F*v)) :
    0 < Dα a b x y ∧ 0 < Dinv a b x y ∧
      (F-P)^2 / Dα a b x y + P^2 / Dinv a b x y ≤ F*v ∧
      floorValue F (Dα a b x y) (Dinv a b x y) P ≤ v := by
  obtain ⟨hd, hi⟩ := positive_denominators a b hx hy hF h
  have hb := h.bessel hd hi
  refine ⟨hd, hi, hb, (mul_le_mul_iff_right₀ hF).mp ?_⟩
  refine le_trans (le_of_eq ?_) hb
  unfold floorValue
  generalize Dα a b x y = D at *
  generalize Dinv a b x y = I at *
  field_simp
  ring

/-- As the second moment and the weighted contributions disappear, the
two-sublattice expression tends to the single-sublattice floor. -/
theorem single_limit {ι : Type*} {L : Filter ι} {F x p : ℝ}
    (hF : 0 < F) (hx : 0 < x) {force d i g : ι → ℝ}
    (hf : Tendsto force L (𝓝 F)) (hd : Tendsto d L (𝓝 0))
    (hi : Tendsto i L (𝓝 0)) (hg : Tendsto g L (𝓝 0)) :
    Tendsto (fun n => floorValue (force n) (a.w*x + d n) (a.u*x + i n) (p + g n)) L
      (𝓝 (a.α/(1+a.α^2)*(F/(a.s*x)) +
        (1+a.α^2)/(a.α*a.s*F*x) * (p-F/(1+a.α^2))^2)) := by
  have hw := a.hw
  have hu := a.hu
  have ha := a.hα
  have hs := a.hs
  have eq : a.α/(1+a.α^2)*(F/(a.s*x)) +
      (1+a.α^2)/(a.α*a.s*F*x) * (p-F/(1+a.α^2))^2 =
      floorValue F (a.w*x+0) (a.u*x+0) (p+0) := by
    simp only [add_zero, floorValue, Material.w, Material.u]
    field_simp
    ring
  rw [eq]
  unfold floorValue
  have hd' := hd.const_add (a.w*x)
  have hi' := hi.const_add (a.u*x)
  have ht := hd'.add hi'
  exact (hf.div ht (by positivity)).add
    ((ht.div ((hf.mul hd').mul hi') (by positivity)).mul
      (((hg.const_add p).sub ((hi'.div ht (by positivity)).mul hf)).pow 2))

end MicromagneticDynamicsLaw.Ferri
