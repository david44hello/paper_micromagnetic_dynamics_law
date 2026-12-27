-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriDynamics

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

def Cesaro (f : ℝ → ℝ) (v : ℝ) : Prop := Tendsto (fun T => avg T f) atTop (𝓝 v)

namespace Flow
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : Flow H} {v x y p q τ d : ℝ}

/-- Binding requires only equality of the limiting signed velocities. -/
structure Bound (f : Flow H) (v : ℝ) : Prop where
  windows : ∀ T, 0 < T → f.OnWindow T
  v₁ : Cesaro f.v₁ v
  v₂ : Cesaro f.v₂ v

/-- Long-time energy balance, with convergence of the weighted dissipation
deduced from the two velocities and sublinear energy drift. -/
theorem Bound.power (h : f.Bound v) (hE : Tendsto f.δ atTop (𝓝 0)) :
    Cesaro f.W (f.F*v) := by
  have e : f.F*v = 2*f.S*f.B*(f.a.M*v-f.b.M*v) - 0 := by unfold F; ring
  rw [e]
  have h₁ := h.v₁
  have h₂ := h.v₂
  unfold Cesaro at *
  exact ((((h₁.const_mul f.a.M).sub (h₂.const_mul f.b.M)).const_mul
    (2*f.S*f.B)).sub hE).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun T ht => (h.windows T ht).power.symm)

/-- Theorem 1.5(a). No strict lower bound on the spatial derivative norms
is needed, and no limiting ratio is taken until positivity is established. -/
theorem Bound.long_floor (h : f.Bound v) (hF : 0 < f.F) (hE : Tendsto f.δ atTop (𝓝 0))
    (hx : Cesaro f.x x) (hy : Cesaro f.y y) (hp : Cesaro f.p₁ p) (hq : Cesaro f.p₂ q) :
    0 < Dα f.a f.b x y ∧ 0 < Dinv f.a f.b x y ∧
      (f.F - Pnet f.a f.b p q)^2 / Dα f.a f.b x y +
        (Pnet f.a f.b p q)^2 / Dinv f.a f.b x y ≤ f.F*v ∧
      floorValue f.F (Dα f.a f.b x y) (Dinv f.a f.b x y) (Pnet f.a f.b p q) ≤ v := by
  unfold Cesaro at hx hy hp hq
  have pos := eventually_gt_atTop (0 : ℝ)
  have xx := ge_of_tendsto hx (pos.mono fun _ ht => avg_nonneg ht fun t => (f.q t).dx_nonneg)
  have yy := ge_of_tendsto hy (pos.mono fun _ ht => avg_nonneg ht fun t => (f.l t).dx_nonneg)
  have hd : Cesaro f.D (Dα f.a f.b x y) :=
    ((hx.const_mul f.a.w).add (hy.const_mul f.b.w)).congr'
      (pos.mono fun T ht => (h.windows T ht).meanD.symm)
  have hi : Cesaro f.I (Dinv f.a f.b x y) :=
    ((hx.const_mul f.a.u).add (hy.const_mul f.b.u)).congr'
      (pos.mono fun T ht => (h.windows T ht).meanI.symm)
  have hP : Cesaro f.P (Pnet f.a f.b p q) :=
    ((hp.const_mul f.a.s).add (hq.const_mul f.b.s)).congr'
      (pos.mono fun T ht => (h.windows T ht).meanP.symm)
  unfold Cesaro at hP
  exact mobility f.a f.b xx yy hF
    (lim_quadratic (fun T ht => (h.windows T ht).quadratic)
      hd hi (hP.const_sub f.F) hP (h.power hE))

/-- Existence and value of the limiting net azimuthal Gilbert drag. -/
theorem Bound.drag_limit (h : f.Bound v) (hτ : Cesaro f.τ τ) :
    Cesaro f.drag (2*f.S*(f.a.s-f.b.s)*v - τ) := by
  have h₁ := h.v₁
  have h₂ := h.v₂
  unfold Cesaro at *
  rw [show 2*f.S*(f.a.s-f.b.s)*v = 2*f.S*(f.a.s*v-f.b.s*v) by ring]
  refine ((((h₁.const_mul f.a.s).sub (h₂.const_mul f.b.s)).const_mul
    (2*f.S)).sub hτ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  exact sub_eq_iff_eq_add'.mpr (h.windows T ht).spin

/-- Theorem 1.5(b), simultaneous rotation balance. -/
theorem Bound.spin (h : f.Bound v) (hτ : Cesaro f.τ τ) (hd : Cesaro f.drag d) :
    2*f.S*(f.a.s-f.b.s)*v = τ + d :=
  sub_eq_iff_eq_add'.mp (tendsto_nhds_unique (h.drag_limit hτ) hd)

theorem Bound.compensation (h : f.Bound v) (hs : f.a.s = f.b.s)
    (hτ : Cesaro f.τ τ) : Cesaro f.drag (-τ) := by
  simpa only [hs, sub_self, mul_zero, zero_mul, zero_sub] using h.drag_limit hτ

theorem Bound.ceiling (h : f.Bound v) (hs : f.a.s ≠ f.b.s)
    (hd : Cesaro f.drag 0) (hτ : Cesaro f.τ τ) {k : ℝ}
    (hk : ∀ T, 0 < T → ∀ᵐ t ∂window T, |f.τ t| ≤ k) :
    |v| ≤ k/(2*f.S*|f.a.s-f.b.s|) := by
  have ht : |τ| ≤ k := by
    unfold Cesaro at hτ
    apply le_of_tendsto hτ.abs
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hi := (h.windows T hT).iτ
    have h₁ := avg_mono hT (integrable_const (-k)) hi
      ((hk T hT).mono fun _ he => (abs_le.mp he).1)
    have h₂ := avg_mono hT hi (integrable_const k)
      ((hk T hT).mono fun _ he => (abs_le.mp he).2)
    rw [avg_const hT] at h₁ h₂
    exact abs_le.mpr ⟨h₁, h₂⟩
  have he := h.spin hτ hd
  rw [add_zero] at he
  rw [← he, abs_mul, abs_mul, abs_of_pos (show 0 < 2*f.S from mul_pos (by norm_num) f.area)] at ht
  rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) f.area) (abs_pos.mpr (sub_ne_zero.mpr hs))),
    mul_comm]
  exact ht

end Flow

/-- The ceiling diverges in either direction of approach to compensation. -/
theorem ceiling_diverges {S k : ℝ} (hS : 0 < S) (hk : 0 < k) (s : ℝ) :
    Tendsto (fun r => k/(2*S*|r-s|)) (𝓝[≠] s) atTop := by
  have hd : Tendsto (fun r => 2*S*|r-s|) (𝓝[≠] s) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have he := (show Tendsto (fun r : ℝ => r) (𝓝[≠] s) (𝓝 s) from
        tendsto_id.mono_right nhdsWithin_le_nhds).sub_const s
      simpa using he.abs.const_mul (2*S)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos (mul_pos (by norm_num) hS) (abs_pos.mpr (sub_ne_zero.mpr hr))
  simp only [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp hd).const_mul_atTop hk

/-- With equal spin density, distinct gyromagnetic ratios and nonzero
field, the net Zeeman force is nonzero. -/
theorem distinct_compensations {H : Type*} (f : Flow H)
    (hs : f.a.s = f.b.s) (hγ : f.a.γ ≠ f.b.γ) (hB : f.B ≠ 0) : f.F ≠ 0 := by
  have hm : f.a.M ≠ f.b.M := by
    intro he
    unfold Material.s at hs
    rw [he] at hs
    exact hγ (mul_left_cancel₀ f.b.hM.ne'
      ((div_eq_div_iff f.a.hγ.ne' f.b.hγ.ne').mp hs).symm)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero f.area.ne') hB) (sub_ne_zero.mpr hm)

end MicromagneticDynamicsLaw.Ferri
