-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.FerriJointDensity
public import MicromagneticDynamicsLaw.FerriBridgeEnds

@[expose] public section

noncomputable section

namespace MicromagneticDynamicsLaw.FerriJoint

open MeasureTheory Filter Topology Noether
open scoped RealInnerProductSpace

open Ferri Ferri.Bridge

variable {S : Type*} [MeasurableSpace S]

/-- Data from a smooth ambient extension on the product of the unit spheres.
The last three estimates are the uniform gradient bound, Lipschitz gradient
bound and Taylor inequality. The gradients at the two ends may be nonzero
in the two normal directions. Only the total end values must coincide. -/
structure Ambient (S : Type*) [MeasurableSpace S] where
  Φ : S × V × V → ℝ
  G : S × V × V → V × V
  meas : Measurable Φ
  grad_meas : Measurable G
  equal_ends : ∀ s, Φ (s,axis,-axis) = Φ (s,-axis,axis)
  critical : ∀ s e, e = axis ∨ e = -axis →
    tangent e (G (s,e,-e)).1 = 0 ∧ tangent (-e) (G (s,e,-e)).2 = 0
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ s m n, ‖m‖ = 1 → ‖n‖ = 1 → ‖G (s,m,n)‖ ≤ C
  lipschitz : ∀ s m n v z, ‖m‖ = 1 → ‖n‖ = 1 → ‖v‖ = 1 → ‖z‖ = 1 →
    ‖G (s,v,z) - G (s,m,n)‖ ≤ C * (‖v-m‖ + ‖z-n‖)
  taylor : ∀ s m n v z, ‖m‖ = 1 → ‖n‖ = 1 → ‖v‖ = 1 → ‖z‖ = 1 →
    |Φ (s,v,z) - Φ (s,m,n) - (⟪(G (s,m,n)).1, v-m⟫ + ⟪(G (s,m,n)).2, z-n⟫)| ≤
      C * (‖v-m‖^2 + ‖z-n‖^2)

namespace Ambient

theorem axis_norm : ‖axis‖ = 1 := ez_axis ▸ ez_norm

theorem pole_cases {e : V} (he : ‖e‖ = 1) (hx : e 0 = 0) (hy : e 1 = 0) :
    e = axis ∨ e = -axis := by
  have h : e = e 2 • axis := by
    ext i
    fin_cases i <;> simp [axis,hx,hy]
  have hc : |e 2| = 1 := by
    calc
      |e 2| = ‖e 2 • axis‖ := by rw [norm_smul, axis_norm, mul_one, Real.norm_eq_abs]
      _ = 1 := (congrArg norm h.symm).trans he
  rcases le_total 0 (e 2) with ha | ha
  · rw [abs_of_nonneg ha] at hc
    exact Or.inl (h.trans (by rw [hc,one_smul]))
  · rw [abs_of_nonpos ha] at hc
    have hd : e 2 = -1 := by linarith
    exact Or.inr (h.trans (by rw [hd,neg_one_smul]))

/-- Estimate for projected gradients at a critical pole. -/
theorem tangent_bound {m e g k : V} {C : ℝ} (hm : ‖m‖ = 1) (he : ‖e‖ = 1)
    (hg : ‖g‖ ≤ C) (hk : tangent e k = 0) :
    ‖tangent m g‖ ≤ 2*‖g-k‖ + 2*C*‖m-e‖ := by
  have h₁ : |⟪m,g⟫| ≤ C := (abs_real_inner_le_norm m g).trans (by rw [hm,one_mul]; exact hg)
  have h₂ : |⟪m,g⟫ - ⟪e,k⟫| ≤ C*‖m-e‖ + ‖g-k‖ := by
    have hi : ⟪m,g⟫ - ⟪e,k⟫ = ⟪m-e,g⟫ + ⟪e,g-k⟫ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hi]
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_real_inner_le_norm _ _).trans ?_) ((abs_real_inner_le_norm _ _).trans ?_)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    · rw [he,one_mul]
  have h : tangent m g = (g-k) - (⟪m,g⟫ • (m-e) + (⟪m,g⟫-⟪e,k⟫) • e) := by
    rw [← sub_zero (tangent m g), ← hk]
    simp only [tangent, smul_sub, sub_smul]
    abel
  rw [h]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (le_refl _) (norm_add_le _ _)).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he, mul_one]
  linarith only [h₂, mul_le_mul_of_nonneg_right h₁ (norm_nonneg (m-e))]

/-- Correcting the ambient linear term by its normal projection costs
only a quadratic chord error on the unit sphere. -/
theorem normal_bound {m v g : V} {C : ℝ} (hm : ‖m‖ = 1) (hv : ‖v‖ = 1) (hg : ‖g‖ ≤ C) :
    |⟪g,v-m⟫ - ⟪tangent m g,v-m⟫| ≤ C * ‖v-m‖^2 := by
  have h : |⟪m,g⟫| ≤ C := (abs_real_inner_le_norm m g).trans (by rw [hm,one_mul]; exact hg)
  rw [tangent, inner_sub_left, sub_sub_cancel, real_inner_smul_left, chord hm hv,
    abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    abs_of_nonneg (sq_nonneg ‖v-m‖), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg ⟪m,g⟫]) (sq_nonneg _)

variable (A : Ambient S)

/-- Project onto the two tangent spaces at the physical pair. -/
def projected (p : S × V × V) :=
  (tangent p.2.1 (A.G p).1, tangent p.2.2 (A.G p).2)

theorem projected_meas : Measurable A.projected := by
  have ht : Continuous (fun p : V × V => tangent p.1 p.2) := by
    have hi : Continuous (fun p : V × V => ⟪p.1,p.2⟫) := continuous_fst.inner continuous_snd
    exact continuous_snd.sub (hi.smul continuous_fst)
  exact (ht.measurable.comp (measurable_snd.fst.prodMk A.grad_meas.fst)).prodMk
    (ht.measurable.comp (measurable_snd.snd.prodMk A.grad_meas.snd))

theorem projected_bound (s : S) {m n e : V} (he : ‖e‖ = 1) (hx : e 0 = 0) (hy : e 1 = 0)
    (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) :
    ‖A.projected (s,m,n)‖ ≤ 4*A.C * (‖m-e‖ + ‖n-(-e)‖) := by
  have h₀ : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hg := A.bound s m n hm hn
  obtain ⟨hk,hl⟩ := A.critical s e (pole_cases he hx hy)
  have h := A.lipschitz s e (-e) m n he h₀ hm hn
  rw [projected, Prod.norm_def]
  apply max_le
  · apply (tangent_bound hm he ((norm_fst_le _).trans hg) hk).trans
    have hi : ‖(A.G (s,m,n)).1 - (A.G (s,e,-e)).1‖ ≤ A.C * (‖m-e‖ + ‖n-(-e)‖) :=
      (norm_fst_le _).trans h
    linarith only [hi, mul_nonneg A.nonneg (norm_nonneg (n- -e))]
  · apply (tangent_bound hn h₀ ((norm_snd_le _).trans hg) hl).trans
    have hi : ‖(A.G (s,m,n)).2 - (A.G (s,e,-e)).2‖ ≤ A.C * (‖m-e‖ + ‖n-(-e)‖) :=
      (norm_snd_le _).trans h
    linarith only [hi, mul_nonneg A.nonneg (norm_nonneg (m-e))]

theorem projected_taylor (s : S) {m n v z : V}
    (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) :
    |A.Φ (s,v,z) - A.Φ (s,m,n) -
      (⟪(A.projected (s,m,n)).1, v-m⟫ + ⟪(A.projected (s,m,n)).2, z-n⟫)| ≤
      4*A.C * (‖v-m‖^2 + ‖z-n‖^2) := by
  have hg := A.bound s m n hm hn
  have h₁ := normal_bound hm hv ((norm_fst_le (A.G (s,m,n))).trans hg)
  have h₂ := normal_bound hn hz ((norm_snd_le (A.G (s,m,n))).trans hg)
  have h := A.taylor s m n v z hm hn hv hz
  have hp := mul_nonneg A.nonneg (add_nonneg (sq_nonneg ‖v-m‖) (sq_nonneg ‖z-n‖))
  simp only [projected, abs_le] at *
  constructor <;> linarith only [h₁,h₂,h,hp]

/-- Subtract one common transverse end density and project the two
ambient gradients. This requires no split into independent layer energies. -/
def excess : Density S where
  Φ := fun p => A.Φ p - A.Φ (p.1,axis,-axis)
  G := A.projected
  meas := A.meas.sub (A.meas.comp (measurable_fst.prodMk measurable_const))
  grad_meas := A.projected_meas
  C := 4*A.C
  nonneg := mul_nonneg (by norm_num) A.nonneg
  ends := by
    intro s e he hx hy
    rcases pole_cases he hx hy with rfl | rfl
    · exact sub_self _
    · rw [neg_neg, A.equal_ends, sub_self]
  critical := fun s _ _ _ he hx hy hm hn => A.projected_bound s he hx hy hm hn
  taylor := by
    intro s m n v z hm hn hv hz
    rw [sub_sub_sub_cancel_right]
    exact A.projected_taylor s hm hn hv hz

/-- On arbitrary tangent L² test fields the normalized projected
variation is exactly the work of the two ambient gradients. The scalar
products are integrable even when the ambient gradients have normal tails. -/
theorem tangent_work {ν : Measure S} {R : Reference ν} (U : Tails R)
    {u w v z : Ferri.Bridge.Space ν} (hu : OnSphere R u) (hw : OnSphere R w)
    (hv : Tangent R u v) (hz : Tangent R w z) :
    let g := fun p => A.G (Density.state R u w p)
    Integrable (fun p => ⟪(g p).1, v p⟫) (cyl ν) ∧
    Integrable (fun p => ⟪(g p).2, -z p⟫) (cyl ν) ∧
    A.excess.variation R u w v z =
      (∫ p, ⟪(g p).1, v p⟫ ∂cyl ν) + (∫ p, ⟪(g p).2, -z p⟫ ∂cyl ν) := by
  intro g
  have h₁ : (fun p => ⟪(A.excess.G (Density.state R u w p)).1,v p⟫) =ᵐ[cyl ν]
      (fun p => ⟪(g p).1,v p⟫) := by
    filter_upwards [hv] with p hp
    change ⟪tangent (R.wall u p) (g p).1,v p⟫ = _
    rw [tangent, inner_sub_left, real_inner_smul_left, hp, mul_zero, sub_zero]
  have h₂ : (fun p => ⟪(A.excess.G (Density.state R u w p)).2,-z p⟫) =ᵐ[cyl ν]
      (fun p => ⟪(g p).2,-z p⟫) := by
    filter_upwards [hz] with p hp
    change ⟪tangent (-R.wall w p) (g p).2,-z p⟫ = _
    simp only [tangent, inner_sub_left, real_inner_smul_left, inner_neg_left, inner_neg_right,
      hp, neg_zero, mul_zero, sub_zero]
  obtain ⟨h,k⟩ := A.excess.grad_mem U hu hw
  exact ⟨(inner_integrable h (Lp.memLp v)).congr h₁,
    (inner_integrable k (Lp.memLp z).neg).congr h₂,
    congrArg₂ (· + ·) (integral_congr_ae h₁) (integral_congr_ae h₂)⟩

end Ambient

end MicromagneticDynamicsLaw.FerriJoint
