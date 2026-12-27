-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueEnvelope

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Film ν K} {J : TestSpace ν} {s γ α Hz W V B X : ℝ}

omit [CompleteSpace K] in
theorem dimensionless (p : Material F s γ) (ha : 0 < α) (hw : 0 < W)
    (hv : V ≤ envelope α (γ * Hz * W / 2) (γ * F.M * W / 4)) :
    V / (γ * F.M * W / 4) ≤ normalizedEnvelope α (2 * Hz / (α * F.M)) := by
  have hM := p.saturation
  have hg := p.gyro
  have hc : 0 < γ * F.M * W / 4 := by positivity
  have he : α * (γ * F.M * W / 4) * (2 * Hz / (α * F.M)) = γ * Hz * W / 2 := by
    field_simp
    ring
  rw [← MicromagneticDynamicsLaw.normalize α _ _ ha hc, he]
  exact div_le_div_of_nonneg_right hv hc.le

/-- The term arising from optimizing over a two-sided cap is continuous
in the cap and velocity and needs no limit of the torque itself. -/
theorem eliminate {v r b c d : ℝ} (hr : |r| ≤ c)
    (hq : v^2 + (v-r)^2 / α^2 ≤ b / α * (v-d)) :
    v^2 + (max (|v| - c) 0)^2 / α^2 ≤ b / α * (v-d) := by
  have h : max (|v| - c) 0 ≤ |v-r| :=
    max_le (by linarith only [abs_sub_abs_le_abs_sub v r, hr]) (abs_nonneg _)
  have h₂ := pow_le_pow_left₀ (le_max_right _ _) h 2
  rw [sq_abs] at h₂
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right h₂ (sq_nonneg _))).trans hq

theorem optimized {b c : ℝ} (ha : 0 < α) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hq : V^2 + (max (|V| - c) 0)^2 / α^2 ≤ b / α * V) :
    0 ≤ V ∧ V ≤ envelope α b c := by
  have hv : 0 ≤ V := by
    by_contra! hn
    have hp := sq_pos_of_ne_zero hn.ne
    linarith only [hp,hq,mul_nonpos_of_nonneg_of_nonpos (div_nonneg hb ha.le) hn.le,
      div_nonneg (sq_nonneg (max (|V|-c) 0)) (sq_nonneg α)]
  apply upper_bound α V (min V c) b c ha hb
  · rw [abs_of_nonneg (le_min hv hc)]
    exact min_le_right _ _
  · rw [abs_of_nonneg hv] at hq
    rcases le_total V c with h|h
    · rw [min_eq_left h, sub_self]
      rwa [max_eq_right (sub_nonpos.mpr h)] at hq
    · rw [min_eq_right h]
      rwa [max_eq_left (sub_nonneg.mpr h)] at hq

variable {ι : Type*} {t : ι → ℝ} {M : ∀ i, Path ν (t i)} {l : Filter ι} [l.NeBot]

/-- Theorem 1.2(c)(iii), allowing a cross-term correction with vanishing
mean and no limit assumption on the mean torque. The first inequality
is meaningful even at zero limiting width. -/
theorem optimized_limit (p : Material F s γ) (ha : 0 < α) (hh : 0 < Hz)
    (hu : Axial F.Φ) (hi : F.Di = 0) (hb : F.Db = 0)
    (h : ∀ᶠ i in l, Window (M i) F J α s Hz)
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V))
    (hc : Tendsto (fun i => crossRate (M i) F s) l (𝓝 0)) :
    let c := γ * F.M * W / 4
    let b := γ * Hz * W / 2
    V^2 + (max (|V|-c) 0)^2 / α^2 ≤ b / α * V ∧
    0 ≤ V ∧ V ≤ envelope α b c ∧ (W = 0 → V = 0) ∧
    (0 < W → V / c ≤ normalizedEnvelope α (2 * Hz / (α * F.M))) := by
  intro c b
  have hw₀ : 0 ≤ W := ge_of_tendsto hw
    (h.mono fun i hi' => div_nonneg (sq_nonneg _) hi'.weak.area.le)
  have hm := p.saturation
  have hg := p.gyro
  have hc' := ((hw.const_mul (γ * F.M)).div_const 4).add hc.abs
  rw [abs_zero, add_zero] at hc'
  have hleft := (hv.pow 2).add ((((hv.abs.sub hc').max
    (tendsto_const_nhds (x := (0:ℝ)))).pow 2).div_const (α^2))
  have hright := (((hw.const_mul (γ * Hz)).div_const 2).div_const α).mul
    (hv.sub (Limits.shift_limit (load F Hz) he))
  rw [sub_zero] at hright
  have hq : V^2 + (max (|V|-c) 0)^2 / α^2 ≤ b / α * V := by
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [h] with i h'
    have heq := h'.weak.quadratic ha p.spin h'.rotation
    rw [p.scale_width] at heq
    refine eliminate ?_ heq
    rw [(mean_split h'.evolution hu hi hb s).2]
    exact (abs_add_le _ _).trans (add_le_add (termI_average p h'.evolution h'.axis).2 le_rfl)
  obtain ⟨hn,hen⟩ := optimized ha (by unfold b; positivity) (by unfold c; positivity) hq
  refine ⟨hq,hn,hen,?_,fun hpos => dimensionless p ha hpos hen⟩
  intro hz
  have hz' : b = 0 := by simp [b,hz]
  rw [hz', zero_div, zero_mul] at hq
  exact sq_eq_zero_iff.mp (le_antisymm
    ((le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans hq)
    (sq_nonneg _))

/-- A finite stiffness limit guarantees a strictly positive normalization
by the same windows' geometric compatibility inequality. -/
theorem normalized_limit [IsFiniteMeasure ν]
    (p : Material F s γ) (ha : 0 < α) (hh : 0 < Hz)
    (hu : Axial F.Φ) (hi : F.Di = 0) (hb : F.Db = 0)
    (h : ∀ᶠ i in l, Window (M i) F J α s Hz)
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V))
    (hc : Tendsto (fun i => crossRate (M i) F s) l (𝓝 0)) :
    0 < W ∧ 0 ≤ V ∧ V / (γ * F.M * W / 4) ≤ normalizedEnvelope α (2 * Hz / (α * F.M)) := by
  have hp := (Limits.compatibility_limit (M := M)
    (h.mono fun _ h' => h'.weak.toGeometry) hx hw).2.2
  obtain ⟨_,hn,_,_,hd⟩ := optimized_limit p ha hh hu hi hb h he hw hv hc
  exact ⟨hp,hn,hd hp⟩

end MicromagneticDynamicsLaw.Torque
