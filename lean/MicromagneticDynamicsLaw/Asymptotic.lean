-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Mobility

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw

variable {ι : Type*} {l : Filter ι} [l.NeBot]

theorem floor_limit {v d D P : ι → ℝ} {V X Y : ℝ} {α s F : ℝ}
    (ha : 0 < α) (hs : 0 < s) (hf : 0 < F)
    (hv : Tendsto v l (𝓝 V)) (hd : Tendsto d l (𝓝 0))
    (hx : Tendsto D l (𝓝 X)) (hp : Tendsto P l (𝓝 Y)) (hX : 0 < X)
    (h : ∀ᶠ i in l, floorValue α s F (D i) (P i) ≤ v i - d i) :
    floorValue α s F X Y ≤ V := by
  have hL : Tendsto (fun i => floorValue α s F (D i) (P i)) l (𝓝 (floorValue α s F X Y)) := by
    unfold floorValue
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.div (tendsto_const_nhds.mul hx)
      (mul_pos hs hX).ne')).add
      ((tendsto_const_nhds.div (tendsto_const_nhds.mul hx)
        (mul_pos (mul_pos (mul_pos ha hs) hf) hX).ne').mul
          (((tendsto_const_nhds.mul hp).sub tendsto_const_nhds).pow 2))
  simpa only [sub_zero] using le_of_tendsto_of_tendsto hL (hv.sub hd) h

/-- Each summand of a nonnegative gap tends to zero exactly when the gap does. -/
theorem split_limit {d r v : ι → ℝ} {V k : ℝ} (hk : 0 < k)
    (h : ∀ᶠ i in l, v i = d i + k * r i)
    (hd : ∀ᶠ i in l, 0 ≤ d i) (hr : ∀ᶠ i in l, 0 ≤ r i)
    (hv : Tendsto v l (𝓝 V)) :
    V = 0 ↔ Tendsto d l (𝓝 0) ∧ Tendsto r l (𝓝 0) := by
  constructor
  · rintro rfl
    have hu : ∀ᶠ i in l, d i ≤ v i ∧ r i ≤ v i / k := by
      filter_upwards [h, hd, hr] with i hi hi' hi''
      rw [hi, le_div_iff₀ hk]
      exact ⟨le_add_of_nonneg_right (mul_nonneg hk.le hi''), by linarith⟩
    have hw : Tendsto (fun i => v i / k) l (𝓝 0) := by simpa using hv.div_const k
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv hd
        (hu.mono fun _ hi => hi.1),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw hr
        (hu.mono fun _ hi => hi.2)⟩
  · rintro ⟨hd', hr'⟩
    have hz : Tendsto (fun i => d i + k * r i) l (𝓝 0) := by
      simpa using hd'.add (hr'.const_mul k)
    exact tendsto_nhds_unique hv (hz.congr' (h.mono fun _ hi => hi.symm))

/-- The sign and pinning implications require no driven force equality. -/
theorem pinning (α u P D W S v : ℝ) (ha : 0 < α) (hS : 0 < S)
    (hd : 0 ≤ D) (hpow : α * D ≤ -u * P)
    (hflux : (2*S*v)^2 ≤ S * W * D) :
    u * P ≤ 0 ∧ (P = 0 → D = 0) ∧ (D = 0 → v = 0) := by
  refine ⟨by nlinarith, ?_, ?_⟩
  · intro h
    rw [h, mul_zero] at hpow
    exact le_antisymm (nonpos_of_mul_nonpos_right hpow ha) hd
  · rintro rfl
    rw [mul_zero] at hflux
    have hz := sq_eq_zero_iff.mp (le_antisymm hflux (sq_nonneg _))
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- The full adiabatic ceiling follows even with a dissipative defect. -/
theorem driven_ceiling (α s u P C X D : ℝ)
    (ha : 0 < α) (hs : 0 < s) (hx : 0 ≤ X) (hd : 0 ≤ D)
    (hb : s * P + α * s * C = 0)
    (hpow : α * D ≤ -u * P) (hcs : C ^ 2 + P ^ 2 ≤ X * D) :
    |P| ≤ (α / (1 + α ^ 2)) * |u| * X := by
  have hD : D ≤ -u * P / α := (le_div_iff₀ ha).2 (by rwa [mul_comm])
  exact (Theorem1.adiabatic_stt_precession_ceiling_and_pinning α s u P C X _
    ha hs hx (hd.trans hD) hb (mul_div_cancel₀ _ ha.ne')
    (hcs.trans (mul_le_mul_of_nonneg_left hD hx))).2.1

/-- A common filter includes both the full limit and every convergent subsequence.
No convergence of the correlation is needed, since the force equation fixes it. -/
theorem adiabatic_limit {P X D W v δ : ι → ℝ} {p x d w V : ℝ} {α s S u : ℝ}
    (ha : 0 < α) (hs : 0 < s) (hS : 0 < S)
    (hp : Tendsto P l (𝓝 p)) (hx : Tendsto X l (𝓝 x)) (hd : Tendsto D l (𝓝 d))
    (hw : Tendsto W l (𝓝 w)) (hv : Tendsto v l (𝓝 V)) (hδ : Tendsto δ l (𝓝 0))
    (hX : ∀ᶠ i in l, 0 ≤ X i) (hD : ∀ᶠ i in l, 0 ≤ D i)
    (hpow : ∀ᶠ i in l, α * D i ≤ -u * P i - δ i)
    (hflux : ∀ᶠ i in l, (2*S*v i)^2 ≤ S * W i * D i)
    (hcs : ∀ᶠ i in l, ∃ C, s * P i + α * s * C = 0 ∧ C^2 + P i^2 ≤ X i * D i) :
    u * p ≤ 0 ∧ |p| ≤ α / (1 + α ^ 2) * |u| * x ∧ (p = 0 → d = 0) ∧
      (d = 0 → V = 0) := by
  have h0 := ge_of_tendsto hd hD
  have h1 : α*d ≤ -u*p := by
    simpa only [sub_zero] using le_of_tendsto_of_tendsto (hd.const_mul α)
      ((hp.const_mul (-u)).sub hδ) hpow
  have h2 := le_of_tendsto_of_tendsto ((hv.const_mul (2*S)).pow 2)
    ((hw.const_mul S).mul hd) hflux
  have h3 : (-p / α)^2 + p^2 ≤ x * d := by
    refine le_of_tendsto_of_tendsto (((hp.neg.div_const α).pow 2).add (hp.pow 2))
      (hx.mul hd) ?_
    filter_upwards [hcs] with i hi
    obtain ⟨c, hc, hc'⟩ := hi
    have he : -(P i) / α = c := by
      apply (div_eq_iff ha.ne').mpr
      apply mul_left_cancel₀ hs.ne'
      linarith
    simpa only [he] using hc'
  have hz : s * p + α * s * (-p / α) = 0 := by field_simp; ring
  obtain ⟨hsign,hrest⟩ := pinning α u p d w S V ha hS h0 h1 h2
  exact ⟨hsign, driven_ceiling _ _ _ _ _ _ _ ha hs (ge_of_tendsto hx hX) h0 hz h1 h3, hrest⟩

end MicromagneticDynamicsLaw
