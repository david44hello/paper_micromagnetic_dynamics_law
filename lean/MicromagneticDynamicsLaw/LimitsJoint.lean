-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsMeans

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S ι : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {t : ι → ℝ} {M : ∀ i, Path ν (t i)} {l : Filter ι} {δ : ι → ℝ}
  {α s H X W V P R cap : ℝ}

/-- Both endpoints of the aligned bracket are attained. -/
def Joint (α s H A X W V : ℝ) :=
  V = floorSpeed α s H A X ∧ V = ceilingSpeed α s H W

/-- Normalized defect, energy change and the two physical mean-square errors. -/
def Vanishing (M : ∀ i, Path ν (t i)) (l : Filter ι) (δ c k : ι → ℝ) (α s H : ℝ) :=
  Tendsto (fun i => loss (M i) α s H (δ i)) l (𝓝 0) ∧
  Tendsto δ l (𝓝 0) ∧ Tendsto (fun i => motion (M i) (c i)) l (𝓝 0) ∧
  Tendsto (fun i => profile (M i) (k i)) l (𝓝 0)

variable [l.NeBot] [IsFiniteMeasure ν]

namespace Means
variable (h : Means M l δ α s H X W V 0)
include h

/-- Equality of the two endpoints alone forces the speed between them
to attain both. This gives a one-residual criterion as well. -/
theorem joint_profile (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {k : ι → ℝ} (hk : Tendsto k l (𝓝 (2/W))) :
    Joint α s H (ν.real univ) X W V ↔
      Tendsto (fun i => profile (M i) (k i)) l (𝓝 0) := by
  rw [← h.profile_iff ha hs hH hk]
  constructor
  · rintro ⟨hl,hu⟩
    exact hl.symm.trans hu
  · intro he
    obtain ⟨hl,hu⟩ := h.bracket ha hs hH
    exact ⟨le_antisymm (hu.trans_eq he.symm) hl, le_antisymm hu (he.symm.trans_le hl)⟩

/-- Theorem 1.2(e) on arbitrary convergent windows. The energy change
is sublinear as in the long-time hypotheses of the theorem. -/
theorem joint_iff (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {c k : ι → ℝ} (hc : Tendsto c l (𝓝 (floorSpeed α s H (ν.real univ) X)))
    (hk : Tendsto k l (𝓝 (2/W))) :
    Joint α s H (ν.real univ) X W V ↔ Vanishing M l δ c k α s H := by
  constructor
  · intro hj
    obtain ⟨hd,hm⟩ := (h.motion_iff ha hs hH hc).mp hj.1
    exact ⟨hd,h.shift,hm,(h.joint_profile ha hs hH hk).mp hj⟩
  · intro hz
    exact (h.joint_profile ha hs hH hk).mpr hz.2.2.2

/-- Equivalence with coefficients fixed at the limiting translation
speed and inverse half-width. -/
theorem fixed_iff (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) :
    Joint α s H (ν.real univ) X W V ↔
      Vanishing M l δ (fun _ => V) (fun _ => 2/W) α s H := by
  constructor
  · intro hj
    exact (h.joint_iff ha hs hH (c := fun _ => V)
      (by rw [← hj.1]; exact tendsto_const_nhds) tendsto_const_nhds).mp hj
  · intro hz
    exact (h.joint_profile ha hs hH tendsto_const_nhds).mpr hz.2.2.2

/-- The literal finite-window profile coefficient and best-fit
translational coefficient give the same characterization. -/
theorem fitted_iff (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) :
    Joint α s H (ν.real univ) X W V ↔
      Vanishing M l δ (fun i => (M i).correlation / (M i).stiffness)
        (fun i => 2 / (M i).width) α s H := by
  obtain ⟨hX,hW⟩ := h.compatibility.2
  refine h.joint_iff ha hs hH ?_ (tendsto_const_nhds.div h.width hW.ne')
  have hC : Tendsto (fun i => (M i).correlation) l (𝓝 (2 * ν.real univ * H / (α*s))) := by
    have hp := ((h.phase.const_mul s).const_sub (2 * ν.real univ * H)).div_const (α*s)
    rw [mul_zero, sub_zero] at hp
    apply hp.congr'
    filter_upwards [h.windows] with i hi
    apply (div_eq_iff (mul_pos ha hs).ne').2
    change (M i).load H - s * (M i).phase = _
    linarith only [hi.force]
  rw [floorSpeed, ← div_div]
  exact hC.div h.stiffness hX.ne'

/-- The rigid speed ratio, for any family attaining the lower bound. -/
theorem ratio (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hv : V = floorSpeed α s H (ν.real univ) X) :
    V / (H * W / (2*s) / α) = 4 * ν.real univ / (X * W) ∧
    4 * ν.real univ / (X * W) ≤ 1 :=
  speed_ratio ha hs hH h.area h.compatibility.2.1 h.compatibility.2.2 h.compatibility.1 hv

/-- On each window the translation speed may be different. -/
theorem rigid (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (hr : ∀ᶠ i in l, ∃ c : ℝ, (M i).p = (-c) • (M i).x) :
    V = floorSpeed α s H (ν.real univ) X ∧
    V / (H * W / (2*s) / α) = 4 * ν.real univ / (X * W) ∧
    4 * ν.real univ / (X * W) ≤ 1 := by
  have hf : Tendsto (fun i => (M i).speed) l (𝓝 (floorSpeed α s H (ν.real univ) X)) := by
    have hX := h.compatibility.2.1
    apply (tendsto_const_nhds.div (h.stiffness.const_mul (α*s)) (by positivity)).congr'
    filter_upwards [h.windows,hr] with i hi hi'
    obtain ⟨c,hc⟩ := hi'
    exact (hi.rigid ha hs hH hc).2.2.1.symm
  have hv := tendsto_nhds_unique h.speed hf
  exact ⟨hv,h.ratio ha hs hH hv⟩

/-- At the upper endpoint the weak azimuthal balance forces R = V
and the torque quadratic itself is sharp. -/
theorem subWalker_iff (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    {τ : ι → ℝ} (hr : ∀ᶠ i in l, Rotation (M i) α s (τ i))
    (ht : Tendsto (fun i => τ i / (2 * ν.real univ * s)) l (𝓝 R))
    (hc : |R| ≤ cap) (hb : H * W / (2*s) ≤ α * cap) :
    (V = floorSpeed α s H (ν.real univ) X ∧
      V = envelope α (H * W / (2*s)) cap ∧ R = V ∧
      V^2 + (V - R)^2 / α^2 = H * W / (2*s) / α * V) ↔
      Vanishing M l δ (fun _ => V) (fun _ => 2/W) α s H := by
  rw [← h.fixed_iff ha hs hH, envelope, ite_eq_left hb, Joint, ceiling_eq]
  constructor
  · exact fun hh => ⟨hh.1,hh.2.1⟩
  · rintro ⟨hl,hu⟩
    have hq := (h.capacity ha hs hH hr ht hc).1
    rw [← hu] at hq
    have hz : (V - R)^2 ≤ 0 := by
      have hn : (V - R)^2 / α^2 ≤ 0 := by linarith
      simpa using (div_le_iff₀ (by positivity : 0 < α^2)).mp hn
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
    refine ⟨hl,hu,heq.symm,?_⟩
    rw [← hu, ← heq, sub_self, zero_pow (by decide), zero_div, add_zero, sq]

end Means

end MicromagneticDynamicsLaw.Limits
