-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.FourierWall

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Fourier.Flat

open Set Real
open scoped ContDiff

variable {a : ℝ} (ha : 0 < a)

def cap : ContDiffBump a := ⟨a / 4, a / 2, div_pos ha (by norm_num), by linarith [ha]⟩

def correction (z : ℝ) := cap ha z * (a - z)

/-- Smooth modification of the normal coordinate, equal to z for |z| ≤ a/2
and constant near either face. -/
def flatten (z : ℝ) := z + correction ha z - correction ha (-z)

theorem smooth : ContDiff ℝ ∞ (flatten ha) := by
  have hc : ContDiff ℝ ∞ (correction ha) :=
    (cap ha).contDiff.mul (contDiff_const.sub contDiff_id)
  exact (contDiff_id.add hc).sub (hc.comp contDiff_id.neg)

theorem odd (z : ℝ) : flatten ha (-z) = -flatten ha z := by
  unfold flatten
  rw [neg_neg]
  ring

theorem off {z : ℝ} (hz : z ≤ a / 2) : correction ha z = 0 := by
  have he : cap ha z = 0 := by
    apply (cap ha).zero_of_le_dist
    change a/2 ≤ dist z a
    rw [Real.dist_eq,abs_of_neg (show z-a < 0 by linarith)]
    linarith
  rw [correction,he,zero_mul]

theorem middle {z : ℝ} (hz : |z| ≤ a/2) : flatten ha z = z := by
  rw [flatten, off ha ((le_abs_self _).trans hz), off ha ((neg_le_abs _).trans hz),
    add_zero, sub_zero]

theorem pos {z : ℝ} (hz : 0 < z) : 0 < flatten ha z := by
  rw [flatten, off ha (by linarith : -z ≤ a/2),sub_zero,correction]
  have hn : 0 ≤ cap ha z := (cap ha).nonneg
  have hl : cap ha z ≤ 1 := (cap ha).le_one
  rcases le_total a z with h|h
  · nlinarith
  · exact add_pos_of_pos_of_nonneg hz (mul_nonneg hn (sub_nonneg.mpr h))

theorem upper : flatten ha =ᶠ[𝓝 a] fun _ => a := by
  filter_upwards [Metric.closedBall_mem_nhds a (show 0 < a/4 by positivity),
    lt_mem_nhds ha] with z hz hz'
  have hc : cap ha z = 1 := (cap ha).one_of_mem_closedBall hz
  rw [flatten,off ha (by linarith : -z ≤ a/2),correction,hc]
  ring

theorem lower : flatten ha =ᶠ[𝓝 (-a)] fun _ => -a := by
  have ht : Tendsto (fun z : ℝ => -z) (𝓝 (-a)) (𝓝 a) := by
    simpa using (continuous_neg.tendsto (-a))
  filter_upwards [ht.eventually (upper ha)] with z hz
  change flatten ha (-z) = a at hz
  rw [odd] at hz
  linarith

/-- The configuration has unit length, is smooth, and has vanishing
normal derivative of the transverse spin at both faces. -/
theorem neumann (d δ : ℝ) :
    (∀ z x, ‖twist d δ (flatten ha z) x‖ ^ 2 + normal d x ^ 2 = 1) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => twist d δ (flatten ha p.1) p.2) ∧
    ∀ x, deriv (fun z => twist d δ (flatten ha z) x) a = 0 ∧
      deriv (fun z => twist d δ (flatten ha z) x) (-a) = 0 := by
  let t : ℝ × ℝ → ℝ × ℝ := fun p => (flatten ha p.1, p.2)
  have ht : ContDiff ℝ ∞ t := ((smooth ha).comp contDiff_fst).prodMk contDiff_snd
  have hc := (twist_smooth d δ).comp ht
  simp only [t, Function.comp_def, Function.uncurry] at hc
  refine ⟨fun z => wall_unit d δ (flatten ha z), hc, ?_⟩
  intro x
  constructor
  · have he : (fun z => twist d δ (flatten ha z) x) =ᶠ[𝓝 a] fun _ => twist d δ a x :=
      (upper ha).mono fun z hz => congrArg (fun w => twist d δ w x) hz
    rw [he.deriv_eq,deriv_const']
  · have he : (fun z => twist d δ (flatten ha z) x) =ᶠ[𝓝 (-a)] fun _ => twist d δ (-a) x :=
      (lower ha).mono fun z hz => congrArg (fun w => twist d δ w x) hz
    rw [he.deriv_eq,deriv_const']

theorem tanh_pos_limit {z : ℝ} (hz : 0 < z) :
    Tendsto (fun δ => tanh (z / δ)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have ht : Tendsto (fun δ => z / δ) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hz
  exact tanh_top.comp ht

theorem same_limit (z : ℝ) :
    Tendsto (fun δ => tanh (flatten ha z / δ) - tanh (z / δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rcases lt_trichotomy z 0 with h|h|h
  · have hp := neg_pos.mpr h
    have ht := (tanh_pos_limit (pos ha hp)).sub (tanh_pos_limit hp)
    simpa only [odd,neg_div,tanh_neg,neg_sub_neg,neg_sub,sub_self,neg_zero] using ht.neg
  · subst z
    rw [middle ha (by simp; positivity : |(0 : ℝ)| ≤ a/2)]
    simp
  · simpa only [sub_self] using (tanh_pos_limit (pos ha h)).sub (tanh_pos_limit h)

end MicromagneticDynamicsLaw.Fourier.Flat
