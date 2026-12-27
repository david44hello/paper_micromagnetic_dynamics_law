-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMISurface
public import MicromagneticDynamicsLaw.Inputs.Published

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.GreenDomain

open MeasureTheory Filter Set DMI
open scoped Topology RealInnerProductSpace

/-- The volume and Euclidean surface measures refer to the same body. -/
abbrev body (Ω : Set Vec) : Measure Vec := volume.restrict Ω

abbrev surface (Ω : Set Vec) : Measure Vec := Published.area.restrict (frontier Ω)

def line (p : Vec) (i : Fin 3) (t : ℝ) : Vec :=
  p + t • EuclideanSpace.single i (1 : ℝ)

/-- ACL formulation of the scalar partial derivatives on an open body.
On almost every translate of each coordinate line, a representative agrees
a.e. with the given function and has the specified derivative a.e. in the
body. Absolute continuity is local on each open component of the slice. -/
def Partials (Ω : Set Vec) (u : Vec → ℝ) (d : Vec → Fin 3 → ℝ) : Prop :=
  ∀ i, ∀ᵐ p : Vec, ∃ f : ℝ → ℝ,
    (∀ a b, MapsTo (line p i) (uIcc a b) Ω → AbsolutelyContinuousOnInterval f a b) ∧
    ∀ᵐ t, line p i t ∈ Ω →
      f t = u (line p i t) ∧ HasDerivAt f (d (line p i t) i) t

variable {Ω : Set Vec} {u v : Vec → ℝ} {d e : Vec → Fin 3 → ℝ}

theorem Partials.mul (hu : Partials Ω u d) (hv : Partials Ω v e) :
    Partials Ω (fun p => u p * v p) (fun p i => u p * e p i + v p * d p i) := by
  intro i
  filter_upwards [hu i, hv i] with p hp hq
  obtain ⟨f, hf, hd⟩ := hp
  obtain ⟨g, hg, he⟩ := hq
  refine ⟨fun t => f t * g t, fun a b h => (hf a b h).mul (hg a b h), ?_⟩
  filter_upwards [hd, he] with t ht hs
  intro h
  obtain ⟨hft, hft'⟩ := ht h
  obtain ⟨hgt, hgt'⟩ := hs h
  refine ⟨by rw [hft, hgt], (hft'.mul hgt').congr_deriv ?_⟩
  rw [hft, hgt]
  ring

theorem Partials.sub (hu : Partials Ω u d) (hv : Partials Ω v e) :
    Partials Ω (fun p => u p - v p) (fun p i => d p i - e p i) := by
  intro i
  filter_upwards [hu i, hv i] with p hp hq
  obtain ⟨f, hf, hd⟩ := hp
  obtain ⟨g, hg, he⟩ := hq
  refine ⟨fun t => f t - g t, fun a b h => (hf a b h).sub (hg a b h), ?_⟩
  filter_upwards [hd, he] with t ht hs
  intro h
  exact ⟨congrArg₂ (· - ·) (ht h).1 (hs h).1, (ht h).2.sub (hs h).2⟩

/-- Constant linear combinations of the line representatives differentiate
with the same coefficients. -/
theorem Partials.linear (hu : Partials Ω u d) (hv : Partials Ω v e) (A B : ℝ) :
    Partials Ω (fun x => A * u x + B * v x) (fun x i => A * d x i + B * e x i) := by
  intro i
  filter_upwards [hu i, hv i] with q hp hq
  obtain ⟨f, hf, hd⟩ := hp
  obtain ⟨g, hg, he⟩ := hq
  refine ⟨fun t => A * f t + B * g t, fun l r h =>
    ((hf l r h).const_mul A).add ((hg l r h).const_mul B), ?_⟩
  filter_upwards [hd, he] with t ht hs
  intro h
  exact ⟨by rw [(ht h).1, (hs h).1], ((ht h).2.const_mul A).add ((hs h).2.const_mul B)⟩

/-- Interior mean error on a ball. Only the portion inside the body counts. -/
def meanError (Ω : Set Vec) (u : Vec → ℝ) (p : Vec) (a r : ℝ) : ℝ :=
  (∫ x in Metric.ball p r, |u x - a| ∂body Ω) / (body Ω).real (Metric.ball p r)

/-- Interior L¹ trace for a locally integrable function, independent of
values assigned on the boundary. Integrability is checked separately. -/
def TraceAt (Ω : Set Vec) (u : Vec → ℝ) (p : Vec) (a : ℝ) : Prop :=
  Tendsto (meanError Ω u p a) (𝓝[>] 0) (𝓝 0)

/-- Scalar Sobolev trace and Gauss–Green theorem in ACL form, taken as the
external analytic input for a fixed Lipschitz body and its outward unit
normal. For an infinite cylinder the global L¹ trace assertion is required.
There is no condition on a particular function, product or spin. -/
def ScalarGaussGreen (Ω : Set Vec) (n : Vec → Vec) : Prop :=
  ∀ (u : Vec → ℝ) (d : Vec → Fin 3 → ℝ), Integrable u (body Ω) →
    (∀ i, Integrable (fun x => d x i) (body Ω)) → Partials Ω u d →
    ∃ s : Vec → ℝ, Integrable s (surface Ω) ∧
      (∀ᵐ p ∂surface Ω, TraceAt Ω u p (s p)) ∧
      ∀ i, (∫ x, d x i ∂body Ω) = ∫ p, s p * n p i ∂surface Ω

variable {p : Vec} {a b : ℝ}

/-- Local integrability on all finite balls with the interior measure. -/
def BallL1 (Ω : Set Vec) (u : Vec → ℝ) : Prop :=
  ∀ p r, IntegrableOn u (Metric.ball p r) (body Ω)

theorem BallL1.error (hu : BallL1 Ω u) (p : Vec) (a r : ℝ) :
    IntegrableOn (fun x => |u x - a|) (Metric.ball p r) (body Ω) :=
  ((hu p r).sub (integrableOn_const measure_ball_ne_top)).abs

theorem meanError_nonneg (Ω : Set Vec) (u : Vec → ℝ) (p : Vec) (a r : ℝ) :
    0 ≤ meanError Ω u p a r :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) measureReal_nonneg

/-- At a boundary point the interior ball has positive volume for every
positive radius. Two mean traces of the same field therefore coincide. -/
theorem TraceAt.unique (hΩ : IsOpen Ω) (hp : p ∈ frontier Ω) (hu : BallL1 Ω u)
    (ha : TraceAt Ω u p a) (hb : TraceAt Ω u p b) : a = b := by
  have h : |a - b| ≤ (0 : ℝ) + 0 := by
    refine ge_of_tendsto (ha.add hb) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    let B := Metric.ball p r
    have hB : 0 < (body Ω).real B := by
      apply ENNReal.toReal_pos _ measure_ball_ne_top
      rw [body, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      exact ((Metric.isOpen_ball.inter hΩ).measure_pos volume
        (mem_closure_iff.mp (frontier_subset_closure hp) B Metric.isOpen_ball
          (Metric.mem_ball_self hr))).ne'
    have hle := integral_mono (μ := (body Ω).restrict B)
      (integrableOn_const (C := |a-b|) measure_ball_ne_top)
      ((hu.error p a r).add (hu.error p b r))
      (show ∀ x, |a-b| ≤ |u x - a| + |u x - b| from fun x => by
        rw [abs_sub_comm (u x) a]
        exact abs_sub_le _ _ _)
    change |a-b| ≤ meanError Ω u p a r + meanError Ω u p b r
    rw [meanError, meanError, ← add_div, le_div_iff₀ hB, mul_comm]
    simp only [B, Pi.add_apply] at hle
    rw [setIntegral_const, smul_eq_mul, integral_add (hu.error p a r) (hu.error p b r)] at hle
    exact hle
  rw [zero_add, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- Transfer a pair of interior mean traces using a pointwise error estimate. -/
theorem TraceAt.of_bound {w : Vec → ℝ} {c C : ℝ}
    (hu : BallL1 Ω u) (hv : BallL1 Ω v) (hw : BallL1 Ω w)
    (ha : TraceAt Ω u p a) (hb : TraceAt Ω v p b)
    (hle : ∀ᵐ x ∂body Ω, |w x - c| ≤ |u x - a| + C * |v x - b|) :
    TraceAt Ω w p c := by
  have ht := ha.add (hb.const_mul C)
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero (meanError_nonneg Ω w p c) (fun r => ?_) ht
  have h := integral_mono_ae (μ := (body Ω).restrict (Metric.ball p r))
    (hw.error p c r) ((hu.error p a r).add ((hv.error p b r).const_mul C))
    (ae_restrict_of_ae hle)
  simp only [Pi.add_apply] at h
  rw [integral_add (hu.error p a r) ((hv.error p b r).const_mul C),
    integral_const_mul] at h
  change meanError Ω w p c r ≤ meanError Ω u p a r + C * meanError Ω v p b r
  simp only [meanError, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h measureReal_nonneg

/-- Multiplication of mean traces needs boundedness of just one factor. -/
theorem TraceAt.mul (hu : BallL1 Ω u) (hv : BallL1 Ω v)
    (hub : ∀ᵐ x ∂body Ω, |u x| ≤ 1)
    (ha : TraceAt Ω u p a) (hb : TraceAt Ω v p b) :
    TraceAt Ω (fun x => u x * v x) p (a * b) := by
  have hw : BallL1 Ω (fun x => u x * v x) := fun q r =>
    (hv q r).bdd_mul (c := 1) (hu q r).aestronglyMeasurable (ae_restrict_of_ae hub)
  refine TraceAt.of_bound (C := |b|) hv hu hw hb ha ?_
  filter_upwards [hub] with x hx
  calc
    |u x * v x - a * b| = |u x * (v x - b) + b * (u x - a)| := by ring_nf
    _ ≤ |u x * (v x - b)| + |b * (u x - a)| := abs_add_le _ _
    _ ≤ |v x - b| + |b| * |u x - a| := by
      rw [abs_mul, abs_mul]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) hx

theorem ballL1_continuous (Ω : Set Vec) (hu : Continuous u) : BallL1 Ω u :=
  fun q r => (hu.continuousOn.integrableOn_compact (isCompact_closedBall q r)).mono_set
    Metric.ball_subset_closedBall

/-- A continuous reference takes its ordinary value as interior mean trace. -/
theorem trace_continuous (Ω : Set Vec) (hu : Continuous u) (p : Vec) :
    TraceAt Ω u p (u p) := by
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun r =>
    hc.trans_le (meanError_nonneg Ω u p (u p) r), ?_⟩
  intro c hc
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := p)) (c/2)
    (half_pos hc)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  have h := integral_mono_ae (μ := (body Ω).restrict (Metric.ball p r))
    ((ballL1_continuous Ω hu).error p (u p) r)
    (integrableOn_const (C := c/2) measure_ball_ne_top) (by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      simpa only [Real.dist_eq] using (hb ((Metric.mem_ball.mp hx).trans hr)).le)
  rw [setIntegral_const, smul_eq_mul] at h
  unfold meanError
  by_cases hμ : (body Ω).real (Metric.ball p r) = 0
  · simpa [hμ] using hc
  exact lt_of_le_of_lt ((div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hμ))).mpr
    (by rw [mul_comm]; exact h)) (half_lt_self hc)

theorem TraceAt.congr (ha : TraceAt Ω u p a) (he : u =ᵐ[body Ω] v) : TraceAt Ω v p a := by
  refine ha.congr' (Eventually.of_forall fun r => ?_)
  unfold meanError
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [hx]

theorem TraceAt.add (ha : TraceAt Ω u p a) (hb : TraceAt Ω v p b)
    (hu : BallL1 Ω u) (hv : BallL1 Ω v) :
    TraceAt Ω (fun x => u x + v x) p (a + b) := by
  refine TraceAt.of_bound (C := 1) hu hv (fun q r => (hu q r).add (hv q r)) ha hb ?_
  filter_upwards with x
  rw [one_mul, add_sub_add_comm]
  exact abs_add_le _ _

theorem TraceAt.const_mul (ha : TraceAt Ω u p a) (A : ℝ) :
    TraceAt Ω (fun x => A * u x) p (A * a) := by
  have ht := Tendsto.const_mul |A| ha
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [meanError, ← mul_sub, abs_mul, integral_const_mul, mul_div_assoc]

theorem TraceAt.linear (ha : TraceAt Ω u p a) (hb : TraceAt Ω v p b)
    (hu : BallL1 Ω u) (hv : BallL1 Ω v) (A B : ℝ) :
    TraceAt Ω (fun x => A * u x + B * v x) p (A * a + B * b) :=
  (ha.const_mul A).add (hb.const_mul B) (fun q r => (hu q r).const_mul A)
    (fun q r => (hv q r).const_mul B)

theorem TraceAt.add_continuous (hu : BallL1 Ω u) (hv : Continuous v)
    (ha : TraceAt Ω u p a) : TraceAt Ω (fun x => u x + v x) p (a + v p) :=
  ha.add (trace_continuous Ω hv p) hu (ballL1_continuous Ω hv)

end MicromagneticDynamicsLaw.GreenDomain
