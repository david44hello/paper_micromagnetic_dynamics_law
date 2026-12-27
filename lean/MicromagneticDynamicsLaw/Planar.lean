-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.Forces
public import MicromagneticDynamicsLaw.SkyrmionWindows

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Skyrmion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma mixed_isometry (q : Spin μ) (x y : Field μ) (hy : q.Tangent y) :
    ⟪q.turn x,q.turn y⟫ = ⟪x,y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.unit, hy, q.turn_ae x, q.turn_ae y] with r hr ht hx hy
  simp only [hx, hy, J_inner _ _ _ hr, ht, zero_mul, sub_zero]

/-- Data at one time. The field g is the tangent first variation of the
total energy including the static Zeeman term. -/
structure Instant (μ : Measure Ω) where
  q : Spin μ
  x : Field μ
  y : Field μ
  p : Field μ
  g : Field μ
  tx : q.Tangent x
  ty : q.Tangent y

namespace Instant

variable (d : Instant μ)

def frame : Frame (Field μ) where
  X := d.x
  Y := d.y
  JX := d.q.turn d.x
  JY := d.q.turn d.y
  isoXX := mixed_isometry d.q _ _ d.tx
  isoXY := mixed_isometry d.q _ _ d.ty
  isoYY := mixed_isometry d.q _ _ d.ty
  skewX := (real_inner_comm _ _).trans (d.q.orth _)
  skewY := (real_inner_comm _ _).trans (d.q.orth _)
  skewXY := (real_inner_comm _ _).trans (d.q.skew _ _)

def data := d.frame.gram d.p

def current (α s : ℝ) (u : Plane) :=
  d.q.Force d.p (u.1 • d.x + u.2 • d.y) d.g 0 0 0 α 0 s

theorem tested (α s : ℝ) (u : Plane) (hs : 0 < s) (h : d.current α s u)
    (hx : ⟪d.g,d.x⟫ = 0) (hy : ⟪d.g,d.y⟫ = 0) :
    d.data.P + d.data.g • eps u + α • d.data.C = 0 ∧
      ⟪d.g,d.p⟫ + s * (α * d.data.Dt + dot u d.data.P) = 0 := by
  unfold current at h
  obtain ⟨h1,h2⟩ := d.q.planar_tests _ _ _ _ _ _ _ _ _ _ _ _ h hx (by simp)
  rw [add_comm (u.1 • d.x)] at h
  have h3 := (d.q.planar_tests d.y d.x _ _ _ _ _ _ _ _ _ _ h hy (by simp)).1
  rw [d.q.skew d.y d.x] at h3
  simp only [data, frame, Frame.gram, Frame.g, eps, dot, real_inner_self_eq_norm_sq]
  simp only [zero_mul, inner_zero_left, add_zero, sub_zero, neg_zero] at h1 h2 h3
  constructor
  · ext
    · apply mul_left_cancel₀ hs.ne'
      change s * (d.data.P.1 + d.data.g * u.2 + α * d.data.C.1) = s * 0
      simp only [data, frame, Frame.gram, Frame.g]
      linarith only [h1]
    · apply mul_left_cancel₀ hs.ne'
      change s * (d.data.P.2 + d.data.g * -u.1 + α * d.data.C.2) = s * 0
      simp only [data, frame, Frame.gram, Frame.g]
      linarith only [h3]
  · linarith only [h2]

end Instant

/-- Vanishing variation under a differentiable translation orbit. -/
theorem translation_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → ℝ) (u : ℝ → E) (x : E) (A' : E →L[ℝ] ℝ) (g dx : Field μ)
    (hu : HasDerivAt u x 0) (hd : HasFDerivAt A A' (u 0))
    (hvar : A' x = ⟪g,dx⟫) (hi : ∀ a, A (u a) = A (u 0)) :
    ⟪g,dx⟫ = 0 := by
  rw [← hvar]
  exact (hd.comp_hasDerivAt 0 hu).unique
    ((hasDerivAt_const (0:ℝ) (A (u 0))).congr_of_eventuallyEq (.of_forall hi))

theorem driven_windows (d : ℝ → Instant μ) (E : ℝ → ℝ) (α s : ℝ) (u : Plane)
    (hs : 0 < s) (h : ∀ t, 0 < t → (d t).current α s u)
    (ht : ∀ t, 0 < t → ⟪(d t).g,(d t).x⟫ = 0 ∧ ⟪(d t).g,(d t).y⟫ = 0)
    (hac : ∀ r, 0 < r → AbsolutelyContinuousOnInterval E 0 r)
    (hd : ∀ᵐ t, 0 < t → HasDerivAt E ⟪(d t).g,(d t).p⟫ t) :
    Gram.PureDrive (fun t => (d t).data) E α s u := by
  have he t (hr : 0 < t) :=
    (d t).tested α s u hs (h t hr) (ht t hr).1 (ht t hr).2
  constructor
  · exact fun t hr => (he t hr).1
  · intro r hr
    rw [← (hac r hr).integral_deriv_eq_sub, intervalIntegral.integral_of_le hr.le,
      ← integral_const_mul, ← eq_neg_iff_add_eq_zero, ← integral_neg]
    apply integral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hd] with t hdt
    intro ht'
    exact (hdt ht'.1).deriv.trans (eq_neg_of_add_eq_zero_left (he t ht'.1).2)

end MicromagneticDynamicsLaw.Skyrmion
