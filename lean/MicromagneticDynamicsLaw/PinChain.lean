-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.Pinned

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PinChain

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open Pinned Pinned.Periodic Noether.Cylinder

/-! # Pinning on the wall graph

The pin energy is a functional of the L² perturbation and its three spatial
gradient fields. The derivative is taken on the constrained graph. Its
representation on tangent H¹ tests is a spatial first variation. No time
derivative or absolute continuity of the scalar pin energy is an input.
-/

section Graph

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- Coordinates of an affine wall and its full spatial gradient. -/
abbrev State (ν : Measure S) := Space ν × Noether.Gradient ν

def state (m : Motion ν) (t : ℝ) : State ν := (m.u t, m.g t)

variable [SigmaFinite ν]

def admissible (J : Noether.TestSpace ν) (R : Noether.Reference ν) : Set (State ν) :=
  {z | Noether.OnSphere R z.1 ∧ J.WeakGradient (R.wall z.1) z.2}

/-- The spatial first variation is required only for H¹ tangent directions.
The second test argument is the weak gradient of the first. -/
def IsVariation (J : Noether.TestSpace ν) (R : Noether.Reference ν)
    (F : State ν → ℝ) (z : State ν) (q : Space ν) : Prop :=
  ∃ A : State ν →L[ℝ] ℝ, HasFDerivWithinAt F A (admissible J R) z ∧
    ∀ v k, Noether.H1 J.jets v k → Noether.Tangent R z.1 v → A (v,k) = ⟪q,v⟫

variable {m : Motion ν} {T t : ℝ} {J : Noether.TestSpace ν} {R : Noether.Reference ν}
  {F : State ν → ℝ} {pin : ℝ → Space ν}

omit [SigmaFinite ν] in
theorem ac_gradient (h : m.AC T) : AbsolutelyContinuousOnInterval m.g 0 T := by
  let e := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Space ν)
  have hi (i : Fin 3) := (e i).lipschitzWith.comp_absolutelyContinuousOnInterval (h.gradient i)
  apply (((hi 0).add (hi 1)).add (hi 2)).congr
  intro r _
  funext i
  change (Pi.single (0 : Fin 3) (m.g r 0) : Noether.Gradient ν) i +
    (Pi.single (1 : Fin 3) (m.g r 1) : Noether.Gradient ν) i +
    (Pi.single (2 : Fin 3) (m.g r 2) : Noether.Gradient ν) i = m.g r i
  fin_cases i <;> simp

omit [SigmaFinite ν] in
theorem ac_state (h : m.AC T) : AbsolutelyContinuousOnInterval (state m) 0 T := by
  have hu := (ContinuousLinearMap.inl ℝ (Space ν) (Noether.Gradient ν)).lipschitzWith.comp_absolutelyContinuousOnInterval
    h.value
  have hg := (ContinuousLinearMap.inr ℝ (Space ν) (Noether.Gradient ν)).lipschitzWith.comp_absolutelyContinuousOnInterval
    (ac_gradient h)
  apply (hu.add hg).congr
  intro r _
  exact Prod.ext (add_zero (m.u r)) (zero_add (m.g r))

omit [SigmaFinite ν] in
theorem state_derivative {k : Noether.Gradient ν}
    (hd : Noether.StrongDerivative m.u m.g (m.p t) k t) :
    HasDerivAt (state m) (m.p t, k) t := by
  have hg : HasDerivAt m.g k t := hasDerivAt_pi.mpr hd.gradient
  exact hd.value.prodMk hg

/-- Tangency and the H¹ property of the velocity both follow by
differentiating spatial constraints near the time in question. -/
theorem chain_at {k : Noether.Gradient ν} {q : Space ν}
    (hd : Noether.StrongDerivative m.u m.g (m.p t) k t)
    (hs : ∀ᶠ s in 𝓝 t, state m s ∈ admissible J R)
    (hv : IsVariation J R F (state m t) q) :
    HasDerivAt (F ∘ state m) ⟪q,m.p t⟫ t := by
  obtain ⟨A, hA, ha⟩ := hv
  have ht := Noether.tangent_of_deriv hd.value (hs.mono fun _ hy => hy.1)
  have hw := Ferri.Bridge.time_H1 J (R := R) (a := m) hd (hs.mono fun _ hy => hy.2)
  rw [← ha _ _ hw ht]
  exact hA.comp_hasDerivAt t (state_derivative hd) hs

/-- Almost-everywhere chain rule. No Lipschitz hypothesis is needed here. -/
theorem chain_ae (h : Ferri.Bridge.Graph J R m T) (tails : Noether.Tails R)
    (hT : 0 < T) (hv : ∀ᵐ t ∂times T, IsVariation J R F (state m t) (pin t)) :
    ∀ᵐ t ∂times T, HasDerivAt (F ∘ state m) (pinPower m pin t) t := by
  filter_upwards [h.layer tails hT, hv] with t ht hv
  obtain ⟨k, hd⟩ := ht.time
  exact chain_at hd (ht.sphere.and ht.weak) hv

/-- Local Lipschitz continuity on the constrained graph suffices because
the range of the continuous wall on the closed time interval is compact. -/
theorem pin_ac (h : Ferri.Bridge.Graph J R m T) (tails : Noether.Tails R)
    (hT : 0 < T) (hl : LocallyLipschitzOn (admissible J R) F) :
    AbsolutelyContinuousOnInterval (F ∘ state m) 0 T := by
  have ha := ac_state h.ac
  have hc := isCompact_uIcc.image_of_continuousOn ha.continuousOn
  have hs : state m '' uIcc 0 T ⊆ admissible J R := by
    rw [uIcc_of_le hT.le]
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨h.sphere_everywhere tails hT r hr,
      Ferri.Bridge.weak_all hT h.ac h.weak r hr⟩
  obtain ⟨K, hK⟩ := (hl.mono hs).exists_lipschitzOnWith_of_compact hc
  exact hK.comp_absolutelyContinuousOnInterval (fun r hr => mem_image_of_mem _ hr) ha

/-- The spatial power integral evaluates on every closed subinterval. -/
theorem pin_increment (h : Ferri.Bridge.Graph J R m T) (tails : Noether.Tails R)
    (hT : 0 < T) (hl : LocallyLipschitzOn (admissible J R) F)
    (hv : ∀ᵐ t ∂times T, IsVariation J R F (state m t) (pin t))
    {a b : ℝ} (h₀ : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (∫ t in a..b, pinPower m pin t) = F (state m b) - F (state m a) :=
  increment_of_ac (pin_ac h tails hT hl) (chain_ae h tails hT hv) h₀ hab hb

end Graph

section PeriodicWall

variable {L h T : ℝ} [Fact (0 < L)]

/-- The regularity and LLG fields of the strong periodic wall.
This predicate makes no reference to a scalar pin energy. -/
structure Dynamics (B : Slab L h) (m : Wall L h) (pin : Variation L h)
    (T : ℝ) : Prop where
  positive : 0 < T
  ac : m.AC T
  velocity : MemLp m.p 2 (times T)
  tail : UniformL1 m.u T
  grad_tail : ∀ i, UniformL1 (fun t => m.g t i) T
  sphere : ∀ᵐ t ∂times T, Noether.OnSphere B.film.R (m.u t)
  spatial : ∀ᵐ t ∂times T, Noether.TestFamily.distributional (Noether.TestFamily.depth h)
    (B.magnetization m t) (m.g t)
  longitudinal : ∀ᵐ t ∂times T, ∃ k : Noether.Gradient (sectionMeasure L h),
    Noether.TestFamily.distributional (Noether.TestFamily.depth h) (m.g t 0) k
  temporal : ∀ᵐ t ∂times T, ∃ k, Noether.StrongDerivative m.u m.g (m.p t) k t
  llg : ∀ᵐ t ∂times T, ∃ (g H_eff : ℝ × AddCircle L × ℝ → Vec),
    Noether.TestFamily.Robin B.film (m.u t) (m.g t) g ∧
    ∀ᵐ y ∂Noether.cyl (sectionMeasure L h),
      (B.μ₀ * B.ref.M) • tangent (B.magnetization m t y) (H_eff y) =
        -g y - pin t y + (B.μ₀ * B.ref.M * B.drive.H) •
          tangent (B.magnetization m t y) Ferri.axis ∧
      Gilbert (B.magnetization m t y) (m.p t y) (B.drive.u • m.g t 0 y)
        (H_eff y) B.drive.pol B.drive.α B.drive.β B.drive.γ (B.drive.d y)

variable {B : Slab L h} {m : Wall L h} {pin : Variation L h}
  {F : State (sectionMeasure L h) → ℝ}

abbrev domain (B : Slab L h) :=
  admissible (Noether.TestFamily.interior L h) B.film.R

def Represents (B : Slab L h) (m : Wall L h) (pin : Variation L h)
    (F : State (sectionMeasure L h) → ℝ) (T : ℝ) : Prop :=
  ∀ᵐ t ∂times T, IsVariation (Noether.TestFamily.interior L h) B.film.R F (state m t) (pin t)


/-- Ambient C¹ energies provide the required local bound. The remaining
identity is the definition of a spatial L² representative on tangent H¹ tests. -/
theorem of_contDiff (hf : ContDiff ℝ 1 F)
    (hp : ∀ᵐ t ∂times T, ∀ v k,
      Noether.H1 (Noether.TestFamily.interior L h).jets v k →
      Noether.Tangent B.film.R (m.u t) v →
      fderiv ℝ F (state m t) (v,k) = ⟪pin t,v⟫) :
    Represents B m pin F T ∧ LocallyLipschitzOn (domain B) F := by
  refine ⟨?_, hf.locallyLipschitz.locallyLipschitzOn⟩
  unfold Represents
  filter_upwards [hp] with t ht
  exact ⟨_, (hf.differentiable one_ne_zero _).hasFDerivAt.hasFDerivWithinAt, ht⟩

namespace Dynamics

variable (hs : Dynamics B m pin T)
include hs

theorem graph :
    Ferri.Bridge.Graph (Noether.TestFamily.interior L h) B.film.R m T := by
  refine ⟨hs.ac,hs.velocity,hs.sphere,?_,hs.tail.all hs.positive hs.ac.value,
    fun t ht i => (hs.grad_tail i).all hs.positive (hs.ac.gradient i) t ht,?_,hs.temporal⟩
  · exact hs.spatial.mono fun _ ht => (Noether.TestFamily.interior_weak _ _).mpr ht
  · filter_upwards [hs.longitudinal] with t ht
    obtain ⟨k,hk⟩ := ht
    exact ⟨k,(Noether.TestFamily.interior_h1 _ _).mpr hk⟩

/-- The pinning field is used only via its spatial first variation.
The scalar derivative required by the periodic strong solution is derived. -/
theorem strong (hv : Represents B m pin F T) :
    Strong B m pin (F ∘ state m) T := by
  refine ⟨hs.positive, hs.ac, hs.velocity, hs.tail, hs.grad_tail, hs.sphere,
    hs.spatial, hs.longitudinal, hs.temporal, ?_, hs.llg⟩
  filter_upwards [chain_ae hs.graph B.film.T hs.positive hv] with t ht
  simpa only [pinPower, L2.inner_def] using ht

/-- The same variation, tested on the translation orbit, gives the negative
of the signed pinning force for the shift x ↦ x + a. -/
theorem translation (hv : Represents B m pin F T) :
    ∀ᵐ t ∂times T, HasDerivAt
      (fun a => F (B.film.R.move a (m.u t), Noether.moveGrad a (m.g t)))
      (-pinForce m pin t) 0 := by
  let J := Noether.TestFamily.interior L h
  filter_upwards [hs.graph.layer B.film.T hs.positive, hv] with t ht hvar
  obtain ⟨k, hk⟩ := ht.space
  have hu := ht.sphere.self_of_nhds
  have hw := ht.weak.self_of_nhds
  let path : Wall L h := ⟨fun a => B.film.R.move a (m.u t),
    fun a => Noether.moveGrad a (m.g t), fun _ => m.g t 0⟩
  have hd := J.strong_wall B.film.T B.background.translations hu hw hk
  have ha : ∀ᶠ a in 𝓝 (0:ℝ), state path a ∈ admissible J B.film.R :=
    .of_forall fun a => ⟨hu.move a, J.weakGradient_move hw a⟩
  have he : state path 0 = state m t := by simp [state, path]
  rw [pinForce, neg_neg]
  apply chain_at (m := path) hd ha
  rw [he]
  exact hvar

theorem ac_pin (hl : LocallyLipschitzOn (domain B) F) :
    AbsolutelyContinuousOnInterval (F ∘ state m) 0 T :=
  pin_ac hs.graph B.film.T hs.positive hl

/-- Endpoint formulas for displacement, pinning work, and total work
without pointwise differentiability assumptions on the scalar energies. -/
theorem increments (hv : Represents B m pin F T) (hl : LocallyLipschitzOn (domain B) F)
    {a b : ℝ} (h₀ : 0 ≤ a) (hab : a ≤ b) (hT : b ≤ T) :
    (∫ t in a..b, speed m t) = position m b - position m a ∧
    (∫ t in a..b, pinPower m pin t) = F (state m b) - F (state m a) ∧
    (∫ t in a..b, powerRate B.drive B.film.R m t) =
      (B.literal m b + F (state m b)) - (B.literal m a + F (state m a)) := by
  have h := hs.strong hv
  refine ⟨h.solution.displacement B.background h₀ hab hT,
    pin_increment hs.graph B.film.T hs.positive hl hv h₀ hab hT, ?_⟩
  exact increment_of_ac (E := fun t => B.literal m t + F (state m t))
    (h.literal_ac.add (hs.ac_pin hl)) (h.instantaneous.mono fun _ ht => ht.2.2) h₀ hab hT

theorem mean_power (hv : Represents B m pin F T) (hl : LocallyLipschitzOn (domain B) F) :
    let d := B.drive
    ((B.literal m T + F (state m T)) - (B.literal m 0 + F (state m 0))) / T +
      d.α * d.s * mean T (dissipation m) + d.s * d.u * mean T (phase B.film.R m) -
      d.β * d.s * d.u * mean T (correlation m) =
    d.load * mean T (speed m) + mean T (spinPower d B.film.R m) := by
  intro d
  have h := (hs.strong hv).solution
  have hi := h.finite B.background
  have hvel := h.speed_integrable.const_mul d.load
  have hp := h.spin_integrable.2
  have hw := hi.dt.const_mul (d.α * d.s)
  have hf := hi.top.const_mul (d.s * d.u)
  have hc := hi.corr.const_mul (d.β * d.s * d.u)
  have he : Ferri.avg T (powerRate d B.film.R m) =
      ((B.literal m T + F (state m T)) - (B.literal m 0 + F (state m 0))) / T := by
    rw [Ferri.avg, Ferri.window, ← intervalIntegral.integral_of_le hs.positive.le]
    exact congrArg (· / T) (hs.increments hv hl le_rfl hs.positive.le le_rfl).2.2
  rw [← he]
  unfold powerRate
  rw [Ferri.avg_add (((hvel.fun_add hp).sub' hw).sub' hf) hc,
    Ferri.avg_sub ((hvel.fun_add hp).sub' hw) hf, Ferri.avg_sub (hvel.fun_add hp) hw,
    Ferri.avg_add hvel hp, Ferri.avg_mul, Ferri.avg_mul, Ferri.avg_mul, Ferri.avg_mul]
  unfold mean
  ring

end Dynamics

/-- Theorem 1.1(a) for a locally Lipschitz functional with an a.e.
spatial first variation on the constrained graph. The conclusion includes
the literal internal plus pin energy and both averaged balances. -/
theorem theorem_1_1_a (hs : Dynamics B m pin T) (hv : Represents B m pin F T)
    (hl : LocallyLipschitzOn (domain B) F) :
    let U := F ∘ state m
    let d := B.drive
    let P := phase B.film.R m
    let N := netForce d B.film.R m pin
    let E := fun t => B.literal m t + U t
    let X := mean T (stiffness m)
    (∀ᵐ t ∂times T,
      HasDerivAt (position m) (speed m t) t ∧
      d.s * P t + d.α * d.s * correlation m t = N t ∧
      HasDerivAt E (powerRate d B.film.R m t) t ∧
      deriv E t + d.α * d.s * dissipation m t + d.s * d.u * P t -
        d.β * d.s * d.u * correlation m t = d.load * speed m t + spinPower d B.film.R m t) ∧
    AbsolutelyContinuousOnInterval U 0 T ∧ AbsolutelyContinuousOnInterval E 0 T ∧
    (∫ t in (0:ℝ)..T, pinPower m pin t) = U T - U 0 ∧
    (E T - E 0) / T + d.α * d.s * mean T (dissipation m) + d.s * d.u * mean T P -
      d.β * d.s * d.u * mean T (correlation m) =
      d.load * mean T (speed m) + mean T (spinPower d B.film.R m) ∧
    d.s * mean T P + d.α * d.s * mean T (correlation m) = mean T N ∧
    Integrable N (times T) ∧ 0 < X ∧
    d.α * d.s * mean T (dissipation m) ≥
      (1 / (d.α * d.s * X)) *
        ((d.α^2 / (1 + d.α^2)) * (mean T N)^2 +
          (1 + d.α^2) * (d.s * mean T P - mean T N / (1 + d.α^2))^2) := by
  intro U d P N E X
  have h := hs.strong hv
  have sol := h.solution
  have bg := B.background
  have hu := hs.ac_pin hl
  refine ⟨?_, hu, h.literal_ac.add hu,
    (hs.increments hv hl le_rfl hs.positive.le le_rfl).2.1,
    hs.mean_power hv hl, sol.mean_force bg, (sol.finite bg).net, sol.mean_stiffness_pos bg,
    sol.master_bound bg B.damping B.spin⟩
  filter_upwards [h.instantaneous] with t ht
  obtain ⟨hv,hf,hp⟩ := ht
  refine ⟨hv,hf,hp,?_⟩
  have he : deriv E t = powerRate d B.film.R m t := hp.deriv
  rw [he, powerRate]
  unfold P
  ring

end PeriodicWall


end MicromagneticDynamicsLaw.PinChain
