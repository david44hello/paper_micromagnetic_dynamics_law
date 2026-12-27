-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeFrames

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- The pointwise physical force prescribed by the two Gilbert terms
and the Zeeman field. -/
def force (A : Ferri.Material) (B : ℝ) (m p : V) :=
  (B*A.M) • tangent m axis - A.s • (cross m p + A.α • p)

theorem prescribed_force {q : Slice (Space ν)} {m : ℝ × S → V} {p x : Space ν}
    {A : Ferri.Material} {B : ℝ} (h : Encoding q m x p) (he : q.LLG A B) :
    ∀ᵐ y ∂cyl ν, q.g y = force A B (m y) (p y) := by
  rw [← h.dt]
  filter_upwards [gilbert_of_llg h he] with y hy
  rw [force, hy]
  abel

variable [IsFiniteMeasure ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

variable {C : Coupled ν K}

/-- Physical coefficients. The saturation moments agree with the
combined stray source and the field factor is μ₀ times the axial drive. -/
structure Parameters (C : Coupled ν K) where
  A : Ferri.Material
  B : Ferri.Material
  H : ℝ
  match₁ : C.M = A.M
  match₂ : C.N = B.M
  area : 0 < ν.real Set.univ

namespace Parameters
variable (P : Parameters C)

def field := C.μ₀ * P.H

def F := 2*ν.real Set.univ*C.μ₀*(C.M-C.N)*P.H

def flow (a b : Path ν) : Flow (Space ν) where
  a := P.A
  b := P.B
  S := ν.real Set.univ
  area := P.area
  B := P.field
  q := first C.T P.A P.field a
  l := second C.T P.B P.field b
  E := internal C a b

omit [CompleteSpace K] in
theorem force_eq (a b : Path ν) : (P.flow a b).F = P.F := by
  unfold Flow.F flow field F
  dsimp only
  rw [P.match₁, P.match₂]
  ring

/-- The two equations in weak form, using the actual physical magnetizations
and time derivatives. These are the only dynamical assumptions. -/
def WeakLLG (J : TestSpace ν) (a b : Path ν) (t : ℝ) :=
  C.WeakRobin J.jets (a.u t) (b.u t) (a.g t) (b.g t)
    (fun y => force P.A P.field (C.R.wall (a.u t) y) (a.p t y))
    (fun y => force P.B P.field (-C.R.wall (b.u t) y) (-b.p t y))

end Parameters

omit [CompleteSpace K] in
theorem robin_congr {Q : Set (Scalar ν × (Fin 3 → Scalar ν))}
    {u w : Space ν} {g h : Gradient ν} {f k f' k' : ℝ × S → V}
    (h₀ : C.WeakRobin Q u w g h f k)
    (hf : f' =ᵐ[cyl ν] f) (hk : k' =ᵐ[cyl ν] k) :
    C.WeakRobin Q u w g h f' k' := by
  intro v z i j hv hz ht ht'
  obtain ⟨hi, hj, he⟩ := h₀ v z i j hv hz ht ht'
  have e : (fun y => ⟪f' y,v y⟫) =ᵐ[cyl ν] (fun y => ⟪f y,v y⟫) :=
    hf.mono fun y hy => congrArg (fun w => ⟪w,v y⟫) hy
  have e' : (fun y => ⟪k' y,-z y⟫) =ᵐ[cyl ν] (fun y => ⟪k y,-z y⟫) :=
    hk.mono fun y hy => congrArg (fun w => ⟪w,-z y⟫) hy
  exact ⟨hi.congr e.symm, hj.congr e'.symm, by rw [integral_congr_ae e, integral_congr_ae e', he]⟩

variable {P : Parameters C} {J : TestSpace ν} {a b : Path ν} {t T : ℝ}

/-- Inputs on one time interval. All derivatives are derivatives of the
actual L² curves or distributional spatial derivatives against the test jets. -/
structure WeakWindow (P : Parameters C) (J : TestSpace ν) (a b : Path ν) (T : ℝ) : Prop where
  positive : 0 < T
  ac₁ : a.AC T
  ac₂ : b.AC T
  sphere₁ : a.spherical C.R T
  sphere₂ : b.spherical C.R T
  time₁ : MemLp a.p 2 (window T)
  time₂ : MemLp b.p 2 (window T)
  layer₁ : ∀ᵐ t ∂window T, Layer J C.R a t
  layer₂ : ∀ᵐ t ∂window T, Layer J C.R b t
  equation : ∀ᵐ t ∂window T, P.WeakLLG J a b t

omit [CompleteSpace K] in
theorem WeakWindow.solution (h : WeakWindow P J a b T) :
    Solution C J (P.flow a b) a b T := by
  refine ⟨h.positive, h.ac₁, h.ac₂, h.sphere₁, h.sphere₂,
    (both_regular C.T P.A P.field h.ac₁ h.time₁).1,
    (both_regular C.T P.B P.field h.ac₂ h.time₂).2, ?_, ?_, ?_⟩
  · filter_upwards [h.layer₁, h.layer₂, h.equation] with t hu hw he
    have hq := first_rep C.T P.A P.field a t hu.sphere.self_of_nhds
    have hl := second_rep C.T P.B P.field b t hw.sphere.self_of_nhds
    refine ⟨hu,hw,hq,hl,robin_congr he ?_ ?_⟩
    · exact prescribed_force hq (frame_llg P.A P.field _ _ _ _ _ _)
    · filter_upwards [prescribed_force hl (frame_llg P.B P.field _ _ _ _ _ _),
        Lp.coeFn_neg (b.p t)] with y hy hn
      simp only [hn, Pi.neg_apply] at hy
      exact hy
  · filter_upwards [h.layer₁] with t ht
    exact gilbert_of_llg (first_rep C.T P.A P.field a t ht.sphere.self_of_nhds)
      (frame_llg P.A P.field _ _ _ _ _ _)
  · filter_upwards [h.layer₂] with t ht
    exact gilbert_of_llg (second_rep C.T P.B P.field b t ht.sphere.self_of_nhds)
      (frame_llg P.B P.field _ _ _ _ _ _)

/-- External and reference assumptions, independent of the evolution. -/
structure Background (C : Coupled ν K) : Prop where
  orientation : Oriented C.T
  poisson : C.D.Covariant C.R 1
  continuity : ∀ w : Space ν, Continuous (fun x => Noether.translate ν x w)

theorem Background.model (h : Background C) (P : Parameters C) (a b : Path ν) :
    Model C (P.flow a b) a b :=
  ⟨rfl, ⟨P.match₁, P.match₂⟩, rfl, h.orientation, h.poisson, h.continuity⟩

theorem global (h : Background C) (he : ∀ T, 0 < T → WeakWindow P J a b T) :
    Global C J (P.flow a b) a b :=
  ⟨h.model P a b, fun T ht => (he T ht).solution⟩

end Bridge

end MicromagneticDynamicsLaw.Ferri
