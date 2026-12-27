-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeTests

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

variable [IsFiniteMeasure ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Matching physical constants and the analytic input to the coupled
translation theorem. The source of the reference Poisson problem has
unit strength. B in Flow denotes μ₀ H_z. -/
structure Model (C : Coupled ν K) (f : Flow (Space ν)) (a b : Path ν) : Prop where
  area : f.S = ν.real Set.univ
  moments : C.M = f.a.M ∧ C.N = f.b.M
  energy : f.E = internal C a b
  oriented : Oriented C.T
  covariant : C.D.Covariant C.R 1
  translations : ∀ w : Space ν, Continuous (fun x => Noether.translate ν x w)

/-- The spatial and temporal regularity, distributional equations and
natural boundary pairing on a finite window. -/
structure Solution (C : Coupled ν K) (J : TestSpace ν) (f : Flow (Space ν))
    (a b : Path ν) (T : ℝ) : Prop where
  positive : 0 < T
  first : a.AC T
  second : b.AC T
  sphere₁ : a.spherical C.R T
  sphere₂ : b.spherical C.R T
  regular₁ : Regular f.q T
  regular₂ : Regular f.l T
  pair : ∀ᵐ t ∂window T, AtTime C J a b (f.q t) (f.l t) t
  llg₁ : ∀ᵐ t ∂window T, Gilbert (f.q t) (C.R.wall (a.u t)) f.a f.B
  llg₂ : ∀ᵐ t ∂window T, Gilbert (f.l t) (-C.R.wall (b.u t)) f.b f.B

variable {C : Coupled ν K} {J : TestSpace ν} {a b : Path ν}
    {f : Flow (Space ν)} {t T : ℝ}

theorem Model.solves (h : Model C f a b) (ht : AtTime C J a b (f.q t) (f.l t) t)
    (he : Gilbert (f.q t) (C.R.wall (a.u t)) f.a f.B)
    (hl : Gilbert (f.l t) (-C.R.wall (b.u t)) f.b f.B) : f.Solves t := by
  have hq := ht.first_rep h.translations
  have hr := ht.second_rep h.translations
  obtain ⟨hx,hy⟩ := ht.ends h.oriented h.translations
  rw [← h.area] at hx hy
  exact ⟨hq.geometry, hr.geometry, hq.llg he, hr.llg hl,
    ht.translation h.covariant h.translations, hx, hy⟩

namespace Solution

omit [CompleteSpace K] in
theorem energy_ac (h : Solution C J f a b T) :
    AbsolutelyContinuousOnInterval (internal C a b) 0 T :=
  coupled_ac C h.first h.second h.sphere₁ h.sphere₂

omit [CompleteSpace K] in
theorem energy_chain (h : Solution C J f a b T) :
    (∫ t, f.rate t ∂window T) = internal C a b T - internal C a b 0 :=
  ac_chain h.positive h.energy_ac (h.pair.mono fun _ ht => ht.power)

/-- Translation stationarity, the energy chain rule, the signed axial
end tests and the azimuthal test are all derived. -/
theorem window_laws (h : Solution C J f a b T) (hm : Model C f a b) :
    f.OnWindow T ∧ f.τ =ᵐ[window T] torque C a b := by
  refine ⟨Flow.onWindow_of_regular h.positive h.regular₁ h.regular₂ ?_ ?_, ?_⟩
  · filter_upwards [h.pair, h.llg₁, h.llg₂] with t ht hu hw
    exact hm.solves ht hu hw
  · rw [hm.energy]
    exact h.energy_chain
  · exact h.pair.mono fun _ ht => ht.angle.deriv.symm

/-- Field-integral readings in the sign-reversed second chart. -/
theorem balances (h : Solution C J f a b T) (hm : Model C f a b) :
    avg T f.P + avg T f.C = f.F ∧
    avg T f.W = 2*f.S*f.B*(C.M*avg T f.v₁ - C.N*avg T f.v₂) -
      (internal C a b T - internal C a b 0)/T ∧
    2*f.S*(f.a.s*avg T f.v₁ - f.b.s*avg T f.v₂) =
      avg T (torque C a b) + avg T f.drag := by
  obtain ⟨hw,he⟩ := h.window_laws hm
  refine ⟨hw.force, ?_, ?_⟩
  · rw [hw.power, hm.moments.1, hm.moments.2, Flow.δ, hm.energy]
  · rw [← avg_congr he]
    exact hw.spin

theorem finite_floor (h : Solution C J f a b T) (hm : Model C f a b) (hF : 0 < f.F) :
    0 < avg T f.D ∧ 0 < avg T f.I ∧
    floorValue f.F (avg T f.D) (avg T f.I) (avg T f.P) ≤
      (C.M*avg T f.v₁ - C.N*avg T f.v₂)/(C.M-C.N) -
        (internal C a b T-internal C a b 0)/(f.F*T) := by
  have hw := (h.window_laws hm).1
  obtain ⟨hd,hi,_,hv⟩ := hw.finite_floor hF
  rw [Flow.corrected, hw.effective, hm.energy] at hv
  rw [hm.moments.1, hm.moments.2]
  exact ⟨hd, hi, hv⟩

end Solution

end Bridge

end MicromagneticDynamicsLaw.Ferri
