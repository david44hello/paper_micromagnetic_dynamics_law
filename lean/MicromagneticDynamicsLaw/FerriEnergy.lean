-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriRotation

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

def translate (m : Y × ℝ → V) (z : ℝ) (y : Y × ℝ) := m (y.1,y.2+z)

/-- A pair of perturbations expressed in a normed space embedded in L²,
relative to the two profiles m and n. -/
def increments (i : K →L[ℝ] Slice.Space (cylinder ν)) (m n : Y × ℝ → V) (u : K × K)
    (m' n' : Y × ℝ → V) : Prop :=
  (fun y => m y + i u.1 y) =ᵐ[cylinder ν] m' ∧
  (fun y => n y + i u.2 y) =ᵐ[cylinder ν] n'

/-- Sufficient variational data at time t. One Fréchet derivative represents
the coupled natural boundary pairing on three tangent directions. Translation
and evolution curves are only required locally in the perturbation norm. -/
structure EnergyChart (i : K →L[ℝ] Slice.Space (cylinder ν))
    (E : Energy (Y × ℝ)) (m n : Magnet Y)
    (q l : Slice (Slice.Space (cylinder ν))) (t : ℝ) where
  G : K × K →L[ℝ] ℝ
  tan : K × K → Prop
  diff : Differential q l i (chart E (m t) (n t) i) G tan
  shift : ℝ → K × K
  dx : K × K
  shift_zero : shift 0 = 0
  shift_deriv : HasDerivAt shift dx 0
  shift_tan : tan dx
  shift_pair : i dx.1 = q.x ∧ i dx.2 = l.x
  shift_lift : ∀ᶠ z in 𝓝 0, increments i (m t) (n t) (shift z)
    (translate (m t) z) (translate (n t) z)
  time : ℝ → K × K
  dt : K × K
  time_zero : time t = 0
  time_deriv : HasDerivAt time dt t
  time_tan : tan dt
  time_pair : i dt.1 = q.p ∧ i dt.2 = l.p
  time_lift : ∀ᶠ z in 𝓝 t, increments i (m t) (n t) (time z) (m z) (n z)
  r : K × K
  rr : K × K
  rot_tan : tan r
  rot_pair : i r.1 = q.r ∧ i r.2 = l.r
  second₁ : ∀ᵐ y ∂cylinder ν, i rr.1 y = cross axis (q.r y)
  second₂ : ∀ᵐ y ∂cylinder ν, i rr.2 y = cross axis (l.r y)

def AeInvariant (ν : Measure Y) (E : Energy (Y × ℝ)) : Prop :=
  ∀ {u v u' v'}, u =ᵐ[cylinder ν] u' → v =ᵐ[cylinder ν] v' → E u v = E u' v'

namespace EnergyChart
variable {i : K →L[ℝ] Slice.Space (cylinder ν)} {E : Energy (Y × ℝ)} {m n : Magnet Y}
    {q l : Slice (Slice.Space (cylinder ν))} {t : ℝ}
    (h : EnergyChart i E m n q l t)
include h

theorem translation (he : AeInvariant ν E)
    (hs : ∀ᶠ z in 𝓝 0, E (translate (m t) z) (translate (n t) z) = E (m t) (n t)) :
    ⟪q.g,q.x⟫ + ⟪l.g,l.x⟫ = 0 := by
  have hd := h.diff.path h.shift_zero h.shift_deriv h.shift_tan
  rw [h.shift_pair.1, h.shift_pair.2] at hd
  have hc : HasDerivAt (fun _ : ℝ => E (m t) (n t)) (⟪q.g,q.x⟫ + ⟪l.g,l.x⟫) 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [h.shift_lift, hs] with z hz hc
    exact (he hz.1 hz.2 |>.trans hc).symm
  exact hc.unique (hasDerivAt_const _ _)

theorem temporal (he : AeInvariant ν E) :
    HasDerivAt (fun z => E (m z) (n z)) (⟪q.g,q.p⟫ + ⟪l.g,l.p⟫) t := by
  apply (h.diff.energy h.time_zero h.time_deriv h.time_tan
    h.time_pair.1 h.time_pair.2).congr_of_eventuallyEq
  exact h.time_lift.mono fun _ hz => (he hz.1 hz.2).symm

theorem rotation (he : AeInvariant ν E) (hq : q.Represents (m t)) (hl : l.Represents (n t)) :
    HasDerivAt (orbit E (m t) (n t)) (q.torque + l.torque) 0 :=
  torque_derivative he hq hl h.diff h.rot_pair.1 h.rot_pair.2 h.rot_tan h.second₁ h.second₂

end EnergyChart

namespace Flow

/-- Optional sufficient hypotheses replacing the translation and chain
rule inputs with differentiable lifts for one invariant energy. -/
structure VariationalWindow (f : Flow (Slice.Space (cylinder ν))) (m n : Magnet Y)
    (i : K →L[ℝ] Slice.Space (cylinder ν)) (E : Energy (Y × ℝ)) (T : ℝ) : Prop where
  positive : 0 < T
  section_area : f.S = ν.real Set.univ
  first : ∀ᵐ t ∂window T, EvolutionAt (f.q t) m 1 f.a f.B t
  second : ∀ᵐ t ∂window T, EvolutionAt (f.l t) n (-1) f.b f.B t
  regular₁ : Regular f.q T
  regular₂ : Regular f.l T
  energy_path : f.E = fun t => E (m t) (n t)
  ac : AbsolutelyContinuousOnInterval f.E 0 T
  ae : AeInvariant ν E
  invariant : ∀ᵐ t ∂window T, ∀ᶠ z in 𝓝 0,
    E (translate (m t) z) (translate (n t) z) = E (m t) (n t)
  charts : ∀ᵐ t ∂window T, Nonempty (EnergyChart i E m n (f.q t) (f.l t) t)

variable {f : Flow (Slice.Space (cylinder ν))} {m n : Magnet Y}
    {i : K →L[ℝ] Slice.Space (cylinder ν)} {E : Energy (Y × ℝ)} {T : ℝ}

theorem VariationalWindow.tests (h : f.VariationalWindow m n i E T) :
    f.FieldWindow m n T ∧
    ∀ᵐ t ∂window T, HasDerivAt (orbit E (m t) (n t)) (f.τ t) 0 := by
  refine ⟨⟨h.positive, h.section_area, h.first, h.second, h.regular₁, h.regular₂,
    ?_, h.ac, ?_⟩, ?_⟩
  · filter_upwards [h.invariant, h.charts] with t ht hc
    exact hc.some.translation h.ae ht
  · rw [h.energy_path]
    filter_upwards [h.charts] with t hc
    exact hc.some.temporal h.ae
  · filter_upwards [h.first, h.second, h.charts] with t hm hn hc
    exact hc.some.rotation h.ae hm.wall.rep hn.wall.rep

end Flow

end MicromagneticDynamicsLaw.Ferri
