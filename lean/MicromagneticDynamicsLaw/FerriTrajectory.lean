-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriRegular
public import MicromagneticDynamicsLaw.FerriVariation

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Tangency follows by differentiating the unit constraint. -/
theorem unit_derivative {u : ℝ → V} {p : V} {t : ℝ}
    (hu : ∀ t, ⟪u t,u t⟫ = 1) (hp : HasDerivAt u p t) : ⟪u t,p⟫ = 0 := by
  have hi := hp.inner ℝ hp
  rw [show (fun z => ⟪u z,u z⟫) = fun _ => 1 from funext hu] at hi
  have h := hi.unique (hasDerivAt_const _ _)
  rw [real_inner_comm (u t) p] at h
  linarith

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

abbrev Magnet (Y : Type*) := ℝ → Y × ℝ → V

/-- A time slice of an actual unit-vector evolution on the cylinder. The
L² representatives for the two derivatives and their rotations agree with
the indicated vector fields a.e. The internal gradient is q.g. -/
structure EvolutionAt (q : Slice (Slice.Space (cylinder ν))) (m : Magnet Y)
    (σ : ℝ) (a : Material) (B t : ℝ) : Prop where
  unit : ∀ r y, ⟪m r y, m r y⟫ = 1
  space : ∀ᵐ y ∂cylinder ν, HasDerivAt (fun x => m t (y.1,x)) (q.x y) y.2
  time : ∀ᵐ y ∂cylinder ν, HasDerivAt (fun r => m r y) (q.p y) t
  rotX : ∀ᵐ y ∂cylinder ν, q.jx y = cross (m t y) (q.x y)
  rotP : ∀ᵐ y ∂cylinder ν, q.jp y = cross (m t y) (q.p y)
  proj : ∀ᵐ y ∂cylinder ν, q.z y = tangent (m t y) axis
  gen : ∀ᵐ y ∂cylinder ν, q.r y = cross axis (m t y)
  traces : ∀ᵐ y ∂ν, (∀ l r, AbsolutelyContinuousOnInterval (axial (m t) y) l r) ∧
    Tendsto (axial (m t) y) atBot (𝓝 σ) ∧ Tendsto (axial (m t) y) atTop (𝓝 (-σ))
  llg : ∀ᵐ y ∂cylinder ν, a.s • (cross (m t y) (q.p y) + a.α • q.p y) =
    -q.g y + (B*a.M) • tangent (m t y) axis

namespace EvolutionAt
variable {q : Slice (Slice.Space (cylinder ν))} {m : Magnet Y}
    {σ B t : ℝ} {a : Material}

omit [IsFiniteMeasure ν] in
theorem wall (h : EvolutionAt q m σ a B t) : Wall q (m t) σ := by
  refine ⟨?_, h.traces, ?_⟩
  · filter_upwards [h.space, h.time, h.rotX, h.rotP, h.proj, h.gen] with y hx ht jx jp z r
    exact ⟨h.unit t y, unit_derivative (fun x => h.unit t (y.1,x)) hx,
      unit_derivative (fun w => h.unit w y) ht, jx, jp, z, r⟩
  · filter_upwards [h.space] with y hx
    have he := (hasDerivAt_const y.2 axis).inner ℝ hx
    simpa using! he.deriv.symm

omit [IsFiniteMeasure ν] in
theorem flux (h : EvolutionAt q m σ a B t) :
    q.flux = ∫ y, deriv (fun r => ⟪axis,m r y⟫) t ∂cylinder ν := by
  rw [h.wall.rep.flux]
  apply integral_congr_ae
  filter_upwards [h.time] with y ht
  simpa using ((hasDerivAt_const t axis).inner ℝ ht).deriv.symm

omit [IsFiniteMeasure ν] in
theorem azimuth (h : EvolutionAt q m σ a B t) :
    q.az = ∫ y, ⟪cross axis (m t y),deriv (fun r => m r y) t⟫ ∂cylinder ν := by
  rw [Slice.az, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.gen, h.time] with y hr hp
  rw [hr, hp.deriv]

omit [IsFiniteMeasure ν] in
theorem topological (h : EvolutionAt q m σ a B t) :
    q.P = ∫ y, ⟪m t y, cross (deriv (fun x => m t (y.1,x)) y.2)
      (deriv (fun r => m r y) t)⟫ ∂cylinder ν := by
  rw [h.wall.rep.gyro]
  apply integral_congr_ae
  filter_upwards [h.space, h.time] with y hx hp
  rw [hx.deriv, hp.deriv]

omit [IsFiniteMeasure ν] in
theorem spatial_cost (h : EvolutionAt q m σ a B t) :
    q.Dx = ∫ y, ‖deriv (fun x => m t (y.1,x)) y.2‖^2 ∂cylinder ν := by
  rw [Slice.Dx, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.space] with y hx
  rw [hx.deriv, real_inner_self_eq_norm_sq]

omit [IsFiniteMeasure ν] in
theorem temporal_cost (h : EvolutionAt q m σ a B t) :
    q.Dt = ∫ y, ‖deriv (fun r => m r y) t‖^2 ∂cylinder ν := by
  rw [Slice.Dt, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.time] with y hp
  rw [hp.deriv, real_inner_self_eq_norm_sq]

end EvolutionAt

namespace Flow
variable {f : Flow (Slice.Space (cylinder ν))} {m n : Magnet Y} {T : ℝ}

/-- Sufficient analytic data on a finite interval. The coupled spatial
stationarity and energy differential are explicit analytic inputs. -/
structure FieldWindow (f : Flow (Slice.Space (cylinder ν))) (m n : Magnet Y)
    (T : ℝ) : Prop where
  positive : 0 < T
  section_area : f.S = ν.real Set.univ
  first : ∀ᵐ t ∂window T, EvolutionAt (f.q t) m 1 f.a f.B t
  second : ∀ᵐ t ∂window T, EvolutionAt (f.l t) n (-1) f.b f.B t
  regular₁ : Regular f.q T
  regular₂ : Regular f.l T
  translation : ∀ᵐ t ∂window T, ⟪(f.q t).g, (f.q t).x⟫ + ⟪(f.l t).g, (f.l t).x⟫ = 0
  ac : AbsolutelyContinuousOnInterval f.E 0 T
  energy : ∀ᵐ t ∂window T, HasDerivAt f.E (f.rate t) t

theorem FieldWindow.onWindow (h : f.FieldWindow m n T) : f.OnWindow T := by
  apply onWindow_of_regular h.positive h.regular₁ h.regular₂ _
    (ac_chain h.positive h.ac h.energy)
  filter_upwards [h.first, h.second, h.translation] with t hm hn ht
  exact wall_solves h.section_area hm.wall hn.wall hm.llg hn.llg ht

theorem bound_of_fields {v : ℝ} (h : ∀ T, 0 < T → f.FieldWindow m n T)
    (h₁ : Cesaro f.v₁ v) (h₂ : Cesaro f.v₂ v) : f.Bound v :=
  ⟨fun T ht => (h T ht).onWindow, h₁, h₂⟩

end Flow

end MicromagneticDynamicsLaw.Ferri
