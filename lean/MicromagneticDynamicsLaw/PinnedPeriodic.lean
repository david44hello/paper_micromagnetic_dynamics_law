-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.PinnedIntegrability
public import MicromagneticDynamicsLaw.PinnedTails
public import MicromagneticDynamicsLaw.TestFamily
public import MicromagneticDynamicsLaw.Fourier

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Pinned

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace


/-! Theorem 1.1(a) on the physical periodic film. We use the existing
Poisson reference model and full exterior gradient projection. Interior
tests define distributional derivatives and the weak natural boundary
condition. The pinning chain rule is a hypothesis of v1. -/

open Noether.Cylinder
namespace Periodic

variable {L h : ℝ} [Fact (0 < L)]

abbrev Wall (L h : ℝ) [Fact (0 < L)] := Motion (sectionMeasure L h)
abbrev Variation (L h : ℝ) [Fact (0 < L)] := ℝ → Space (sectionMeasure L h)

/-- Physical data with the coefficient identity s γ₀ = μ₀ Mₛ. -/
structure Slab (L h : ℝ) [Fact (0 < L)] where
  thickness : 0 < h
  ref : Fourier.Periodic.Model L h
  A : Noether.Exchange (sectionMeasure L h)
  Φ : Noether.Anisotropy (AddCircle L × ℝ)
  Di : ℝ
  Db : ℝ
  μ₀ : ℝ
  drive : Drive (sectionMeasure L h)
  scale : drive.s * drive.γ = μ₀ * ref.M
  spin : 0 < drive.s
  damping : 0 < drive.α

namespace Slab
variable (B : Slab L h)

def film := Noether.Cylinder.film L h B.ref.P B.ref.X B.A B.Φ B.Di B.Db B.ref.M B.μ₀

theorem area_eq (hh : 0 < h) : Pinned.area (sectionMeasure L h) = L * h := by
  rw [Pinned.area, Measure.real, Noether.Cylinder.area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Fact.out : 0 < L).le, ENNReal.toReal_ofReal hh.le]

theorem load : B.drive.load = 2 * (L * h) * B.μ₀ * B.ref.M * B.drive.H := by
  unfold Drive.load
  rw [B.scale, show (sectionMeasure L h).real univ = L * h from area_eq B.thickness]
  ring

theorem background : Background B.film := by
  have ha : 0 < Pinned.area (sectionMeasure L h) := by
    rw [area_eq B.thickness]
    exact mul_pos Fact.out B.thickness
  exact ⟨ha, Ferri.Bridge.oriented_profile B.ref.P,
    B.ref.X.covariant_of_poisson _ _ _ B.ref.poisson, shift_continuous L h⟩

def magnetization (m : Wall L h) (t : ℝ) := B.film.R.wall (m.u t)

/-- The original density integral including the two unreduced DMI
terms, plus the excess field energy. -/
def literal (m : Wall L h) (t : ℝ) := B.film.internal (m.u t) (m.g t)

end Slab

/-- All hypotheses are on the trajectory and equation. The pin field
takes values in spatial L². The applied field is the constant H_z and
H_eff is only used in the pointwise equation and variation. -/
structure Strong (B : Slab L h) (m : Wall L h) (pin : Variation L h)
    (U : ℝ → ℝ) (T : ℝ) : Prop where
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
  pinning : ∀ᵐ t ∂times T, HasDerivAt U
    (∫ y, ⟪pin t y, m.p t y⟫ ∂Noether.cyl (sectionMeasure L h)) t
  llg : ∀ᵐ t ∂times T, ∃ (g H_eff : ℝ × AddCircle L × ℝ → Vec),
    Noether.TestFamily.Robin B.film (m.u t) (m.g t) g ∧
    ∀ᵐ y ∂Noether.cyl (sectionMeasure L h),
      (B.μ₀ * B.ref.M) • tangent (B.magnetization m t y) (H_eff y) =
        -g y - pin t y + (B.μ₀ * B.ref.M * B.drive.H) •
          tangent (B.magnetization m t y) Ferri.axis ∧
      Gilbert (B.magnetization m t y) (m.p t y) (B.drive.u • m.g t 0 y)
        (H_eff y) B.drive.pol B.drive.α B.drive.β B.drive.γ (B.drive.d y)

namespace Strong

variable {B : Slab L h} {m : Wall L h} {pin : Variation L h} {U : ℝ → ℝ} {T : ℝ}
  (hs : Strong B m pin U T)
include hs

theorem graph :
    Ferri.Bridge.Graph (Noether.TestFamily.interior L h) B.film.R m T := by
  refine ⟨hs.ac,hs.velocity,hs.sphere,?_,hs.tail.all hs.positive hs.ac.value,
    fun t ht i => (hs.grad_tail i).all hs.positive (hs.ac.gradient i) t ht,?_,hs.temporal⟩
  · exact hs.spatial.mono fun _ ht => (Noether.TestFamily.interior_weak _ _).mpr ht
  · filter_upwards [hs.longitudinal] with t ht
    obtain ⟨k,hk⟩ := ht
    exact ⟨k,(Noether.TestFamily.interior_h1 _ _).mpr hk⟩

theorem solution :
    Solution B.film (Noether.TestFamily.interior L h) B.drive m pin U T := by
  refine ⟨hs.positive,hs.ac,hs.velocity,?_⟩
  filter_upwards [hs.graph.layer B.film.T hs.positive, hs.pinning, hs.llg] with t ht hp he
  obtain ⟨k,hk⟩ := ht.time
  obtain ⟨g,H_eff,hr,he⟩ := he
  have htime := Ferri.Bridge.time_H1 (Noether.TestFamily.interior L h) hk ht.weak
  refine ⟨ht.sphere.self_of_nhds,ht.int,ht.weak.self_of_nhds,ht.space,⟨k,hk,htime⟩,
    ?_,⟨g,H_eff,(Noether.TestFamily.robin_iff _ _ _ _).mpr hr,?_,?_⟩⟩
  · rwa [L2.inner_def]
  · rw [B.scale]
    exact he.mono fun _ hy => hy.1
  · exact he.mono fun _ hy => hy.2

theorem literal_eq {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (B.film.density (m.u t) (m.g t)) (Noether.cyl (sectionMeasure L h)) ∧
    B.literal m t = internalEnergy B.film m t := by
  have hj := hs.graph
  have hw := Ferri.Bridge.weak_all hs.positive hj.ac hj.weak t ht
  have hu := hj.sphere_everywhere B.film.T hs.positive t ht
  have hg := hj.grad_int t ht
  exact ⟨B.film.density_int hu hg,
    B.film.internal_eq hu hg (planar_products B.ref.P (Noether.TestFamily.interior L h)
      (Noether.TestFamily.periodic L h) (hj.tail t ht) hu hg hw)⟩

theorem literal_ac : AbsolutelyContinuousOnInterval (B.literal m) 0 T := by
  apply hs.solution.ac_internal.congr
  rw [uIcc_of_le hs.positive.le]
  exact fun _ ht => (hs.literal_eq ht).2.symm

theorem instantaneous :
    ∀ᵐ t ∂times T, HasDerivAt (position m) (speed m t) t ∧
      B.drive.s * phase B.film.R m t + B.drive.α * B.drive.s * correlation m t =
        netForce B.drive B.film.R m pin t ∧
      HasDerivAt (fun r => B.literal m r + U r) (powerRate B.drive B.film.R m t) t := by
  have hi : ∀ᵐ t ∂times T, t ∈ Ioo 0 T := by
    rw [times, Ferri.window, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hs.solution.instantaneous B.background,hi] with t ht hti
  refine ⟨ht.velocity,ht.force,ht.power.congr_of_eventuallyEq ?_⟩
  filter_upwards [Icc_mem_nhds hti.1 hti.2] with r hr
  exact congrArg (fun x => x + U r) (hs.literal_eq hr).2

end Strong
end Periodic

end MicromagneticDynamicsLaw.Pinned
