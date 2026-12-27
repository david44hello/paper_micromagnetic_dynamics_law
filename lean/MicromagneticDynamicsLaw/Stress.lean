-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressPhysical
public import MicromagneticDynamicsLaw.StressVariation
public import MicromagneticDynamicsLaw.StressReference
public import MicromagneticDynamicsLaw.StressExample
public import MicromagneticDynamicsLaw.DynamicsBridge

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

open Skyrmion

/-! # Theorem 1.3(c) on the infinite slab

Planar translation tests from compact tangent variations and first-order
spatial decay. The time chain rule is a separate input to the window results.

* `translation` uses an integrable local stress and a differentiable L² interaction.
* `Physical.smooth_translation` uses the natural weak identity on smooth tests.
* `Physical.slab_force` takes the same data in the form of derivatives of the
  actual energy on compact tangent increments, with the normal slab reference.
* `Example.nontrivial` gives a localized stationary texture on the infinite slab.

The spin jets are ordered by value, z, x, y. The vector components always have
Cartesian order x, y, z. The sign of a shift is positive as in `Bridge.shift`.
-/

variable {F : Film} {L : Flow F} {e : Density} {Q : Interaction F} {ref c B : Vec}
    {pin : Field F.μ} {t : ℝ}

/-- For every bounded quadratic interaction only invariance of the quadratic
form is required. Self-adjointness of the chosen representation is unnecessary. -/
theorem quadratic_translation (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t)) (A : Field F.μ →L[ℝ] Field F.μ)
    (ha : (Interaction.quadratic (F := F) A).Invariant hS)
    (hn : Natural F e (profile F t)
      (remainder L (Interaction.quadratic A) ref c B pin t)) :
    L.Translation (energy F e (Interaction.quadratic A) ref c) B pin t :=
  translation hS ht hd he ha (Interaction.quadratic_regular _ _) hn

/-- Both spatial tests at one positive time, with arbitrary pinning,
nonadiabaticity, localized torque and instantaneous uniform applied field. -/
theorem spatial (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t)) (hQ : Q.Invariant hS)
    (hr : Q.Regular (excess F ref (profile F t)))
    (hn : Natural F e (profile F t) (remainder L Q ref c B pin t)) :
    ⟪L.gradient t - pin,F.x t⟫ = 0 ∧ ⟪L.gradient t - pin,F.y t⟫ = 0 :=
  L.spatial ht (translation hS ht hd he hQ hr hn) (hd.atTime B)

/-- The first balance of Theorem 1.3(c) for the full Gilbert equation. -/
theorem balance (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t)) (hQ : Q.Invariant hS)
    (hr : Q.Regular (excess F ref (profile F t)))
    (hn : Natural F e (profile F t) (remainder L Q ref c B pin t)) :
    L.s • (F.gram t).P + (L.s * gyro F.Q F.h) • eps L.u +
      (L.α * L.s) • (F.gram t).C =
      (L.β * L.s) • (F.frame t).D.act L.u + L.sotForce t - Flow.pinForce F t pin :=
  (L.balance ⟨ht,_,_,_,translation hS ht hd he hQ hr hn,hd.atTime B⟩).1

/-- Supply the translation component of the unpinned dynamics from compact
tests. Only the time chain rule and regularity remain as pathwise energy inputs. -/
theorem unpinned (hS : F.S = slab F.h) (hs : 0 < L.s) (hβ : L.β = 0) (hl : L.d = 0)
    (hd : Localization F B ref)
    (he : ∀ t, 0 < t → LocalData F e (profile F t)) (hQ : Q.Invariant hS)
    (hr : ∀ t, 0 < t → Q.Regular (excess F ref (profile F t)))
    (hn : ∀ t, 0 < t → Natural F e (profile F t) (remainder L Q ref c B 0 t))
    (hac : (ContinuousAt (Flow.internal F (energy F e Q ref c)) 0 ∧
      ∀ t, 0 < t → DifferentiableAt ℝ (Flow.internal F (energy F e Q ref c)) t) ∨
      (∀ r, 0 < r → AbsolutelyContinuousOnInterval (Flow.internal F (energy F e Q ref c)) 0 r))
    (hp : ∀ᵐ t, 0 < t → Integrable (F.work B T t) F.μ →
      HasDerivAt (Flow.internal F (energy F e Q ref c))
        (∫ p, ⟪L.internalGradient B 0 t p,deriv (fun r => F.m (r,p)) t⟫ ∂F.μ) t) :
    Unpinned L (energy F e Q ref c) B ref := by
  refine ⟨hs,hβ,hl,hd,?_,hac,hp⟩
  intro t ht
  have dec : Decay F t ref := ⟨hd.excess hS t ht.le,hd.x hS t ht.le,hd.y hS t ht.le⟩
  exact translation hS ht dec (he t ht) hQ (hr t ht) (hn t ht)

namespace Physical

variable {A K Di Db : ℝ → ℝ} {k : ℝ}

/-- Exchange, easy-axis anisotropy, both DMI terms and the exterior
magnetostatic energy. The weak identity tests only C¹ tangent fields of
compact planar support. All integrability of the stress is deduced. -/
theorem translation (hS : F.S = slab F.h) (ht : 0 < t) (hd : SpatialDecay F t ref)
    (ha : ContinuousOn A (layer F.h)) (hk : ContinuousOn K (layer F.h))
    (hi : ContinuousOn Di (layer F.h)) (hb : ContinuousOn Db (layer F.h))
    (hw : Weak L t (localEnergy A K Di Db ref) (Demag.interaction F k) ref c B pin) :
    L.Translation (energy F (localEnergy A K Di Db ref) (Demag.interaction F k) ref c) B pin t :=
  hw.translation hS ht (local_material ha hk hi hb ref) hd (Demag.invariant hS k) (Demag.regular k _)

open scoped ContDiff in
/-- A smooth solution needs only the weak variational identity on smooth tests.
The conclusion includes the derivative along the actual shift in each direction. -/
theorem smooth_translation (hS : F.S = slab F.h) (ht : 0 < t) (hd : SpatialDecay F t ref)
    (hf : ∀ p ∈ F.S, ContDiffAt ℝ ∞ F.m (t,p))
    (ha : ContinuousOn A (layer F.h)) (hk : ContinuousOn K (layer F.h))
    (hi : ContinuousOn Di (layer F.h)) (hb : ContinuousOn Db (layer F.h))
    (hw : SmoothWeak L t (localEnergy A K Di Db ref) (Demag.interaction F k) ref c B pin) :
    L.Translation (energy F (localEnergy A K Di Db ref) (Demag.interaction F k) ref c) B pin t :=
  hw.translation hS ht (local_material ha hk hi hb ref) hd
    (fun p hp => (hf p hp).comp p (f := fun p => (t,p)) (by fun_prop))
    (Demag.invariant hS k) (Demag.regular k _)

/-- The instantaneous STT and SOT force law for these physical energies. -/
theorem balance (hS : F.S = slab F.h) (ht : 0 < t) (hd : SpatialDecay F t ref)
    (ha : ContinuousOn A (layer F.h)) (hk : ContinuousOn K (layer F.h))
    (hi : ContinuousOn Di (layer F.h)) (hb : ContinuousOn Db (layer F.h))
    (hw : Weak L t (localEnergy A K Di Db ref) (Demag.interaction F k) ref c B pin) :
    L.s • (F.gram t).P + (L.s * gyro F.Q F.h) • eps L.u +
      (L.α * L.s) • (F.gram t).C =
      (L.β * L.s) • (F.frame t).D.act L.u + L.sotForce t - Flow.pinForce F t pin :=
  (L.balance ⟨ht,_,_,_,translation hS ht hd ha hk hi hb hw,hd.toDecay.atTime B⟩).1

open scoped ContDiff in
/-- Full translation test and planar force balance with the normal reference
source. The internal field is specified only through compact tangent derivatives
of the energy extension. The underlying reference satisfies `Demag.poisson`. -/
theorem slab_force (hS : F.S = slab F.h) (ht : 0 < t) (hd : SpatialDecay F t ref)
    (hf : ∀ p ∈ F.S, ContDiffAt ℝ ∞ F.m (t,p))
    (ha : ContinuousOn A (layer F.h)) (hk : ContinuousOn K (layer F.h))
    (hi : ContinuousOn Di (layer F.h)) (hb : ContinuousOn Db (layer F.h))
    (hw : ∀ η, Admissible F.S (profile F t) η → (∀ p ∈ F.S, ContDiffAt ℝ ∞ η p) →
      HasDerivAt (fun r : ℝ => energy F (localEnergy A K Di Db ref) (Demag.interaction F k)
        ref (k • Demag.background ref) (profile F t + r • η))
        (∫ p, ⟪L.internalGradient B pin t p,η p⟫ ∂F.μ) 0) :
    L.Translation (energy F (localEnergy A K Di Db ref) (Demag.interaction F k)
      ref (k • Demag.background ref)) B pin t ∧
    L.s • (F.gram t).P + (L.s * gyro F.Q F.h) • eps L.u +
      (L.α * L.s) • (F.gram t).C =
      (L.β * L.s) • (F.frame t).D.act L.u + L.sotForce t - Flow.pinForce F t pin := by
  have tr := translation_of_compact_derivatives hS ht hd (local_material ha hk hi hb ref)
    (fun p hp => (hf p hp).comp p (f := fun p => (t,p)) (by fun_prop))
    (Demag.invariant hS k) (Demag.regular k _) hw
  exact ⟨tr,(L.balance ⟨ht,_,_,_,tr,hd.toDecay.atTime B⟩).1⟩

end Physical

end MicromagneticDynamicsLaw.Stress
