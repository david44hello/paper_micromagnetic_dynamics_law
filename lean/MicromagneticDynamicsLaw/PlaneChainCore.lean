-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace

/-! # Identification of derivatives in a configuration space

Only the value projection of a configuration needs to take values in L².
The other coordinates can include weak gradients or nonlocal fields.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A C¹ functional preserves absolute continuity of a curve. Compactness is
used only for the image of the time interval, even in infinite dimension. -/
theorem ac_comp {f : E → ℝ} {u : ℝ → E} {a b : ℝ}
    (hf : ContDiff ℝ 1 f) (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t => f (u t)) a b := by
  have hc := isCompact_uIcc.image_of_continuousOn hu.continuousOn
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitz.locallyLipschitzOn
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hu

variable {F : Film} {t : ℝ} {ref : Vec}

/-- Identify a strong derivative with the derivative of actual representatives.
Subsequence extraction is applied to L² slopes, so no exceptional set has to
work simultaneously for uncountably many representatives. -/
theorem value_derivative {u : ℝ → E} {w : E} (P : E →L[ℝ] Field F.μ)
    {m : ℝ → Space → Vec} {d : Space → Vec}
    (hu : HasDerivAt u w t)
    (hr : ∀ᶠ s in 𝓝 t, ∀ᵐ p ∂F.μ, P (u s) p = m s p - ref)
    (hm : ∀ᵐ p ∂F.μ, HasDerivAt (fun s => m s p) (d p) t) :
    ∀ᵐ p ∂F.μ, P w p = d p := by
  let f := fun s => P (u s)
  have hd : HasDerivAt f (P w) t := P.hasFDerivAt.comp_hasDerivAt t hu
  obtain ⟨a,ha,he⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hasDerivAt_iff_tendsto_slope.mp hd)).exists_seq_tendsto_ae'
  have hs (n : ℕ) : ∀ᵐ p ∂F.μ, (∀ᵐ q ∂F.μ, f (a n) q = m (a n) q - ref) →
      slope f t (a n) p = slope (fun s => m s p) t (a n) := by
    by_cases h : ∀ᵐ q ∂F.μ, f (a n) q = m (a n) q - ref
    · filter_upwards [h, hr.self_of_nhds, Lp.coeFn_sub (f (a n)) (f t),
        Lp.coeFn_smul (a n - t)⁻¹ (f (a n) - f t)] with p hp ht h₁ h₂ _
      change f t p = m t p - ref at ht
      rw [slope_def_module, h₂, Pi.smul_apply, h₁, Pi.sub_apply, hp, ht,
        sub_sub_sub_cancel_right, slope_def_module]
    · exact .of_forall fun _ h' => (h h').elim
  filter_upwards [he,hm,ae_all_iff.mpr hs] with p hp hmp hs'
  apply tendsto_nhds_unique hp
  apply ((hasDerivAt_iff_tendsto_slope.mp hmp).comp ha).congr'
  filter_upwards [(ha.mono_right nhdsWithin_le_nhds).eventually hr] with n hn
  exact (hs' n hn).symm

/-- A chart for fields. A Sobolev graph can use its continuous inclusion in L²
as the value projection. Encoding is only constrained on the physical paths. -/
structure Chart (F : Film) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  encode : (Space → Vec) → E
  value : E →L[ℝ] Field F.μ

namespace Chart

variable (C : Chart F E)

def path (t : ℝ) := C.encode (fun p => F.m (t,p))

def orbit (t : ℝ) (v : Dynamics.Plane) (r : ℝ) := C.encode (shift F.m t v r)

theorem orbit_zero (t : ℝ) (v : Dynamics.Plane) : C.orbit t v 0 = C.path t := by
  apply congrArg C.encode
  funext p
  simp [shift]

/-- A time independent reference is subtracted only from values. In particular
the reference itself need not be square integrable on the infinite slab. -/
def Represents (ref : Vec) : Prop :=
  ∀ t, 0 < t → ∀ v r, ∀ᵐ p ∂F.μ, C.value (C.orbit t v r) p = shift F.m t v r p - ref

theorem Represents.path_ae {C : Chart F E} (h : C.Represents ref) (ht : 0 < t) :
    ∀ᵐ p ∂F.μ, C.value (C.path t) p = F.m (t,p) - ref := by
  simpa only [orbit_zero, shift, zero_smul, add_zero] using h t ht ex 0

theorem Represents.time {C : Chart F E} (h : C.Represents ref) (ht : 0 < t)
    {w : E} (hd : HasDerivAt C.path w t) :
    ∀ᵐ p ∂F.μ, C.value w p = D T F.m (t,p) := by
  apply value_derivative (F := F) (ref := ref) (m := fun s p => F.m (s,p)) C.value hd
  · filter_upwards [lt_mem_nhds ht] with s hs using h.path_ae hs
  · exact ae_restrict_of_forall_mem F.measurable fun _ hp => F.time_derivative ht.le hp

theorem Represents.space {C : Chart F E} (h : C.Represents ref) (ht : 0 < t)
    {v : Dynamics.Plane} {w : E} (hd : HasDerivAt (C.orbit t v) w 0) :
    ∀ᵐ p ∂F.μ, C.value w p = D (axis v) F.m (t,p) := by
  apply value_derivative (F := F) (ref := ref) (m := shift F.m t v) C.value hd
  · exact .of_forall (h t ht v)
  · exact ae_restrict_of_forall_mem F.measurable fun _ hp =>
      F.shift_derivative ht.le v (F.sub hp)

end Chart

end MicromagneticDynamicsLaw.PlaneChain
