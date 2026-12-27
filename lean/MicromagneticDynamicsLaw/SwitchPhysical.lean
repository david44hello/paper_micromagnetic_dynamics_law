-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.SwitchSpin
public import MicromagneticDynamicsLaw.SwitchMaterialDMI

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.SwitchMaterial

open Set
open MicromagneticDynamicsLaw.Switching
open SwitchChain
open scoped ContDiff

variable {Ω : Set Vec} {u : Motion (volume.restrict Ω)}
    {G Q : ℝ → Grad Ω} {T α γ s : ℝ}

def other (K I B : Law Ω) (c k : ℝ) (q : Jet Ω) :=
  c + (∫ x in Ω, density K I B q x) + stray k q

def total (A K I B : Law Ω) (c k : ℝ) (q : Jet Ω) :=
  exchangeEnergy Ω A.val q + other K I B c k q

theorem total_smooth (A K I B : Law Ω) (c k : ℝ) :
    ContDiff ℝ 1 (total A K I B c k) :=
  (exchangeEnergy_C1 A.2).add ((density_smooth K I B c k).of_le (by simp))

/-- Weak natural boundary condition with a measurable exchange law. The
remaining variation differentiates the actual integrals of the other terms. -/
def Natural (u : Motion (volume.restrict Ω)) (G : ℝ → Grad Ω) (T s : ℝ)
    (A K I B : Law Ω) (c k : ℝ) :=
  ∀ᵐ t ∂window T, ∀ v H, WeakGradient v H → Tangent (u.m t) v →
    (∫ x in Ω, 2 * A.val x * (∑ i, ⟪G t i x, H i x⟫)) +
      fderiv ℝ (other K I B c k) (u.m t,G t) (v,H) = s * (-⟪u.h t,v⟫)

variable [IsFiniteMeasure (volume.restrict Ω)] (A K I B : Law Ω) (c k : ℝ)

omit [IsFiniteMeasure (volume.restrict Ω)] in
theorem robin (hn : Natural u G T s A K I B c k) :
    WeakRobin u G T s (total A K I B c k) := by
  have hx := (exchangeEnergy_C1 A.2).differentiable (by simp)
  have hy : Differentiable ℝ (other K I B c k) :=
    (density_smooth K I B c k).differentiable (by simp)
  filter_upwards [hn] with t ht
  have hd := (hx (u.m t, G t)).hasFDerivAt.add (hy (u.m t,G t)).hasFDerivAt
  refine ⟨_,hd.hasFDerivWithinAt,?_⟩
  intro v H hw hv
  change fderiv ℝ (exchangeEnergy Ω A.val) (u.m t,G t) (v,H) +
    fderiv ℝ (other K I B c k) (u.m t,G t) (v,H) = _
  rw [exchangeEnergy_fderiv A.2]
  exact ht v H hw hv

/-- The actual time and rotation identities follow from testing the same
weak derivative. Spatial derivatives of A, K, I and B are never needed. -/
theorem work (h : GraphPath u G Q T)
    (he : EnergyTrace u G T (total A K I B c k))
    (hn : Natural u G T s A K I B c k) {z : Vec} (hz : ‖z‖ = 1) :
    AbsolutelyContinuousOnInterval u.E 0 T ∧
    (∀ᵐ t ∂window T, HasDerivAt u.E (s * (-⟪u.h t, u.p t⟫)) t) ∧
    (∀ᵐ t ∂window T, HasDerivAt (fun φ => total A K I B c k (rotated hz (u.m t,G t) φ))
      (-s * ⟪u.h t, eta hz (u.m t)⟫) 0) := by
  have hr := robin A K I B c k hn
  exact ⟨h.energy_ac he (total_smooth A K I B c k).locallyLipschitz.locallyLipschitzOn,
    h.energy_deriv he hr,h.rotational hz hr⟩

/-- The physical exchange, uniaxial, chiral and stray terms with Gilbert
dynamics give the hypotheses of the switching inequalities. -/
theorem strong (h : GraphPath u G Q T)
    (he : EnergyTrace u G T (total A K I B c k))
    (hn : Natural u G T s A K I B c k)
    (hv : 0 < V (volume.restrict Ω)) (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s)
    (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂volume.restrict Ω,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x)) :
    Strong u.projected T α γ s :=
  h.strong hv ha hg hs hb hf he (total_smooth A K I B c k).locallyLipschitz.locallyLipschitzOn
    (robin A K I B c k hn)

end MicromagneticDynamicsLaw.SwitchMaterial
