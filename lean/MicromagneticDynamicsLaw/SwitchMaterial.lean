-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.NoetherVariation
public import MicromagneticDynamicsLaw.SwitchingExchange
public import MicromagneticDynamicsLaw.FullSpace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.SwitchMaterial

open Set
open scoped ContDiff

variable {Ω : Set Vec}
abbrev Space (Ω : Set Vec) := Switching.Field (volume.restrict Ω)
abbrev Jet (Ω : Set Vec) := Space Ω × Switching.Grad Ω
abbrev Scalar (Ω : Set Vec) := Lp ℝ 2 (volume.restrict Ω)

/-- A scalar observable of the spin and its three weak derivative columns.
It may select any component of any column. -/
abbrev Readout (Ω : Set Vec) := Jet Ω →L[ℝ] Scalar Ω

def spin (z : Vec) : Readout Ω :=
  ((innerSL ℝ z).compLpL 2 (volume.restrict Ω)).comp (ContinuousLinearMap.fst ℝ _ _)

def partialSpin (i j : Fin 3) : Readout Ω :=
  ((EuclideanSpace.proj j : Vec →L[ℝ] ℝ).compLpL 2 (volume.restrict Ω)).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem spin_ae (z : Vec) (u : Jet Ω) :
    ∀ᵐ x ∂volume.restrict Ω, spin z u x = ⟪z,u.1 x⟫ :=
  (innerSL ℝ z).coeFn_compLp u.1

theorem partialSpin_ae (i j : Fin 3) (u : Jet Ω) :
    ∀ᵐ x ∂volume.restrict Ω, partialSpin i j u x = u.2 i x j :=
  (EuclideanSpace.proj j : Vec →L[ℝ] ℝ).coeFn_compLp (u.2 i)

/-- Products such as m_z ∂ᵢmⱼ use bounded measurable material laws. -/
structure Term (Ω : Set Vec) where
  coeff : Vec → ℝ
  bound : MemLp coeff ⊤ (volume.restrict Ω)
  left : Readout Ω
  right : Readout Ω

def Term.density (D : Term Ω) (u : Jet Ω) (x : Vec) :=
  D.coeff x * D.left u x * D.right u x

theorem Term.integral (D : Term Ω) (u : Jet Ω) :
    IntegrableOn (D.density u) Ω ∧
    (∫ x in Ω, D.density u x) = ⟪Noether.weight (D.bound.toLp _) (D.left u), D.right u⟫ := by
  have he : D.density u =ᵐ[volume.restrict Ω] fun x =>
      ⟪Noether.weight (D.bound.toLp _) (D.left u) x, D.right u x⟫ := by
    filter_upwards [Noether.weight_ae (D.bound.toLp _) (D.left u),D.bound.coeFn_toLp]
      with x hx hy
    simp only [hx,hy, Real.inner_apply, smul_eq_mul, density]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr he.symm,
    (integral_congr_ae he).trans (L2.inner_def _ _).symm⟩

theorem Term.smooth (D : Term Ω) :
    ContDiff ℝ ∞ (fun u => ∫ x in Ω, D.density u x) := by
  simp_rw [fun u => (D.integral u).2]
  exact ((Noether.weight (D.bound.toLp _)).contDiff.comp D.left.contDiff).inner ℝ D.right.contDiff

def extend (Ω : Set Vec) : Space Ω →L[ℝ] FullSpace.Fields :=
  (LpToLpRestrictCLM Vec Vec ℝ volume 2 Ω).adjoint

theorem extend_ae (hΩ : MeasurableSet Ω) (u : Space Ω) :
    extend Ω u =ᵐ[volume] Ω.indicator u := by
  have hi : MemLp (Ω.indicator u) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (Lp.memLp u)
  suffices h : extend Ω u = hi.toLp _ by rw [h]; exact hi.coeFn_toLp
  apply ext_inner_right ℝ
  intro w
  rw [extend,ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def,
    ← integral_indicator hΩ]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp, (ae_restrict_iff' hΩ).mp (LpToLpRestrictCLM_coeFn ℝ Ω w)]
    with p hp hw
  rw [hp]
  by_cases h : p ∈ Ω
  · rw [indicator_of_mem h,indicator_of_mem h,hw h]
  · simp [h]

def stray (k : ℝ) (u : Jet Ω) :=
  k/2 * ‖FullSpace.gradients.starProjection (extend Ω u.1)‖ ^ 2

theorem stray_smooth (k : ℝ) : ContDiff ℝ ∞ (stray (Ω := Ω) k) := by
  have h : ContDiff ℝ ∞ (fun u : Jet Ω =>
      FullSpace.gradients.starProjection (extend Ω u.1)) :=
    FullSpace.gradients.starProjection.contDiff.comp ((extend Ω).contDiff.comp contDiff_fst)
  unfold stray
  simp_rw [← real_inner_self_eq_norm_sq]
  exact contDiff_const.mul (h.inner ℝ h)

def remainder {ι : Type*} [Fintype ι] (a : ι → Term Ω) (c k : ℝ) (u : Jet Ω) :=
  c + (∫ x in Ω, ∑ i, (a i).density u x) + stray k u

theorem remainder_smooth {ι : Type*} [Fintype ι] (a : ι → Term Ω) (c k : ℝ) :
    ContDiff ℝ ∞ (remainder a c k) := by
  have he (u : Jet Ω) : (∫ x in Ω, ∑ i, (a i).density u x) =
      ∑ i, ∫ x in Ω, (a i).density u x :=
    integral_finsetSum _ fun i _ => ((a i).integral u).1
  unfold remainder
  simp_rw [he]
  exact (contDiff_const.add (ContDiff.sum fun i _ => (a i).smooth)).add (stray_smooth k)

end MicromagneticDynamicsLaw.SwitchMaterial
