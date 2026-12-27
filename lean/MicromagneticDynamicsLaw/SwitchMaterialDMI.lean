-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.SwitchMaterial
public import MicromagneticDynamicsLaw.DMIDensity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.SwitchMaterial

open Set
open scoped ContDiff
variable {Ω : Set Vec}

abbrev Law (Ω : Set Vec) := {b : Vec → ℝ // MemLp b ⊤ (volume.restrict Ω)}

def spinAt (i : Fin 3) : Readout Ω := spin (FullSpace.e i)

theorem spinAt_ae (u : Jet Ω) (i : Fin 3) :
    ∀ᵐ x ∂volume.restrict Ω, spinAt i u x = u.1 x i := by
  filter_upwards [spin_ae (FullSpace.e i) u] with x hx
  simpa [spinAt,FullSpace.e,EuclideanSpace.inner_single_left] using hx

def term (b : Law Ω) (i j k : Fin 3) : Term Ω :=
  ⟨b.1,b.2,spinAt i,partialSpin j k⟩

/-- A uniaxial potential up to its additive constant, and the two DMI
densities. The signs belong to the coefficient for each product. -/
def localTerms (A I B : Law Ω) : Fin 11 → Term Ω :=
  ![⟨A.1,A.2,spinAt 2,spinAt 2⟩,
    term I 2 0 0, term I 2 1 1,
    term ⟨-I.1,I.2.neg⟩ 0 0 2,term ⟨-I.1,I.2.neg⟩ 1 1 2,
    term B 0 1 2,term ⟨-B.1,B.2.neg⟩ 0 2 1,
    term B 1 2 0,term ⟨-B.1,B.2.neg⟩ 1 0 2,
    term B 2 0 1,term ⟨-B.1,B.2.neg⟩ 2 1 0]

def density (A I B : Law Ω) (u : Jet Ω) (x : Vec) :=
  A.val x * (u.1 x 2)^2 +
    I.val x * DMI.inter (u.1 x) (fun i => u.2 i x) +
    B.val x * DMI.bulk (u.1 x) (fun i => u.2 i x)

theorem density_eq (A I B : Law Ω) (u : Jet Ω) :
    density A I B u =ᵐ[volume.restrict Ω]
      fun x => ∑ i, (localTerms A I B i).density u x := by
  filter_upwards [ae_all_iff.mpr (spinAt_ae u),
    ae_all_iff.mpr fun i => ae_all_iff.mpr (fun j => partialSpin_ae i j u)]
      with x hm hg
  simp [density, DMI.inter,DMI.bulk,Fin.sum_univ_succ,localTerms,
    term,Term.density,hm,hg]
  ring

theorem density_integrable (A I B : Law Ω) (u : Jet Ω) :
    IntegrableOn (density A I B u) Ω := by
  apply Integrable.congr _ (density_eq A I B u).symm
  exact integrable_finsetSum _ fun i _ => ((localTerms A I B i).integral u).1

/-- Smoothness on the spin and weak-gradient graph uses no spatial
derivative of a material coefficient. Stray energy uses the full space. -/
theorem density_smooth (A I B : Law Ω) (c k : ℝ) :
    ContDiff ℝ ∞ (fun u : Jet Ω => c + (∫ x in Ω, density A I B u x) + stray k u) := by
  have he (u : Jet Ω) : c + (∫ x in Ω, density A I B u x) + stray k u =
      remainder (localTerms A I B) c k u := by
    rw [integral_congr_ae (density_eq A I B u)]
    rfl
  simp_rw [he]
  exact remainder_smooth _ c k

end MicromagneticDynamicsLaw.SwitchMaterial
