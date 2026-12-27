-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.ConfocalInterior

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes

open FullSpace Set
open scoped ContDiff
variable (A : Axes) (C : Cut) {s : ℝ}

/-- The demagnetizing field, including its exterior part, is minus the
gradient projection of the zero-extended magnetization. Values are prescribed
as an L² class for every square-integrable source. -/
def MaxwellField (Ms : ℝ) (Hd : (Vec → Vec) → Vec → Vec) : Prop :=
  ∀ (m : Vec → Vec) (hm : MemLp (A.Ω.indicator m) 2),
    Hd m =ᵐ[volume] fun x => -(Ms • gradients.starProjection (hm.toLp _) x)

theorem projected_uniform (Ms : ℝ) (m : Vec) :
    ∃ H : Vec → Vec,
      (∀ hm : MemLp (A.Ω.indicator (fun _ => m)) 2,
        H =ᵐ[volume] fun x => -(Ms • gradients.starProjection (hm.toLp _) x)) ∧
      (∀ x ∈ A.Ω, H x = internal A.N Ms m) := by
  classical
  let P := gradients.starProjection (A.source m)
  refine ⟨A.Ω.piecewise (fun _ => internal A.N Ms m) (fun x => -(Ms • P x)),?_,?_⟩
  · intro hm
    have he : hm.toLp _ = A.source m := by
      apply Lp.ext
      exact hm.coeFn_toLp.trans
        (show ⇑(A.source m) =ᵐ[volume] A.Ω.indicator (fun _ => m) from indicatorConstLp_coeFn).symm
    rw [he]
    filter_upwards [(ae_restrict_iff' A.Ω_meas).mp (A.uniform m)] with x hx
    by_cases h : x ∈ A.Ω
    · rw [piecewise_eq_of_mem _ _ _ h,hx h]
      rfl
    · rw [piecewise_eq_of_notMem _ _ _ h]
  · intro x hx
    rw [piecewise_eq_of_mem _ _ _ hx]

/-- Choose a representative with the pointwise values inside the magnet
for uniform spins. This does not prescribe a diagonal field on other data. -/
theorem exists_field (Ms : ℝ) :
    ∃ Hd, A.MaxwellField Ms Hd ∧ UniformDemagLaw A.Ω A.N Ms Hd := by
  classical
  have he (m : Vec → Vec) : ∃ H : Vec → Vec,
      (∀ hm : MemLp (A.Ω.indicator m) 2,
        H =ᵐ[volume] fun x => -(Ms • gradients.starProjection (hm.toLp _) x)) ∧
      (∀ v : Vec, m = (fun _ => v) → ∀ x ∈ A.Ω, H x = internal A.N Ms v) := by
    by_cases h : ∃ v : Vec, m = (fun _ => v)
    · obtain ⟨v,rfl⟩ := h
      obtain ⟨H,hH,ht⟩ := A.projected_uniform Ms v
      refine ⟨H,hH,fun u he => ?_⟩
      rwa [← show v = u from congrFun he 0]
    · by_cases hm : MemLp (A.Ω.indicator m) 2
      · exact ⟨fun x => -(Ms • gradients.starProjection (hm.toLp _) x),
          fun _ => .rfl,fun v hv => (h ⟨v,hv⟩).elim⟩
      · exact ⟨0,fun hf => (hm hf).elim,fun v hv => (h ⟨v,hv⟩).elim⟩
  choose H hH ht using he
  exact ⟨H,hH,fun m _ => ht _ m rfl⟩

/-- The triaxial switching counterexample with the full Maxwell projection. -/
theorem reversal {μ₀ Ms α γe : ℝ} (hab : A.b < A.a)
    (hμ : 0 < μ₀) (hM : 0 < Ms) (hα : 0 < α) (hγ : 0 < γe) :
    ∃ Hd, A.MaxwellField Ms Hd ∧
      ∀ᶠ T in 𝓝[>] (0 : ℝ), Reversal A.N A.Ω μ₀ Ms α γe T Hd := by
  obtain ⟨Hd,hp,h⟩ := A.exists_field Ms
  exact ⟨Hd,hp,ellipsoid_counterexample A.ha A.hb A.hc hab hμ hM hα hγ h⟩

def sample : Axes := ⟨2,1,3,by norm_num,by norm_num,by norm_num⟩

theorem physical_sample :
    ∃ Hd, sample.MaxwellField 1 Hd ∧
      Reversal (factors 2 1 3) (body 2 1 3) 1 1 (1/5) 1 1 Hd := by
  obtain ⟨Hd,hp,h⟩ := sample.exists_field 1
  exact ⟨Hd,hp,sample_reversal h⟩

end MicromagneticDynamicsLaw.Ellipsoid.Confocal.Axes
