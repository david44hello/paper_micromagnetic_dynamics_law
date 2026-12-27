-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriFields

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/- A single-cell Hilbert space example. The tangent data satisfy both LLG
equations at unequal damping and angular-momentum compensation. This tests
the slice and averaging results without asserting a continuum solution. -/
namespace Example

def a : Material := ⟨4,4,1, by norm_num, by norm_num, by norm_num⟩
def b : Material := ⟨1,1,2, by norm_num, by norm_num, by norm_num⟩
def e : V := WithLp.toLp 2 ![(1 : ℝ),0,0]
def r : V := WithLp.toLp 2 ![(0 : ℝ),1,0]
def q : Slice V := ⟨-axis, axis, r, -r, axis, r, r + (3:ℝ) • axis⟩
def l : Slice V := ⟨axis, -axis, r, -r, axis, -r, r + (3:ℝ) • axis⟩
def f : Flow V := ⟨a,b,1/2,by norm_num,1,fun _ => q,fun _ => l,fun _ => 0⟩

theorem realized : q.Realizes e ∧ l.Realizes (-e) := by
  constructor <;> constructor <;>
    first
    | solve | norm_num [q, l, e, r, axis, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    | ext i; fin_cases i <;> norm_num [q, l, e, r, axis, tangent, cross, cross_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

theorem solves (t : ℝ) : f.Solves t := by
  refine ⟨realized.1.geometry, realized.2.geometry, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Slice.LLG
    ext i
    fin_cases i <;> norm_num [f, a, Material.s, q, r, axis]
  · unfold Slice.LLG
    ext i
    fin_cases i <;> norm_num [f, b, Material.s, l, r, axis]
  all_goals norm_num [f, q, l, r, axis, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

theorem rate : f.rate = fun _ => 0 := by
  funext t
  norm_num [Flow.rate, f, q, l, r, axis, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

theorem constant_cesaro (k : ℝ) : Cesaro (fun _ => k) k :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ ht => (avg_const ht k).symm)

theorem bound : f.Bound 1 := by
  constructor
  · intro T hT
    refine ⟨hT, Eventually.of_forall solves, integrable_const (f.x 0), integrable_const (f.y 0),
      integrable_const (f.p₁ 0), integrable_const (f.p₂ 0), integrable_const (f.v₁ 0),
      integrable_const (f.v₂ 0), integrable_const (f.rate 0), integrable_const (f.τ 0), ?_⟩
    rw [rate, integral_zero]
    norm_num [f]
  · have he : f.v₁ = fun _ => 1 := by
      funext t
      norm_num [Flow.v₁, Slice.flux, f, q, axis, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    rw [he]
    exact constant_cesaro _
  · have he : f.v₂ = fun _ => 1 := by
      funext t
      norm_num [Flow.v₂, Slice.flux, f, l, axis, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    rw [he]
    exact constant_cesaro _

theorem sharp : f.F = 3 ∧ f.a.s = f.b.s ∧ f.a.α ≠ f.b.α ∧
    ∀ T, 0 < T → floorValue f.F (avg T f.D) (avg T f.I) (avg T f.P) = f.corrected T := by
  refine ⟨by norm_num [Flow.F, f, a, b], by norm_num [Material.s, f, a, b],
    by norm_num [f, a, b], ?_⟩
  intro T hT
  unfold Flow.D Flow.I Flow.P Flow.corrected Flow.veff Flow.x Flow.y Flow.p₁ Flow.p₂
    Flow.v₁ Flow.v₂ Flow.F
  unfold f
  simp only [avg_const hT]
  norm_num [floorValue, Dα, Dinv, Pnet, Material.s, Material.w, Material.u, a, b,
    Slice.Dx, Slice.P, Slice.flux, q, l, axis, r, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, EuclideanSpace.norm_eq, Fin.sum_univ_succ]

end Example

end MicromagneticDynamicsLaw.Ferri
