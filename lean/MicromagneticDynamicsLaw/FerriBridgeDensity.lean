-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.FerriBridgeWeak
public import MicromagneticDynamicsLaw.NoetherDMI

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Ferri

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Bridge
open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

/-- Covariance from the weak exterior Poisson difference problem, with
the actual orthogonal projection onto the closed span of test gradients.
Continuity of translation follows from the regularity of the cylinder. -/
theorem slab_background {μ : Measure S} [SigmaFinite μ] (B : Slab μ)
    [IsFiniteMeasure B.inside] [TopologicalSpace S] [R1Space S] [BorelSpace S]
    [SecondCountableTopology S] [(cyl B.inside).InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure (cyl B.inside)] (X : TestSpace μ)
    (C : Coupled B.inside (Noether.Field μ)) (ho : Oriented C.T)
    (hD : C.D = X.exterior B) (hp : X.PoissonDifference B C.R 1) : Background C := by
  refine ⟨ho, ?_, continuous_translate⟩
  rw [hD]
  exact X.covariant_of_poisson B _ _ hp

variable [SigmaFinite ν]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def localDensity (R : Reference ν) (L : Noether.Material ν) (u : Space ν)
    (g : Gradient ν) (p : ℝ × S) :=
  L.A.A p.2 * (∑ i, ‖g i p‖^2) + L.Φ.density R u p + dmiDensity L.Di L.Db R u g p

def mixedDensity (A : Exchange ν) (g h : Gradient ν) (p : ℝ × S) :=
  A.A p.2 * (∑ i, ⟪g i p,h i p⟫)

def afDensity (C : Coupled ν K) (u w : Space ν) (p : ℝ × S) :=
  C.Jaf * (1 + ⟪C.R.wall u p, -C.R.wall w p⟫)

/-- Physical sign of the mixed gradient term on writing m₂ = −(r+w). -/
def jointDensity (C : Coupled ν K) (u w : Space ν) (g h : Gradient ν) (p : ℝ × S) :=
  localDensity C.R C.L u g p + localDensity C.R C.B w h p -
    2*mixedDensity C.A₁₂ g h p + afDensity C u w p

def spatialEnergy (C : Coupled ν K) (u w : Space ν) (g h : Gradient ν) :=
  (∫ p, jointDensity C u w g h p ∂cyl ν) + C.D.jointStray C.R C.M C.N C.μ₀ u w

theorem local_integral {R : Reference ν} (T : Tails R) (L : Noether.Material ν)
    {u : Space ν} {g : Gradient ν} (hs : OnSphere R u)
    (hg : ∀ i, Integrable (g i) (cyl ν)) {Y : Motion ν}
    (hp : PlanarProducts Y R u g) :
    Integrable (localDensity R L u g) (cyl ν) ∧
    (∫ p, localDensity R L u g p ∂cyl ν) = L.energy T u g := by
  have he : Integrable (fun p => L.A.A p.2 * (∑ i, ‖g i p‖^2)) (cyl ν) := by
    simp_rw [Finset.mul_sum, ← real_inner_self_eq_norm_sq]
    exact integrable_finsetSum _ (fun i _ => (L.A.integral_weight (g i) (g i)).1)
  have ha := L.Φ.integrable T hs
  have hd := dmiDensity_int T hs hg L.Di L.Db
  refine ⟨(he.add ha).add hd, ?_⟩
  unfold localDensity Noether.Material.energy
  rw [integral_add (he.fun_add ha) hd, integral_add he ha, ← L.A.energy_eq,
    dmiDensity_eq T hs hg hp]
  rfl

omit [SigmaFinite ν] in
theorem mixed_integral (A : Exchange ν) (g h : Gradient ν) :
    Integrable (mixedDensity A g h) (cyl ν) ∧
    (∫ p, mixedDensity A g h p ∂cyl ν) = A.mixed g h := by
  unfold mixedDensity Exchange.mixed
  simp_rw [Finset.mul_sum]
  have hi (i : Fin 3) := (A.integral_weight (g i) (h i)).1
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact ⟨integrable_finsetSum _ (fun i _ => hi i),
    Finset.sum_congr rfl fun i _ => (A.integral_weight _ _).2.symm⟩

omit [CompleteSpace K] in
theorem af_integrable (C : Coupled ν K) {u w : Space ν}
    (hu : OnSphere C.R u) (hw : OnSphere C.R w) :
    Integrable (afDensity C u w) (cyl ν) := by
  refine ((L2.integrable_inner (𝕜 := ℝ) (u-w) (u-w)).const_mul (C.Jaf/2)).congr ?_
  filter_upwards [hu,hw,Lp.coeFn_sub u w] with p hp hq he
  have e : (u-w) p = C.R.wall u p - C.R.wall w p := by
    rw [he, Pi.sub_apply]
    simp [Reference.wall]
  rw [e, real_inner_self_eq_norm_sq, norm_sub_sq_real, hp, hq, afDensity, inner_neg_right]
  ring

omit [CompleteSpace K] in
/-- Conversion from the literal energy density to the differentiable
L² formula. The directional product rule is used only for this conversion. -/
theorem spatial_eq (C : Coupled ν K) {u w : Space ν} {g h : Gradient ν}
    (hu : OnSphere C.R u) (hw : OnSphere C.R w)
    (hg : ∀ i, Integrable (g i) (cyl ν)) (hh : ∀ i, Integrable (h i) (cyl ν))
    {Y : Motion ν} (hp : PlanarProducts Y C.R u g) (hq : PlanarProducts Y C.R w h) :
    Integrable (jointDensity C u w g h) (cyl ν) ∧
      spatialEnergy C u w g h = C.energy u w g h := by
  obtain ⟨i₁,e₁⟩ := local_integral C.T C.L hu hg hp
  obtain ⟨i₂,e₂⟩ := local_integral C.T C.B hw hh hq
  obtain ⟨im,em⟩ := mixed_integral C.A₁₂ g h
  have ij := af_integrable C hu hw
  have ip := i₁.fun_add i₂
  have ic := im.const_mul (2:ℝ)
  refine ⟨(ip.sub ic).add ij, ?_⟩
  unfold spatialEnergy jointDensity Coupled.energy
  rw [integral_add (ip.sub' ic) ij, integral_sub ip ic, integral_add i₁ i₂,
    integral_const_mul, em, e₁, e₂, C.coupling_eq hu hw]
  rfl

end Bridge

end MicromagneticDynamicsLaw.Ferri
