-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MicromagneticDynamicsLaw.SwitchChain
public import MicromagneticDynamicsLaw.Vectors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.SwitchChain

open Set
open MicromagneticDynamicsLaw.Switching
open scoped ContDiff

variable {Ω : Set Vec} [IsFiniteMeasure (volume.restrict Ω)]
  {z : Vec} (hz : ‖z‖ = 1)

abbrev SpinSpace (Ω : Set Vec) := Switching.Field (volume.restrict Ω)

theorem weak_generator {m : SpinSpace Ω} {G : Switching.Grad Ω} (h : WeakGradient m G) :
    WeakGradient (eta hz m) (fun i => eta hz (G i)) := by
  intro i ψ hd hc hs
  let U := (MicromagneticDynamicsLaw.J z).toContinuousLinearMap
  let d (x : Vec) := fderiv ℝ ψ x (EuclideanSpace.single i 1)
  have hl : Continuous d := (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport d := hc.fderiv_apply (𝕜 := ℝ) _
  have hi : IntegrableOn (fun x => ψ x • G i x) Ω :=
    ((Lp.memLp _).integrable (by norm_num)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hd.continuous hc
  have hi' : IntegrableOn (fun x => d x • m x) Ω :=
    ((Lp.memLp _).integrable (by norm_num)).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hl hsupp
  have e1 : (fun x => ψ x • eta hz (G i) x) =ᵐ[volume.restrict Ω]
      fun x => U (ψ x • G i x) := by
    filter_upwards [eta_ae hz (G i)] with x hx
    rw [map_smul,hx]
    rfl
  have e2 : (fun x => d x • eta hz m x) =ᵐ[volume.restrict Ω]
      fun x => U (d x • m x) := by
    filter_upwards [eta_ae hz m] with x hx
    rw [map_smul,hx]
    rfl
  change (∫ x in Ω, ψ x • eta hz (G i) x) = -(∫ x in Ω, d x • eta hz m x)
  rw [integral_congr_ae e1,integral_congr_ae e2,U.integral_comp_comm hi,
      U.integral_comp_comm hi',h i ψ hd hc hs,map_neg]

def rotated (q : GraphSpace Ω) (φ : ℝ) : GraphSpace Ω :=
  (rotate hz q.1 φ, fun i => rotate hz (q.2 i) φ)

lemma rotated_weak {q : GraphSpace Ω} (h : q ∈ graph Ω) (φ : ℝ) :
    rotated hz q φ ∈ graph Ω :=
  WeakGradient.transform h (spinRotation hz φ) (rotate_ae hz q.1 φ)
    (fun i => rotate_ae hz (q.2 i) φ)

lemma rotated_deriv (q : GraphSpace Ω) :
    HasDerivAt (rotated hz q) (eta hz q.1, fun i => eta hz (q.2 i)) 0 :=
  (rotate_deriv hz q.1).prodMk (hasDerivAt_pi.mpr fun i => rotate_deriv hz (q.2 i))

variable {u : Motion (volume.restrict Ω)} {T s α γ : ℝ}
    {G Q : ℝ → Switching.Grad Ω} {F : GraphSpace Ω → ℝ}

/-- The same weak first variation determines the derivative of the
actual spin-rotation orbit in the weak gradient graph. -/
theorem GraphPath.rotational (h : GraphPath u G Q T) (hr : WeakRobin u G T s F) :
    ∀ᵐ t ∂window T, HasDerivAt (fun φ => F (rotated hz (u.m t,G t) φ))
      (-s * ⟪u.h t, eta hz (u.m t)⟫) 0 := by
  filter_upwards [hr,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hm
  obtain ⟨D,hd,hpair⟩ := ht
  have hg := h.spatial t (Ioc_subset_Icc_self hm)
  have hz0 : rotated hz (u.m t,G t) 0 = (u.m t,G t) := by
    ext <;> simp [rotated,rotate]
  have he := hpair _ _ (weak_generator hz hg) (eta_tangent hz _)
  rw [mul_neg, ← neg_mul] at he
  rw [← he]
  have hd' : HasFDerivWithinAt F D (graph Ω) (rotated hz (u.m t,G t) 0) := hz0.symm ▸ hd
  exact hd'.comp_hasDerivAt 0 (rotated_deriv hz _) (.of_forall (rotated_weak hz hg))

/-- Vanishing internal torque from invariance on the unit sphere and
the weak natural boundary condition, without a separate rotation pairing. -/
theorem GraphPath.symmetric (h : GraphPath u G Q T) (hs : 0 < s)
    (hr : WeakRobin u G T s F)
    (hi : ∀ q ∈ graph Ω, UnitField q.1 → ∀ φ, F (rotated hz q φ) = F q) :
    u.projected.Symmetric hz T := by
  filter_upwards [h.rotational hz hr, ae_restrict_mem (μ := volume) measurableSet_Ioc]
    with t hd ht
  have hm := h.sphere.unit t (Ioc_subset_Icc_self ht)
  have he : (fun φ => F (rotated hz (u.m t,G t) φ)) = fun _ => F (u.m t,G t) :=
    funext (hi _ (h.spatial t (Ioc_subset_Icc_self ht)) hm)
  rw [he] at hd
  change ⟪u.projected.h t,eta hz (u.m t)⟫ = 0
  rw [projected_eq hm,project_inner hm _ (eta_tangent hz _)]
  exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const _ _))).resolve_left (neg_ne_zero.mpr hs.ne')

/-- Vector and axial switching from one weak first variation on all tangent
tests, the weak gradient graph path, spin invariance and the endpoint sign. -/
theorem GraphPath.both_bounds (h : GraphPath u G Q T) (hv : 0 < V (volume.restrict Ω))
    (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (hb : MemLp u.B 2 (window T))
    (hf : ∀ᵐ t ∂window T, ∀ᵐ x ∂volume.restrict Ω,
      u.p t x = -cross (u.m t x) (u.h t x + γ • u.B t x) +
        α • cross (u.m t x) (u.p t x))
    (he : EnergyTrace u G T F) (hl : LocallyLipschitzOn (graph Ω) F)
    (hr : WeakRobin u G T s F)
    (hi : ∀ q ∈ graph Ω, UnitField q.1 → ∀ φ, F (rotated hz q φ) = F q)
    (hend : u.E 0 ≤ u.E T) :
    Real.sqrt (1 + α^2) / γ * u.delta z T ≤ u.rms T * T ∧
    ∀ A, u.Axial z A T →
      ((1 + α ^ 2) / (α * γ)) ^ 2 * (u.delta z T ^ 2 / T) ≤ weighted u z A T ∧
      weighted u z A T ≤ pulse A T ∧
      (1 + α ^ 2) / (α * γ) * u.delta z T ≤ axialRms A T * T ∧
      (0 < u.delta z T → (1 + α ^ 2) / (α * γ) * u.delta z T < axialRms A T * T) := by
  have sol := h.strong hv ha hg hs hb hf he hl hr
  have sym := h.symmetric hz hs hr hi
  exact ⟨vector_switching (u := u.projected) sol hz sym hend,
    fun _ hA => axial_switching (u := u.projected) sol hz sym hend hA⟩

end MicromagneticDynamicsLaw.SwitchChain
