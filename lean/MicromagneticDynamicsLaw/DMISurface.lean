-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIDensity

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Set

section Surface

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
  {μ : Measure X} {σ : Measure B} {m : X → Vec} {g : X → Grad}

/-- Sufficient physical hypotheses for all product integrals, including
the terms involving the axial component on an unbounded domain. -/
theorem products_of_unit (hm : AEStronglyMeasurable m μ) (hu : ∀ᵐ p ∂μ, ‖m p‖ = 1)
    (hg : ∀ i, Integrable (fun p => g p i) μ) : Products μ m g := by
  intro i j k
  have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp (hg i)
  apply hk.bdd_mul (c := 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hm)
  filter_upwards [hu] with p h
  exact (PiLp.norm_apply_le (m p) j).trans_eq h

theorem Products.integrable (h : Products μ m g) (Di Db t : ℝ) :
    Integrable (fun p => rotated Di Db t (m p) (g p)) μ := by
  have hm : Integrable (fun p => divM (m p) (g p)) μ :=
    (h.flux_int 0 0).add (h.flux_int 1 1)
  have hj : Integrable (fun p => divJ (m p) (g p)) μ :=
    (h.flux_int 1 0).sub (h.flux_int 0 1)
  have hu := hm.sub' (h.along_int.const_mul 2)
  have hv := hj.sub' (h.across_int.const_mul 2)
  have hk : Integrable (fun p => twist (m p) (g p)) μ := (h 2 1 0).sub (h 2 0 1)
  simp_rw [rotated_eq]
  exact ((((hu.const_mul Di).sub (hv.const_mul Db)).const_mul (Real.cos t)).add
    (((hv.const_mul Di).add (hu.const_mul Db)).const_mul (Real.sin t))).add (hk.const_mul Db)

/-- Scalar Gauss-Green input on a general cylinder. It concerns each
product m_z m_j separately, with outward normal n and spin trace tr.
For a rectangular strip the slice proof below supplies the fluxes. -/
def PlanarGreen (μ : Measure X) (m : X → Vec) (g : X → Grad)
    (σ : Measure B) (tr n : B → Vec) : Prop :=
  ∀ i j : Fin 3, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
    Integrable (fun p => tr p 2 * tr p j * n p i) σ ∧
    face μ m g i j = ∫ p, tr p 2 * tr p j * n p i ∂σ

/-- Exact surface terms on a cylinder with no end faces. -/
theorem surface_deriv {tr n : B → Vec} (hp : Products μ m g)
    (hG : PlanarGreen μ m g σ tr n) (hn : ∀ᵐ p ∂σ, n p 0 = 0) (Di Db : ℝ) :
    HasDerivAt (energy μ Di Db m g)
      (-2 * Di * (∫ p, across (m p) (g p) ∂μ) +
        Di * (∫ p, tr p 2 * tr p 0 * n p 1 ∂σ) +
       (-2 * Db * (∫ p, along (m p) (g p) ∂μ) +
        Db * (∫ p, tr p 2 * tr p 1 * n p 1 ∂σ))) 0 := by
  have hx (j : Fin 3) (hj : j = 0 ∨ j = 1) : face μ m g 0 j = 0 := by
    rw [(hG 0 j (.inl rfl) hj).2]
    apply integral_eq_zero_of_ae
    filter_upwards [hn] with p h
    simp [h]
  refine (energy_deriv hp Di Db).congr_deriv ?_
  rw [hx 0 (.inl rfl), hx 1 (.inr rfl), (hG 1 0 (.inr rfl) (.inl rfl)).2,
    (hG 1 1 (.inr rfl) (.inr rfl)).2]
  ring

end Surface

/-- Integration of a scalar product derivative on an absolutely
continuous coordinate slice. The two endpoints are genuine traces. -/
theorem flux_interval {a b : ℝ} {f : ℝ → Vec} {G : ℝ → Grad} {i j : Fin 3}
    (ha : ∀ k, AbsolutelyContinuousOnInterval (fun x => f x k) a b)
    (hd : ∀ k, ∀ᵐ x, x ∈ uIoc a b → deriv (fun y => f y k) x = G x i k) :
    (∫ x in a..b, flux i j (f x) (G x)) = f b 2 * f b j - f a 2 * f a j := by
  rw [← (ha 2).integral_deriv_mul_eq_sub (ha j)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd j, hd 2] with x hj hz hx
  rw [hj hx, hz hx]
  unfold flux
  ring

theorem flux_line {f : ℝ → Vec} {G : ℝ → Grad} {i j : Fin 3}
    (ha : ∀ k a b, AbsolutelyContinuousOnInterval (fun x => f x k) a b)
    (hd : ∀ k, ∀ᵐ x, deriv (fun y => f y k) x = G x i k)
    (hi : Integrable (fun x => flux i j (f x) (G x)))
    (hl : Tendsto (fun x => f x 2 * f x j) atBot (𝓝 0))
    (hr : Tendsto (fun x => f x 2 * f x j) atTop (𝓝 0)) :
    (∫ x, flux i j (f x) (G x)) = 0 := by
  have h := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have ht : Tendsto (fun t => ∫ x in -t..t, flux i j (f x) (G x)) atTop (𝓝 0) := by
    have h' := hr.sub (hl.comp tendsto_neg_atTop_atBot)
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards with t
    exact (flux_interval (G := G) (j := j) (i := i) (fun k => ha k (-t) t)
      (fun k => (hd k).mono fun _ h _ => h)).symm
  exact tendsto_nhds_unique h ht


namespace Strip

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SigmaFinite ν]
  {a b : ℝ} {m : (Z × ℝ) × ℝ → Vec} {g : (Z × ℝ) × ℝ → Grad}

/-- The point ((z,x),y) in a strip a < y ≤ b. -/
def vol (ν : Measure Z) (a b : ℝ) : Measure ((Z × ℝ) × ℝ) := (ν.prod volume).prod (volume.restrict (Ioc a b))

def edge (m : (Z × ℝ) × ℝ → Vec) (a b : ℝ) (j : Fin 3) (p : Z × ℝ) :=
  m (p,b) 2 * m (p,b) j - m (p,a) 2 * m (p,a) j

def Longitudinal (ν : Measure Z) (a b : ℝ) (m : (Z × ℝ) × ℝ → Vec)
    (g : (Z × ℝ) × ℝ → Grad) : Prop :=
  ∀ᵐ y ∂volume.restrict (Ioc a b), ∀ᵐ z ∂ν,
    (∀ k l r, AbsolutelyContinuousOnInterval (fun x => m ((z,x),y) k) l r) ∧
    (∀ k, ∀ᵐ x, deriv (fun t => m ((z,t),y) k) x = g ((z,x),y) 0 k) ∧
    ∀ j, j = 0 ∨ j = 1 →
      Tendsto (fun x => m ((z,x),y) 2 * m ((z,x),y) j) atBot (𝓝 0) ∧
      Tendsto (fun x => m ((z,x),y) 2 * m ((z,x),y) j) atTop (𝓝 0)

def Lateral (ν : Measure Z) (a b : ℝ) (m : (Z × ℝ) × ℝ → Vec)
    (g : (Z × ℝ) × ℝ → Grad) : Prop :=
  ∀ᵐ p ∂ν.prod volume,
    (∀ k, AbsolutelyContinuousOnInterval (fun y => m (p,y) k) a b) ∧
    (∀ k, ∀ᵐ y, y ∈ uIoc a b → deriv (fun t => m (p,t) k) y = g (p,y) 1 k)

theorem face_x (hp : Products (vol ν a b) m g) (hx : Longitudinal ν a b m g)
    (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    face (vol ν a b) m g 0 j = 0 := by
  have hi := hp.flux_int 0 j
  unfold face vol
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hx, hi.prod_left_ae] with y hy hiy
  rw [integral_prod _ hiy]
  apply integral_eq_zero_of_ae
  filter_upwards [hy, hiy.prod_right_ae] with s hs his
  exact flux_line (G := fun x => g ((s,x),y)) (i := 0) (j := j)
    (f := fun x => m ((s,x),y)) hs.1 hs.2.1 his (hs.2.2 j hj).1 (hs.2.2 j hj).2

theorem face_y (hab : a ≤ b) (hp : Products (vol ν a b) m g)
    (hy : Lateral ν a b m g) (j : Fin 3) :
    Integrable (edge m a b j) (ν.prod volume) ∧
    face (vol ν a b) m g 1 j = ∫ p, edge m a b j p ∂ν.prod volume := by
  have hi := hp.flux_int 1 j
  have he : (fun p => ∫ y in Ioc a b, flux 1 j (m (p,y)) (g (p,y))) =ᵐ[ν.prod volume]
      edge m a b j := by
    filter_upwards [hy] with p h
    rw [← intervalIntegral.integral_of_le hab]
    exact flux_interval (G := fun y => g (p,y)) (i := 1) (j := j)
      (f := fun y => m (p,y)) h.1 h.2
  exact ⟨hi.integral_prod_left.congr he, (integral_prod _ hi).trans (integral_congr_ae he)⟩

/-- The outward normal contributes + at b and - at a for both torques.
The net traces are integrable by the preceding lemma. -/
theorem strip_deriv (hab : a ≤ b) (hp : Products (vol ν a b) m g)
    (hx : Longitudinal ν a b m g) (hy : Lateral ν a b m g) (Di Db : ℝ) :
    HasDerivAt (energy (vol ν a b) Di Db m g)
      (-2 * Di * (∫ p, across (m p) (g p) ∂vol ν a b) +
        Di * (∫ p, edge m a b 0 p ∂ν.prod volume) +
       (-2 * Db * (∫ p, along (m p) (g p) ∂vol ν a b) +
        Db * (∫ p, edge m a b 1 p ∂ν.prod volume))) 0 := by
  refine (energy_deriv hp Di Db).congr_deriv ?_
  rw [face_x hp hx 0 (.inl rfl), face_x hp hx 1 (.inr rfl),
    (face_y hab hp hy 0).2, (face_y hab hp hy 1).2]
  ring

end Strip

end MicromagneticDynamicsLaw.DMI
