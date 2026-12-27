-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.ResultsDriven

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff ENNReal

/-! Theorem 1.1 on the periodic film. Spatial fields are taken modulo null sets.
The reference problem is posed on the entire exterior cylinder. -/
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Pt (L : ℝ) := ℝ × AddCircle L × ℝ
abbrev depth (h : ℝ) := Ioo (-h/2) (h/2)
abbrev sectionVol (L : ℝ) [Fact (0 < L)] := (volume : Measure (AddCircle L)).prod (volume : Measure ℝ)
abbrev extVol (L : ℝ) [Fact (0 < L)] := (volume : Measure ℝ).prod (sectionVol L)
abbrev areaVol (L h : ℝ) [Fact (0 < L)] := (sectionVol L).restrict (univ ×ˢ depth h)
abbrev vol (L h : ℝ) [Fact (0 < L)] := (volume : Measure ℝ).prod (areaVol L h)
abbrev Field3 (L h : ℝ) [Fact (0 < L)] := Lp V 2 (vol L h)
abbrev Grad (L h : ℝ) [Fact (0 < L)] := Fin 3 → Field3 L h
abbrev times (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
def avg (T : ℝ) (f : ℝ → ℝ) := (∫ t, f t ∂times T) / T
def z : V := !₂[0,0,1]
def cross (m v : V) : V := WithLp.toLp 2 (crossProduct m v)
def perp (m v : V) := v - ⟪m,v⟫ • m

variable {L h T : ℝ} [Fact (0 < L)]
abbrev Chart := ℝ × ℝ × ℝ
def cover (L : ℝ) (a : Chart) : Pt L := (a.1, a.2.1, a.2.2)
def probe (Z : Set ℝ) (f : Pt L → ℝ) : Prop :=
  ContDiff ℝ ∞ (f ∘ cover L) ∧ HasCompactSupport f ∧ ∀ p ∈ tsupport f, p.2.2 ∈ Z
def diff (i : Fin 3) (f : Pt L → ℝ) (p : Pt L) :=
  let e : Chart := ![(1,0,0), (0,1,0), (0,0,1)] i
  deriv (fun t : ℝ => f (p + cover L (t • e))) 0

/-- Distributional derivatives use interior scalar probes. The field has free traces. -/
def spatial (m : Pt L → V) (G : Grad L h) : Prop :=
  ∀ f, probe (depth h) f → ∀ i j, Integrable (fun p => m p j * diff i f p) (vol L h) ∧
    (∫ p, m p j * diff i f p ∂vol L h) = -(∫ p, G i p j * f p ∂vol L h)

/-- Orthogonal projection of the zero extension onto the closed span of test gradients. -/
def project (u : Field3 L h) : Lp V 2 (extVol L) :=
  let W := Submodule.span ℝ {w : Lp V 2 (extVol L) | ∃ f, probe univ f ∧
    ∀ᵐ p ∂extVol L, w p = WithLp.toLp 2 (fun i => diff i f p)}
  let Ω : Set (Pt L) := univ ×ˢ (univ ×ˢ depth h)
  have he : vol L h = (extVol L).restrict Ω :=
    (congrArg (fun ρ : Measure ℝ => ρ.prod (areaVol L h))
      (Measure.restrict_univ (μ := (volume : Measure ℝ)))).symm.trans
      (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := sectionVol L)
        univ (univ ×ˢ depth h))
  have hu : MemLp (Ω.indicator u) 2 (extVol L) :=
    (memLp_indicator_iff_restrict (MeasurableSet.univ.prod
      (MeasurableSet.univ.prod measurableSet_Ioo)).nullMeasurableSet).mpr
      ((congrArg (fun ρ => MemLp (⇑u) 2 ρ) he).mp (Lp.memLp u))
  W.topologicalClosure.starProjection (hu.toLp _)

/-- The two end states are critical with zero subtracted energy. The two
bounds are uniform first-order Taylor and gradient estimates on the sphere. -/
structure Film (L h : ℝ) [Fact (0 < L)] where
  thickness : 0 < h
  r : ℝ → V
  smooth : ContDiff ℝ ∞ r
  unit : ∀ x, ‖r x‖ = 1
  planar : ∀ x, r x 0 = 0
  odd : ∀ x, r (-x) 2 = -r x 2
  R : ℝ
  width : 0 < R
  left : ∀ x, x ≤ -R → r x = EuclideanSpace.single 2 1
  right : ∀ x, R ≤ x → r x = -EuclideanSpace.single 2 1
  A : AddCircle L × ℝ → ℝ
  bounded : MemLp (fun p => A p.2) ⊤ (vol L h)
  coercive : ∃ a > 0, ∀ᵐ p ∂areaVol L h, a ≤ A p
  Φ : AddCircle L × ℝ → V → ℝ
  grad : AddCircle L × ℝ → V → V
  meas : Measurable (Function.uncurry Φ)
  gradMeas : Measurable (Function.uncurry grad)
  poles : ∀ y m, ‖m‖ = 1 → m 0 = 0 → m 1 = 0 → Φ y m = 0 ∧ grad y m = 0
  C : ℝ
  lip : ∀ y m n, ‖m‖ = 1 → ‖n‖ = 1 → ‖grad y n - grad y m‖ ≤ C * ‖n-m‖
  taylor : ∀ y m n, ‖m‖ = 1 → ‖n‖ = 1 → |Φ y n - Φ y m - ⟪grad y m, n-m⟫| ≤ C * ‖n-m‖^2
  Di : ℝ
  Db : ℝ
  M : ℝ
  μ₀ : ℝ
  γ : ℝ
  s : ℝ
  α : ℝ
  β : ℝ
  u : ℝ
  H : ℝ
  pol : V
  d : Pt L → ℝ
  pin : Field3 L h → ℝ
  saturation : 0 < M
  vacuum : 0 < μ₀
  spin : 0 < s
  damping : 0 < α
  scale : s * γ = μ₀ * M
  polarization : ‖pol‖ = 1
  localized : MemLp d 2 (vol L h)

/-- Poisson average of a scalar profile, with signed height coordinate s. -/
def avgPoisson (f : ℝ → ℝ) (x s : ℝ) :=
  (1 / Real.pi) * ∫ t : ℝ, f (x + s*t) / (1 + t^2)
def sheet (f : ℝ → ℝ) (a x z : ℝ) :=
  (1/2 : ℝ) * ∫ s in |z-a|..|z+a|, avgPoisson f x s
def vertical (f : ℝ → ℝ) (a x z : ℝ) :=
  (1/2 : ℝ) * (Real.sign (z+a) * avgPoisson f x |z+a| -
    Real.sign (z-a) * avgPoisson f x |z-a|)
def Film.U (B : Film L h) (p : Pt L) :=
  sheet (fun x => B.r x 2) (h/2) p.1 p.2.2
def Film.Hd (B : Film L h) (p : Pt L) : V :=
  let f := fun x => B.r x 2
  (-B.M) • (sheet (deriv f) (h/2) p.1 p.2.2 • EuclideanSpace.single 0 1 +
    vertical f (h/2) p.1 p.2.2 • EuclideanSpace.single 2 1)

/-- Bounded normalized reference field Hd = −M ∇U, with the full slab source. -/
structure Poisson (B : Film L h) : Prop where
  potential : LocallyIntegrable B.U (extVol L)
  meas : AEStronglyMeasurable B.Hd (extVol L)
  bound : ∃ c : ℝ, ∀ᵐ p ∂extVol L, ‖B.Hd p‖ ≤ c
  field : ∀ f, probe univ f → ∀ i, (∫ p, B.Hd p i * f p ∂extVol L) =
    B.M * ∫ p, B.U p * diff i f p ∂extVol L
  source : ∀ f, probe univ f → (∫ p, B.U p * ∑ i, diff i (diff i f) p ∂extVol L) =
    -(∫ p, (depth h).indicator (fun _ => B.r p.1 2) p.2.2 * diff 2 f p ∂extVol L)
  left : ∀ᵐ y ∂sectionVol L, Tendsto (fun x => B.Hd (x,y)) atBot
    (𝓝 (-(B.M • (depth h).indicator (fun _ => EuclideanSpace.single 2 1) y.2)))
  right : ∀ᵐ y ∂sectionVol L, Tendsto (fun x => B.Hd (x,y)) atTop
    (𝓝 (B.M • (depth h).indicator (fun _ => EuclideanSpace.single 2 1) y.2))

structure Wall (L h : ℝ) [Fact (0 < L)] where
  w : ℝ → Field3 L h
  G : ℝ → Grad L h
  p : ℝ → Field3 L h
  b : ℝ → Field3 L h

variable (B : Film L h) (m : Wall L h)
def spin (t : ℝ) (y : Pt L) := B.r y.1 + m.w t y
def density (t : ℝ) (y : Pt L) : ℝ :=
  let a := spin B m t y
  let g := fun i => m.G t i y
  B.A y.2 * (∑ i, ‖g i‖^2) + B.Φ y.2 a +
    (B.Di * ((a 2 * g 0 0 + a 2 * g 1 1) - (a 0 * g 0 2 + a 1 * g 1 2)) +
     B.Db * ((a 0 * g 1 2 - a 0 * g 2 1) + (a 1 * g 2 0 - a 1 * g 0 2) +
       (a 2 * g 0 1 - a 2 * g 1 0)))
def energy (t : ℝ) :=
  (∫ y, density B m t y ∂vol L h) + (B.μ₀ * B.M^2 / 2 * ‖project (m.w t)‖^2 -
    B.μ₀ * B.M * ∫ y, ⟪B.Hd y, m.w t y⟫ ∂vol L h) + B.pin (m.w t)

/-- In-plane divergences removed before taking the variation, retaining the z derivatives. -/
def chiral (a : Pt L → V) (g : Grad L h) :=
  let I := fun (j i k : Fin 3) => ∫ y, a y j * g i y k ∂vol L h
  (-2) * B.Di * (I 0 0 2 + I 1 1 2) +
    B.Db * (2 * (I 0 1 2 - I 1 0 2) + (I 1 2 0 - I 0 2 1))
def variation (t : ℝ) (v : Field3 L h) (k : Grad L h) :=
  (∑ i, 2 * ∫ y, B.A y.2 * ⟪m.G t i y,k i y⟫ ∂vol L h) +
    (∫ y, ⟪B.grad y.2 (spin B m t y),v y⟫ ∂vol L h) +
    (chiral B v (m.G t) + chiral B (spin B m t) k) +
    -B.μ₀ * B.M * ((∫ y, ⟪B.Hd y,v y⟫ ∂vol L h) - B.M * ⟪project (m.w t),project v⟫)

/-- Weak natural boundary condition for all tangent H¹ variations and the
pointwise Gilbert equation. Neither g nor H_eff is given any L² bound. -/
def equation (t : ℝ) (g H_eff : Pt L → V) : Prop :=
  (∀ (v : Field3 L h) (k : Grad L h), spatial v k → (∀ᵐ y ∂vol L h, ⟪spin B m t y,v y⟫ = 0) →
    variation B m t v k = ∫ y, ⟪g y,v y⟫ ∂vol L h) ∧
  ∀ᵐ y ∂vol L h, let a := spin B m t y
                  let p := m.p t y
                  let q := B.u • m.G t 0 y
                  (B.μ₀ * B.M) • perp a (H_eff y) =
                    -g y - m.b t y + (B.μ₀ * B.M * B.H) • perp a z ∧
                  p + q = (-B.γ) • cross a (H_eff y) + B.α • cross a p +
                    B.β • cross a q + (B.γ * B.d y) • cross a (cross a B.pol)

def tails (f : ℝ → Field3 L h) (T : ℝ) : Prop :=
  ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ᵐ t ∂times T, (∫⁻ y, ‖f t y‖ₑ ∂vol L h) ≤ c

/-- w is the excess over r. The pinning energy is differentiable along the
trajectory and b is its spatial variation. Both disappear for zero pinning. -/
structure Strong (T : ℝ) : Prop where
  positive : 0 < T
  ac : AbsolutelyContinuousOnInterval m.w 0 T
  acG : ∀ i, AbsolutelyContinuousOnInterval (fun t => m.G t i) 0 T
  velocity : MemLp m.p 2 (times T)
  tail : tails m.w T
  gradTail : ∀ i, tails (fun t => m.G t i) T
  sphere : ∀ᵐ t ∂times T, ∀ᵐ y ∂vol L h, ‖spin B m t y‖ = 1
  weak : ∀ᵐ t ∂times T, spatial (spin B m t) (m.G t)
  longitudinal : ∀ᵐ t ∂times T, ∃ k : Grad L h, spatial (m.G t 0) k
  temporal : ∀ᵐ t ∂times T, HasDerivAt m.w (m.p t) t ∧
    ∃ k : Grad L h, ∀ i, HasDerivAt (fun s => m.G s i) (k i) t
  pinning : ∀ᵐ t ∂times T, HasDerivAt (B.pin ∘ m.w) ⟪m.b t,m.p t⟫ t
  disabled : B.pin = 0 → ∀ᵐ t ∂times T, m.b t = 0
  regular : DifferentiableOn ℝ (B.pin ∘ m.w) (Icc 0 T)
  llg : ∀ᵐ t ∂times T, ∃ g H_eff, equation B m t g H_eff

def area (L h : ℝ) [Fact (0 < L)] := (areaVol L h).real univ
def load := 2 * area L h * (B.s * B.γ * B.H)
def position (t : ℝ) := (∫ y, ⟪z,m.w t y⟫ ∂vol L h) / (2 * area L h)
def speed (t : ℝ) := (∫ y, ⟪z,m.p t y⟫ ∂vol L h) / (2 * area L h)
def stiffness (t : ℝ) := ‖m.G t 0‖^2
def dissipation (t : ℝ) := ‖m.p t‖^2
def correlation (t : ℝ) := -⟪m.G t 0,m.p t⟫
def phase (t : ℝ) := ∫ y, ⟪spin B m t y,cross (m.G t 0 y) (m.p t y)⟫ ∂vol L h
def torque (t : ℝ) := -(B.s * B.γ) * ∫ y, B.d y * ⟪B.pol,cross (spin B m t y) (m.G t 0 y)⟫ ∂vol L h
def power (t : ℝ) := -(B.s * B.γ) * ∫ y, B.d y * ⟪cross (spin B m t y) B.pol,m.p t y⟫ ∂vol L h
def pinForce (t : ℝ) := -⟪m.b t,m.G t 0⟫
def net (t : ℝ) := load B + B.β * B.s * B.u * stiffness m t + torque B m t - pinForce m t
def rate (t : ℝ) := load B * speed m t + power B m t - B.α * B.s * dissipation m t -
  B.s * B.u * phase B m t + B.β * B.s * B.u * correlation m t

variable {B m}

private theorem project_exterior (v : Field3 L h) :
    project v = ((Noether.TestFamily.exterior L).exterior (Noether.Cylinder.slab L h)).P v := by
  have he : {w : Lp V 2 (extVol L) | ∃ f, probe univ f ∧
      ∀ᵐ p ∂extVol L, w p = WithLp.toLp 2 (fun i => diff i f p)} =
      (Noether.TestFamily.exterior L).gradients := by
    rw [Noether.TestFamily.exterior_gradients]
    ext w
    constructor
    · rintro ⟨f,hf,hw⟩
      let g : Noether.TestFamily.Test L univ := ⟨f,hf.1,hf.2.1,hf.2.2⟩
      exact ⟨g,Lp.ext ((g.gradient_ae (ν := Noether.Cylinder.transverse L)).trans (hw.mono fun _ hy => hy.symm))⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g.val,⟨g.smooth,g.compact,g.inside⟩,g.gradient_ae⟩
  unfold project
  simp only [he]
  rfl

private def magnet (B : Film L h) : Fourier.Periodic.Magnet where
  r := B.r
  cont := B.smooth.continuous
  unit := B.unit
  r_x := B.planar
  r_z := B.odd
  width := B.R
  positive := B.width
  left := B.left
  right := B.right
  reg := ((EuclideanSpace.proj 2 : V →L[ℝ] ℝ).contDiff.comp B.smooth).of_le (by simp)

private theorem sheet_exists (B : Film L h) : Poisson B := by
  have hc : ContDiff ℝ 2 (magnet B).z :=
    ((EuclideanSpace.proj 2 : V →L[ℝ] ℝ).contDiff.comp B.smooth).of_le (by simp)
  have sol := (magnet B).poisson L B.thickness B.M hc
  let t (g : Pt L → ℝ) (hg : probe univ g) : Fourier.Periodic.Test L :=
    ⟨g,hg.1,hg.2.1,hg.2.2⟩
  exact ⟨sol.integrable,sol.measurable,sol.bounded,
    fun g hg i => sol.gradient (t g hg) i, fun g hg => sol.equation (t g hg),
    sol.left,sol.right⟩

private theorem Strong.poisson (_hs : Strong B m T) : Poisson B := sheet_exists B

private theorem normalized (hp : Poisson B) :
    Fourier.Periodic.NormalizedPoisson (magnet B) h B.M B.U B.Hd :=
  ⟨hp.potential, hp.meas, hp.bound,
    fun g => hp.field g.val ⟨g.smooth,g.compact,g.inside⟩,
    fun g => hp.source g.val ⟨g.smooth,g.compact,g.inside⟩, hp.left, hp.right⟩

private def slab (hp : Poisson B) : Pinned.Periodic.Slab L h where
  thickness := B.thickness
  ref := Fourier.Periodic.fromPoisson (normalized hp) B.thickness B.saturation
  A := ⟨B.A, B.bounded.toLp _, B.bounded.coeFn_toLp⟩
  Φ := ⟨B.Φ,B.grad,B.meas,B.gradMeas,B.poles,B.C,B.lip,B.taylor⟩
  Di := B.Di
  Db := B.Db
  μ₀ := B.μ₀
  drive := ⟨B.α,B.β,B.s,B.γ,B.u,B.H,B.pol,B.d,B.localized⟩
  scale := B.scale
  spin := B.spin
  damping := B.damping

private def path (m : Wall L h) : Pinned.Periodic.Wall L h := ⟨m.w,m.G,m.p⟩

private theorem spatial_iff (a : Pt L → V) (G : Grad L h) :
    spatial a G ↔ Noether.TestFamily.distributional (Noether.TestFamily.depth h) a
      (ν := Noether.Cylinder.sectionMeasure L h) G :=
  ⟨fun hs g => hs g.val ⟨g.smooth,g.compact,g.inside⟩,
    fun hs f hf => hs ⟨f,hf.1,hf.2.1,hf.2.2⟩⟩

private theorem project_eq (hp : Poisson B) (v : Field3 L h) :
    project v = (slab hp).film.D.P v := project_exterior v

private theorem energy_eq (hp : Poisson B) (m : Wall L h) :
    energy B m = fun t => (slab hp).literal (path m) t + (B.pin ∘ m.w) t := by
  funext t
  unfold energy
  rw [project_eq hp]
  rfl

private theorem chiral_eq (B : Film L h) (a : Pt L → V) (G : Grad L h)
    {x y : Noether.Scalar (areaVol L h)} (hx : ∀ᵐ p ∂vol L h, x p = a p 0)
    (hy : ∀ᵐ p ∂vol L h, y p = a p 1) :
    chiral B a G = Noether.dmi B.Di B.Db x y G := by
  have he {j : Fin 3} {b : Noether.Scalar (areaVol L h)}
      (hb : ∀ᵐ p ∂vol L h, b p = a p j) (i k : Fin 3) :
      ⟪b,Noether.component k (G i)⟫ = ∫ p, a p j * G i p k ∂vol L h := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb,Noether.component_ae k (G i)] with p h₁ h₂
    rw [h₁,h₂,Real.inner_apply,mul_comm]
  simp only [chiral, Noether.dmi, he hx, he hy]

private theorem variation_eq (hp : Poisson B) (m : Wall L h) (t : ℝ)
    (v : Field3 L h) (k : Grad L h) (ht : Noether.Tangent (slab hp).film.R (m.w t) v) :
    variation B m t v k = (slab hp).film.variation (m.w t) (m.G t) v k := by
  let F := (slab hp).film
  have hA : (∑ i, 2 * ∫ y, B.A y.2 * ⟪m.G t i y,k i y⟫ ∂vol L h) = F.A.variation (m.G t) k := by
    apply Finset.sum_congr rfl
    intro i _
    erw [L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [Noether.weight_ae F.A.coeff (m.G t i), F.A.eq] with y h₁ h₂
    erw [h₁,h₂, real_inner_smul_left]
    rfl
  have h₁ := chiral_eq B v (m.G t) (Noether.component_ae 0 v) (Noether.component_ae 1 v)
  have h₂ := chiral_eq B (spin B m t) k (F.T.transverse_ae 0 (.inl rfl) (m.w t))
    (F.T.transverse_ae 1 (.inr rfl) (m.w t))
  erw [variation, hA, h₁, h₂, project_eq hp, project_eq hp, Noether.Film.variation,
    Noether.Exterior.work, (F.D.field_pair F.T F.M (m.w t) v ht).2]
  rfl

private theorem graph (hs : Strong B m T) :
    Ferri.Bridge.Graph (Noether.TestFamily.interior L h) (slab hs.poisson).film.R (path m) T := by
  refine ⟨⟨hs.ac,hs.acG⟩,hs.velocity,hs.sphere,?_,?_,?_,?_,?_⟩
  · exact hs.weak.mono fun _ ht =>
      (Noether.TestFamily.interior_weak _ _).mpr ((spatial_iff _ _).mp ht)
  · have hu : Pinned.UniformL1 (path m).u T := hs.tail
    exact hu.all hs.positive hs.ac
  · intro t ht i
    have hg : Pinned.UniformL1 (fun r => (path m).g r i) T := hs.gradTail i
    exact hg.all hs.positive (hs.acG i) t ht
  · filter_upwards [hs.longitudinal] with t ht
    obtain ⟨k,hk⟩ := ht
    exact ⟨k,(Noether.TestFamily.interior_h1 _ _).mpr ((spatial_iff _ _).mp hk)⟩
  · filter_upwards [hs.temporal] with t ht
    obtain ⟨hd,k,hk⟩ := ht
    exact ⟨k,hd,hk⟩

private theorem slice_data (hs : Strong B m T) :
    ∀ᵐ t ∂times T, ∀ g H_eff, equation B m t g H_eff →
      MemLp g 2 (vol L h) ∧
      Noether.TestFamily.Robin (slab hs.poisson).film (m.w t) (m.G t) g := by
  let S := slab hs.poisson
  let Jt := Noether.TestFamily.interior L h
  filter_upwards [(graph hs).layer S.film.T hs.positive] with t ht
  intro g H_eff he
  have hu := ht.sphere.self_of_nhds
  let q := DMI.spin S.film.T hu
  let a := DMI.axis S.film.T hu
  obtain ⟨k,hk⟩ := ht.space
  obtain ⟨_,hd⟩ := ht.time
  have hdX := Jt.strong_wall S.film.T S.background.translations hu ht.weak.self_of_nhds hk
  have hx : q.Tangent (m.G t 0) := by
    simpa using! Noether.tangent_of_deriv hdX.value (.of_forall fun r => hu.move r)
  have hv : q.Tangent (m.p t) := Noether.tangent_of_deriv hd.value ht.sphere
  have hllg : S.drive.Equation q (m.G t 0) (m.p t) (m.b t) g H_eff := by
    refine ⟨?_,he.2.mono fun _ h => h.2⟩
    rw [S.scale]
    exact he.2.mono fun _ h => h.1
  have hg := S.drive.internal_ae a rfl hx hv hllg
  have hi : MemLp g 2 (vol L h) := (Lp.memLp _).ae_eq hg
  refine ⟨hi,?_⟩
  intro v K hK htan
  refine ⟨?_,(variation_eq hs.poisson m t v K htan).symm.trans
    (he.1 v K ((spatial_iff v K).mpr hK) htan)⟩
  apply (L2.integrable_inner (𝕜 := ℝ) (S.drive.internal a (m.G t 0) (m.p t) (m.b t)) v).congr
  filter_upwards [hg] with y hy
  rw [hy]

/-- For Strong wall motion on a periodic Film the explicit field solves the normalized Poisson problem and,
at almost every time, each weak Robin and Gilbert solution has L² internal force and zero translation work. -/
theorem cancellation (hs : Strong B m T) :
    Poisson B ∧ ∀ᵐ t ∂times T, ∀ g H_eff, equation B m t g H_eff →
      MemLp g 2 (vol L h) ∧ (∃ k : Grad L h, spatial (m.G t 0) k ∧ variation B m t (m.G t 0) k = 0) ∧
      (∫ y, ⟪g y,m.G t 0 y⟫ ∂vol L h) = 0 := by
  refine ⟨sheet_exists B,?_⟩
  let S := slab hs.poisson
  let Jt := Noether.TestFamily.interior L h
  filter_upwards [slice_data hs,(graph hs).layer S.film.T hs.positive] with t ht hw
  intro g H_eff he
  obtain ⟨hi,hr⟩ := ht g H_eff he
  obtain ⟨k,hk⟩ := hw.space
  obtain ⟨_,_,hz⟩ := S.film.weak_noether Jt S.background.covariance S.background.translations
    hw.int hw.sphere.self_of_nhds hw.weak.self_of_nhds hk ((Noether.TestFamily.robin_iff _ _ _ _).mpr hr)
  have hK := (spatial_iff _ _).mpr ((Noether.TestFamily.interior_h1 _ _).mp hk)
  have hu := hw.sphere.self_of_nhds
  have hd := Jt.strong_wall S.film.T S.background.translations hu hw.weak.self_of_nhds hk
  have hx : Noether.Tangent S.film.R (m.w t) (m.G t 0) := by
    simpa using! Noether.tangent_of_deriv hd.value (.of_forall fun r => hu.move r)
  exact ⟨hi,⟨k,hK,(he.1 _ _ hK hx).trans hz⟩,hz⟩

private theorem strong (hs : Strong B m T) :
    Pinned.Periodic.Strong (slab hs.poisson) (path m) m.b (B.pin ∘ m.w) T := by
  refine ⟨hs.positive,⟨hs.ac,hs.acG⟩,hs.velocity,hs.tail,hs.gradTail,hs.sphere,?_,?_,?_,?_,?_⟩
  · exact hs.weak.mono fun _ ht => (spatial_iff _ _).mp ht
  · filter_upwards [hs.longitudinal] with t ht
    obtain ⟨k,hk⟩ := ht
    exact ⟨k,(spatial_iff _ _).mp hk⟩
  · exact (graph hs).temporal
  · filter_upwards [hs.pinning] with t hd
    rw [L2.inner_def] at hd
    exact hd
  · filter_upwards [hs.llg, slice_data hs] with t ht hw
    obtain ⟨g,H,hg⟩ := ht
    exact ⟨g,H,(hw g H hg).2,hg.2⟩

/-- Assume Strong wall motion on a periodic Film for T > 0, including absolutely continuous L² excess and
gradient, essentially uniform L¹ bounds, L² velocity, H¹ longitudinal derivative and the pinning chain rule. -/
theorem master_law (hs : Strong B m T) :
    let X := avg T (stiffness m)
    let P := avg T (phase B m)
    let F := avg T (net B m)
    let E := energy B m
    area L h = L * h ∧ load B = 2 * (L*h) * B.μ₀ * B.M * B.H ∧
    (∀ t ∈ Icc 0 T, Integrable (density B m t) (vol L h)) ∧
    (∀ᵐ t ∂times T, HasDerivAt (position m) (speed m t) t ∧
      B.s * phase B m t + B.α * B.s * correlation m t = net B m t ∧
      HasDerivAt E (rate B m t) t ∧
      deriv E t + B.α * B.s * dissipation m t + B.s * B.u * phase B m t -
        B.β * B.s * B.u * correlation m t = load B * speed m t + power B m t) ∧
    AbsolutelyContinuousOnInterval E 0 T ∧ AbsolutelyContinuousOnInterval (B.pin ∘ m.w) 0 T ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      (∫ t in a..b, speed m t) = position m b - position m a ∧
      (∫ t in a..b, ⟪m.b t,m.p t⟫) = B.pin (m.w b) - B.pin (m.w a) ∧
      (∫ t in a..b, rate B m t) = E b - E a) ∧
    (E T - E 0) / T + B.α * B.s * avg T (dissipation m) + B.s * B.u * P -
      B.β * B.s * B.u * avg T (correlation m) = load B * avg T (speed m) + avg T (power B m) ∧
    B.s * P + B.α * B.s * avg T (correlation m) = F ∧
    AbsolutelyContinuousOnInterval (position m) 0 T ∧
    Integrable (stiffness m) (times T) ∧ Integrable (dissipation m) (times T) ∧
    Integrable (correlation m) (times T) ∧ Integrable (phase B m) (times T) ∧
    Integrable (speed m) (times T) ∧ Integrable (power B m) (times T) ∧
    Integrable (torque B m) (times T) ∧ Integrable (pinForce m) (times T) ∧
    Integrable (net B m) (times T) ∧ 0 < X ∧
    B.α * B.s * avg T (dissipation m) ≥ (1 / (B.α * B.s * X)) *
      (B.α^2 / (1 + B.α^2) * F^2 + (1 + B.α^2) * (B.s * P - F / (1 + B.α^2))^2) := by
  let S := slab hs.poisson
  have sh := strong hs
  have hm := Pinned.theorem_1_1_a sh hs.regular
  intro X P F
  rw [energy_eq hs.poisson]
  intro E
  obtain ⟨hi,hu,ha,_,hp,hf,hn,hx,hm⟩ := hm
  obtain ⟨hfin,hv,ht,hpow,hpin,_⟩ := Pinned.rates sh
  have hpos := Pinned.position_ac (m := path m) S.background.orientation sh.ac.value
    (by rw [uIcc_of_le hs.positive.le]; exact sh.solution.sphere)
  exact ⟨Pinned.Periodic.Slab.area_eq B.thickness,S.load,fun _ ht => (sh.literal_eq ht).1,
    hi,ha,hu,fun _ _ h₀ hab hT => sh.increments hs.regular h₀ hab hT,hp,hf,hpos,
    hfin.dx,hfin.dt,hfin.corr,hfin.top,hv,hpow,ht,hpin,hn,hx,hm⟩

variable (B m)
def changeRate (T : ℝ) := (energy B m T - energy B m 0) / T
def width (t : ℝ) := (∫ y, 1 - ⟪z,spin B m t y⟫^2 ∂vol L h) / area L h
def residual (c b t : ℝ) :=
  ∫ y, ‖m.p t y + c • m.G t 0 y - b • cross (spin B m t y) (m.G t 0 y)‖^2 ∂vol L h
def fieldOnly := B.u = 0 ∧ B.d = 0 ∧ B.pin = 0 ∧ 0 < B.H
def base (X : ℝ) := B.α / (1 + B.α^2) * (load B / (B.s * X))
def floorSpeed (X P : ℝ) := base B X + (1 + B.α^2) / (B.α * B.s * load B * X) *
  (B.s * P - load B / (1 + B.α^2))^2
variable {B m}

private theorem positive_load (hf : fieldOnly B) : 0 < load B := by
  have hl : 0 < L := Fact.out
  have hh := B.thickness
  have hμ := B.vacuum
  have hm := B.saturation
  have hz := hf.2.2.2
  rw [load, B.scale, show area L h = L * h from Pinned.Periodic.Slab.area_eq hh]
  positivity

private theorem free_balances (hs : Strong B m T) (hd : B.d = 0) (hn : B.pin = 0)
    (hz : B.β * B.s * B.u = 0) :
    B.s * avg T (phase B m) + B.α * B.s * avg T (correlation m) = load B ∧
    changeRate B m T + B.α * B.s * avg T (dissipation m) + B.s * B.u * avg T (phase B m) =
      load B * avg T (speed m) := by
  obtain ⟨_,_,_,_,_,_,_,hp,hf,_⟩ := master_law hs
  have he : net B m =ᵐ[times T] fun _ => load B := by
    filter_upwards [hs.disabled hn] with t h0
    simp [net,torque,pinForce,h0,hd,hz]
  have hz' : power B m = fun _ => 0 := by funext t; simp [power,hd]
  have h0 : avg T (power B m) = 0 := by rw [hz']; exact Ferri.avg_const hs.positive 0
  rw [hz,zero_mul,sub_zero,h0,add_zero] at hp
  exact ⟨hf.trans ((Ferri.avg_congr he).trans (Ferri.avg_const hs.positive _)),hp⟩

private theorem residual_slice (hs : Strong B m T) (c b : ℝ) :
    ∀ᵐ t ∂times T,
      residual B m c b t = dissipation m t - (2*c*correlation m t + 2*b*phase B m t -
        (c^2+b^2)*stiffness m t) ∧
      (residual B m c b t = 0 ↔ ∀ᵐ y ∂vol L h,
        m.p t y = (-c) • m.G t 0 y + b • cross (spin B m t y) (m.G t 0 y)) := by
  let S := slab hs.poisson
  filter_upwards [(strong hs).solution.slices] with t ht
  let q : Spin (vol L h) := DMI.spin S.film.T ht.sphere
  let x := m.G t 0
  let p := m.p t
  let r := p - (-c) • x - b • q.turn x
  have hae : ∀ᵐ y ∂vol L h, r y = p y + c • x y - b • cross (spin B m t y) (x y) := by
    filter_upwards [Lp.coeFn_sub (p - (-c) • x) (b • q.turn x),Lp.coeFn_sub p ((-c) • x),
      Lp.coeFn_smul (-c) x,Lp.coeFn_smul b (q.turn x),q.turn_ae x] with y hr hp hx hb hq
    unfold r
    rw [hr,Pi.sub_apply,hp,Pi.sub_apply,hx,hb,Pi.smul_apply,Pi.smul_apply,hq,neg_smul,sub_neg_eq_add]
    rfl
  have he : residual B m c b t = ‖r‖^2 := by
    rw [norm_formula]
    apply integral_congr_ae
    filter_upwards [hae] with y hy
    rw [hy]
  rw [he]
  constructor
  · have hph : phase B m t = ⟪q.turn x,p⟫ := Pinned.phase_eq (m := path m) (t := t) S.film.T ht.sphere
    have hx : q.Tangent x := ht.tangent S.background
    rw [hph]
    change ‖p - (-c) • x - b • q.turn x‖^2 = ‖p‖^2 -
      (2*c*(-⟪x,p⟫) + 2*b*⟪q.turn x,p⟫ - (c^2+b^2)*‖x‖^2)
    rw [norm_shift _ _ _ (q.orth x) (q.isometry x hx)]
    ring
  · rw [sq_eq_zero_iff, norm_eq_zero]
    constructor
    · intro heq
      filter_upwards [hae,Lp.coeFn_zero V 2 (vol L h)] with y hy hz
      rw [heq,hz,Pi.zero_apply] at hy
      change p y = (-c) • x y + b • cross (spin B m t y) (x y)
      rw [neg_smul,add_comm]
      exact eq_sub_of_add_eq (sub_eq_zero.mp hy.symm) |>.trans (sub_eq_add_neg _ _)
    · intro heq
      apply Lp.ext
      filter_upwards [hae,heq,Lp.coeFn_zero V 2 (vol L h)] with y hy he' hz
      rw [hy,hz,Pi.zero_apply]
      change p y = (-c) • x y + b • cross (spin B m t y) (x y) at he'
      rw [he',neg_smul]
      abel

private theorem residual_mean (hs : Strong B m T) (c b : ℝ) :
    avg T (residual B m c b) = avg T (dissipation m) -
      (2*c*avg T (correlation m) + 2*b*avg T (phase B m) - (c^2+b^2)*avg T (stiffness m)) ∧
    0 ≤ avg T (residual B m c b) ∧
    (avg T (residual B m c b) = 0 ↔ ∀ᵐ t ∂times T, ∀ᵐ y ∂vol L h,
      m.p t y = (-c) • m.G t 0 y + b • cross (spin B m t y) (m.G t 0 y)) := by
  have hi := (strong hs).solution.finite (slab hs.poisson).background
  have hc : Integrable (correlation m) (Ferri.window T) := hi.corr
  have hp : Integrable (phase B m) (Ferri.window T) := hi.top
  have hx : Integrable (stiffness m) (Ferri.window T) := hi.dx
  have ht : Integrable (dissipation m) (Ferri.window T) := hi.dt
  have h₁ : Integrable (fun t => 2*c*correlation m t + 2*b*phase B m t) (Ferri.window T) :=
    (hc.const_mul (2*c)).add (hp.const_mul (2*b))
  have h₂ : Integrable (fun t => 2*c*correlation m t + 2*b*phase B m t -
      (c^2+b^2)*stiffness m t) (Ferri.window T) := h₁.sub (hx.const_mul (c^2+b^2))
  have hr := residual_slice hs c b
  have he := hr.mono fun _ h => h.1
  have hn (t : ℝ) : 0 ≤ residual B m c b t := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(Ferri.avg_congr he).trans ?_, Ferri.avg_nonneg hs.positive hn, ?_⟩
  · rw [Ferri.avg_sub ht h₂,Ferri.avg_sub h₁ (hx.const_mul _),
      Ferri.avg_add (hc.const_mul _) (hp.const_mul _),Ferri.avg_mul,Ferri.avg_mul,Ferri.avg_mul]
    rfl
  · have hir : Integrable (residual B m c b) (times T) := (ht.sub h₂).congr (he.mono fun _ h => h.symm)
    rw [avg,div_eq_zero_iff,or_iff_left hs.positive.ne',
      integral_eq_zero_iff_of_nonneg_ae (.of_forall hn) hir]
    exact ⟨fun h => (hr.and h).mono fun _ ht => ht.1.2.mp ht.2,
      fun h => (hr.and h).mono fun _ ht => ht.1.2.mpr ht.2⟩

private theorem window_data (hs : Strong B m T) (hf : fieldOnly B) :
    B.s * avg T (phase B m) + B.α * B.s * avg T (correlation m) = load B ∧
    B.α * B.s * avg T (dissipation m) =
      load B * (avg T (speed m) - changeRate B m T / load B) := by
  obtain ⟨hc,hp⟩ := free_balances hs hf.2.1 hf.2.2.1 (by rw [hf.1,mul_zero])
  rw [hf.1,mul_zero,zero_mul,add_zero] at hp
  refine ⟨hc,?_⟩
  rw [mul_sub,mul_div_cancel₀ _ (positive_load hf).ne']
  linarith only [hp]

private theorem window_gap (hs : Strong B m T) (hf : fieldOnly B) (c b : ℝ) :
    avg T (speed m) - changeRate B m T / load B -
      fit B.α B.s (load B) c b (avg T (stiffness m)) (avg T (phase B m)) =
      B.α * B.s / load B * avg T (residual B m c b) := by
  obtain ⟨hc,hp⟩ := window_data hs hf
  have he : (load B - B.s * avg T (phase B m)) / (B.α * B.s) = avg T (correlation m) := by
    apply (div_eq_iff (mul_pos B.damping B.spin).ne').mpr
    linarith only [hc]
  have hv := (div_eq_iff (positive_load hf).ne').mpr (hp.trans (mul_comm _ _))
  rw [← hv,fit,he,(residual_mean hs c b).1]
  ring

private theorem fit_bound (hf : fieldOnly B) {X : ℝ} (hx : 0 < X) (P c b : ℝ) :
    fit B.α B.s (load B) c b X P ≤ floorSpeed B X P := by
  change _ ≤ floorValue B.α B.s (load B) X P
  rw [← fit_max _ _ _ _ _ B.damping B.spin (positive_load hf) hx]
  unfold fit
  apply mul_le_mul_of_nonneg_left _ (div_pos (mul_pos B.damping B.spin) (positive_load hf)).le
  generalize (load B - B.s * P) / (B.α * B.s) = C
  field_simp
  nlinarith only [sq_nonneg (c*X-C),sq_nonneg (b*X-P)]

/-- For Strong motion on a periodic Film assume fieldOnly (positive field, zero current, torque amplitude and pinning). -/
theorem field_window (hs : Strong B m T) (hf : fieldOnly B) :
    let X := avg T (stiffness m)
    let P := avg T (phase B m)
    let V₀ := avg T (speed m) - changeRate B m T / load B
    0 < X ∧ B.α * B.s * avg T (dissipation m) = load B * V₀ ∧
    base B X ≤ floorSpeed B X P ∧ floorSpeed B X P ≤ V₀ ∧
    (V₀ = floorSpeed B X P ↔ ∃ c b : ℝ, ∀ᵐ t ∂times T, ∀ᵐ y ∂vol L h,
      m.p t y = (-c) • m.G t 0 y + b • cross (spin B m t y) (m.G t 0 y)) ∧
    (floorSpeed B X P = base B X ↔ B.s * P = load B / (1 + B.α^2)) := by
  intro X P V₀
  have hx : 0 < X := (strong hs).solution.mean_stiffness_pos (slab hs.poisson).background
  have hf' := positive_load hf
  have hk := div_pos (mul_pos B.damping B.spin) hf'
  let c := (load B - B.s * P) / (B.α * B.s) / X
  let b := P / X
  have hgap : V₀ - floorSpeed B X P = B.α * B.s / load B * avg T (residual B m c b) := by
    have he : fit B.α B.s (load B) c b X P = floorSpeed B X P :=
      fit_max _ _ _ _ _ B.damping B.spin hf' hx
    rw [← he]
    exact window_gap hs hf c b
  obtain ⟨h₂,h₂eq⟩ := second_equality _ _ _ _ P B.damping B.spin hf' hx
  have h₁ : floorSpeed B X P ≤ V₀ := sub_nonneg.mp
    (hgap.symm ▸ mul_nonneg hk.le (residual_mean hs c b).2.1)
  refine ⟨hx,(window_data hs hf).2,h₂,h₁,⟨?_,?_⟩,h₂eq⟩
  · intro he
    rw [he,sub_self] at hgap
    exact ⟨c,b,(residual_mean hs c b).2.2.mp ((mul_eq_zero.mp hgap.symm).resolve_left hk.ne')⟩
  · rintro ⟨r,d,hd⟩
    have hg := window_gap hs hf r d
    rw [(residual_mean hs r d).2.2.mpr hd,mul_zero] at hg
    exact le_antisymm ((sub_eq_zero.mp hg).le.trans (fit_bound hf hx P r d)) h₁

variable {l : Filter ℝ} [l.NeBot] {X P D W v : ℝ}

/-- For a periodic Film with fieldOnly (positive field alone, no pinning), assume eventually Strong motion
along one proper filter. Let energy change per unit time tend to zero and mean speed, phase and stiffness
converge, with positive limiting stiffness. Test equality using the fixed limiting coefficients. -/
theorem field_limit (hs : ∀ᶠ T in l, Strong B m T) (hf : fieldOnly B)
    (he : Tendsto (changeRate B m) l (𝓝 0)) (hv : Tendsto (fun T => avg T (speed m)) l (𝓝 v))
    (hx : Tendsto (fun T => avg T (stiffness m)) l (𝓝 X)) (hX : 0 < X)
    (hp : Tendsto (fun T => avg T (phase B m)) l (𝓝 P)) :
    let c := (load B - B.s * P) / (B.α * B.s) / X
    let b := P / X
    Tendsto (fun T => B.α * B.s * avg T (dissipation m)) l (𝓝 (load B * v)) ∧
    base B X ≤ floorSpeed B X P ∧ floorSpeed B X P ≤ v ∧
    (v = floorSpeed B X P ↔ Tendsto (fun T => avg T (residual B m c b)) l (𝓝 0)) ∧
    (floorSpeed B X P = base B X ↔ B.s * P = load B / (1 + B.α^2)) := by
  intro c b
  have hF := positive_load hf
  have hk := div_pos (mul_pos B.damping B.spin) hF
  have hδ : Tendsto (fun T => changeRate B m T / load B) l (𝓝 0) := by
    simpa only [zero_div] using he.div_const (load B)
  have hV := hv.sub hδ
  rw [sub_zero] at hV
  have hfit : Tendsto (fun T => fit B.α B.s (load B) c b
      (avg T (stiffness m)) (avg T (phase B m))) l (𝓝 (floorSpeed B X P)) := by
    have hmax : fit B.α B.s (load B) c b X P = floorSpeed B X P :=
      fit_max _ _ _ _ _ B.damping B.spin hF hX
    rw [← hmax]
    exact fit_limit _ _ _ _ _ hx hp
  have h₁ : floorSpeed B X P ≤ v := floor_limit B.damping B.spin hF hv hδ hx hp hX
    (hs.mono fun _ h => (field_window h hf).2.2.2.1)
  obtain ⟨h₂,h₂eq⟩ := second_equality _ _ _ _ P B.damping B.spin hF hX
  refine ⟨(hV.const_mul _).congr' (hs.mono fun _ h => (window_data h hf).2.symm),h₂,h₁,?_,h₂eq⟩
  have hg : Tendsto (fun T => B.α * B.s / load B * avg T (residual B m c b)) l
      (𝓝 (v - floorSpeed B X P)) :=
    (hV.sub hfit).congr' (hs.mono fun _ h => window_gap h hf c b)
  rw [← sub_eq_zero]
  constructor
  · intro heq
    rw [heq] at hg
    simpa only [zero_div, mul_div_cancel_left₀ _ hk.ne'] using hg.div_const (B.α * B.s / load B)
  · intro hr
    exact tendsto_nhds_unique hg (by simpa only [mul_zero] using hr.const_mul (B.α * B.s / load B))

private theorem mean_cs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a p : ℝ → E} (ha : MemLp a 2 (times T)) (hp : MemLp p 2 (times T)) :
    avg T (fun t => ⟪a t,p t⟫)^2 ≤
      avg T (fun t => ‖a t‖^2) * avg T (fun t => ‖p t‖^2) := by
  have he {f g : ℝ → E} (hf : MemLp f 2 (times T)) (hg : MemLp g 2 (times T)) :
      ⟪hf.toLp f,hg.toLp g⟫ = ∫ t, ⟪f t,g t⟫ ∂times T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t h₁ h₂
    rw [h₁,h₂]
  have hcs := pair_cs (ha.toLp _) (hp.toLp _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,he ha hp,he ha ha,he hp hp] at hcs
  simp only [real_inner_self_eq_norm_sq] at hcs
  rw [avg,avg,avg,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

private theorem flux (hs : Strong B m T) :
    (2 * area L h * avg T (speed m))^2 ≤ area L h * avg T (width B m) * avg T (dissipation m) := by
  let S := slab hs.poisson
  let U := S.film.T
  let u := (path m).u
  let r := fun t => DMI.generator (U.core + u t)
  let a := fun t => Ferri.Bridge.act U (u t) (r t)
  have hc : AbsolutelyContinuousOnInterval (fun t => U.core + u t) 0 T :=
    (isometry_add_left U.core).lipschitzWith.comp_absolutelyContinuousOnInterval (strong hs).ac.value
  have hr : MemLp r 2 (Ferri.window T) := Ferri.Bridge.ac_mem
    ((DMI.generator (ν := Noether.Cylinder.sectionMeasure L h)).lipschitzWith.comp_absolutelyContinuousOnInterval hc)
  have ha : MemLp a 2 (times T) := Ferri.Bridge.act_mem U
    (Ferri.Bridge.ac_mem (strong hs).ac.value) hr
  have hpair : ∀ᵐ t ∂times T,
      ⟪a t,(path m).p t⟫ = 2 * area L h * speed m t ∧ ‖a t‖^2 = area L h * width B m t := by
    filter_upwards [(graph hs).layer U hs.positive] with t ht
    obtain ⟨_,hd⟩ := ht.time
    have hp := Noether.tangent_of_deriv hd.value ht.sphere
    have hu := ht.sphere.self_of_nhds
    let A := DMI.axis U hu
    have he : a t = A.axial := Pinned.action_eq U hu (r t)
    rw [he]
    refine ⟨(Pinned.speed_eq (m := path m) (t := t) S.background.positive U hu hp).symm,?_⟩
    rw [A.axial_norm,← A.width_formula (area L h) S.background.positive,A.width_integral]
    rfl
  have hv : avg T (fun t => ⟪a t,(path m).p t⟫) = 2 * area L h * avg T (speed m) :=
    (Ferri.avg_congr (hpair.mono fun _ ht => ht.1)).trans (Ferri.avg_mul _ (speed m))
  have hw : avg T (fun t => ‖a t‖^2) = area L h * avg T (width B m) :=
    (Ferri.avg_congr (hpair.mono fun _ ht => ht.2)).trans (Ferri.avg_mul _ (width B m))
  rw [← hv,← hw]
  exact mean_cs ha (strong hs).velocity

/-- On a periodic Film take nonzero current, zero applied field, β = 0, zero torque amplitude and no pinning.
Along one proper filter assume eventually Strong motion, energy change per unit time tending to zero
and finite limits of mean speed, stiffness, phase, dissipation and width. In the limit zero phase forces zero speed. -/
theorem adiabatic (hs : ∀ᶠ T in l, Strong B m T) (hu : B.u ≠ 0) (hz : B.H = 0)
    (hb : B.β = 0) (hd : B.d = 0) (hn : B.pin = 0)
    (he : Tendsto (changeRate B m) l (𝓝 0)) (hv : Tendsto (fun T => avg T (speed m)) l (𝓝 v))
    (hx : Tendsto (fun T => avg T (stiffness m)) l (𝓝 X))
    (hp : Tendsto (fun T => avg T (phase B m)) l (𝓝 P))
    (ht : Tendsto (fun T => avg T (dissipation m)) l (𝓝 D))
    (hw : Tendsto (fun T => avg T (width B m)) l (𝓝 W)) :
    B.u * P ≤ 0 ∧ |P| ≤ B.α / (1 + B.α^2) * |B.u| * X ∧
    B.α * D = -B.u * P ∧ (P = 0 ↔ D = 0) ∧ (D = 0 → v = 0) := by
  have hS : 0 < area L h := by
    rw [show area L h = L*h from Pinned.Periodic.Slab.area_eq B.thickness]
    exact mul_pos Fact.out B.thickness
  have hf : load B = 0 := by simp [load,hz]
  have hδ : Tendsto (fun T => changeRate B m T / B.s) l (𝓝 0) := by
    simpa only [zero_div] using he.div_const B.s
  have hpower : ∀ᶠ T in l, B.α * avg T (dissipation m) =
      -B.u * avg T (phase B m) - changeRate B m T / B.s := by
    filter_upwards [hs] with T h
    have hh := (free_balances h hd hn (by simp [hb])).2
    rw [hf,zero_mul] at hh
    apply mul_left_cancel₀ B.spin.ne'
    rw [mul_sub,mul_div_cancel₀ _ B.spin.ne']
    linarith only [hh]
  have hp' : B.α * D = -B.u * P := by
    have heq := tendsto_nhds_unique ((ht.const_mul B.α).congr' hpower)
      ((hp.const_mul (-B.u)).sub hδ)
    simpa only [sub_zero] using heq
  have hforce : ∀ᶠ T in l, ∃ C, B.s * avg T (phase B m) + B.α * B.s * C = 0 ∧
      C^2 + avg T (phase B m)^2 ≤ avg T (stiffness m) * avg T (dissipation m) := by
    filter_upwards [hs] with T h
    have hh := (free_balances h hd hn (by simp [hb])).1
    rw [hf] at hh
    exact ⟨_,hh,(strong h).solution.bessel (slab h.poisson).background⟩
  obtain ⟨hsg,hcap,hzero,hv0⟩ := adiabatic_limit B.damping B.spin hS hp hx ht hw hv hδ
    (hs.mono fun _ h => ((strong h).solution.mean_stiffness_pos (slab h.poisson).background).le)
    (hs.mono fun _ h => Ferri.avg_nonneg h.positive (fun _ => sq_nonneg _))
    (hpower.mono fun _ h => h.le) (hs.mono fun _ h => flux h) hforce
  refine ⟨hsg,hcap,hp',⟨hzero,?_⟩,hv0⟩
  intro hD
  rw [hD,mul_zero] at hp'
  exact (mul_eq_zero.mp hp'.symm).resolve_left (neg_ne_zero.mpr hu)

end MicromagneticDynamicsLaw.ResultsDriven

end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.ResultsMaxwell

open Real Set SchwartzMap
open scoped LineDeriv ContDiff Matrix

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev Space := Lp (α := R3) R3 2
def gradients : Submodule ℝ Space :=
  (Submodule.span ℝ {u : Space | ∃ g : R3 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    ∀ i, ∀ᵐ x, u x i = fderiv ℝ g x (EuclideanSpace.single i 1)}).topologicalClosure

instance : gradients.HasOrthogonalProjection := by unfold gradients; infer_instance

def rotate (f : Space) : Space :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  (e.symm.toLinearMap.comp ((crossProduct ![0,0,1]).comp e.toLinearMap)).toContinuousLinearMap.compLp f

/-- In full-space L² the shifted projection has norm ½. The torque bound is strict for nonzero transverse inputs. -/
theorem strict_full :
    ‖gradients.starProjection - (1/2 : ℝ) • ContinuousLinearMap.id ℝ Space‖ = 1 / 2 ∧
    ∀ f : Space, f ≠ 0 → (∀ᵐ x, f x 2 = 0) →
      |⟪rotate f, gradients.starProjection f⟫| < ‖f‖ ^ 2 / 2 := by
  have : Nontrivial Space := by
    obtain ⟨v,hv⟩ := exists_ne (0:R3)
    let b : ContDiffBump (0:R3) := ⟨1,2,by norm_num,by norm_num⟩
    let f (x : R3) := b x • v
    have hc : Continuous f := b.continuous.smul continuous_const
    have hm : MemLp f 2 := hc.memLp_of_hasCompactSupport (b.hasCompactSupport.smul_right)
    refine ⟨hm.toLp _,0,fun he => ?_⟩
    have ha := hm.coeFn_toLp
    rw [he] at ha
    have hz : f =ᵐ[volume] fun _ => (0:R3) := ha.symm.trans (Lp.coeFn_zero _ _ _)
    have eq := (hc.ae_eq_iff_eq (μ := volume) continuous_const).mp hz
    have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    exact hv (by simpa only [f,h0,one_smul] using congrFun eq 0)
  refine ⟨Projection.half_shift _, ?_⟩
  intro f hf hz
  have ht : FullSpace.normal.Tangent f := by
    filter_upwards [hz] with x hx
    change ⟪EuclideanSpace.single 2 (1:ℝ), f x⟫ = 0
    simp [EuclideanSpace.inner_single_left,hx]
  have hr : rotate f = FullSpace.normal.turn f := by
    apply Lp.ext
    let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
    let A := (e.symm.toLinearMap.comp ((crossProduct ![0,0,(1:ℝ)]).comp e.toLinearMap)).toContinuousLinearMap
    filter_upwards [A.coeFn_compLp f,FullSpace.normal.turn_ae f] with x ha hb
    change A.compLp f x = _
    rw [ha,hb]
    have he : WithLp.ofLp (FullSpace.normal.m x) = ![0,0,(1:ℝ)] := by
      ext i
      fin_cases i <;> simp [FullSpace.normal, FullSpace.e, EuclideanSpace.single]
    apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    change WithLp.ofLp (A (f x)) = WithLp.ofLp (J _ _)
    rw [J_apply, he]
    rfl
  rw [hr]
  exact FullSpace.strict_torque f ht hf

/-! A slab of thickness h in the uniform lateral mode. The x,z plane is
identified with ℂ. Fields have three complexified spin components. The real
pairing gives the physical torque per unit lateral length for μ₀ Mₛ² = 1.
The choices b = true and b = false mean perpendicular and in-plane easy axes. -/

abbrev C3 := EuclideanSpace ℂ (Fin 3)
abbrev Plane := Lp (α := ℂ) C3 2
abbrev Test := 𝓢(ℂ, ℂ)
def along (v : C3) (g : Test) :=
  g.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
def dxz (v w : C3) (g : Test) :=
  along v (∂_{(1 : ℂ)} g) + along w (∂_{Complex.I} g)
def xyz (x y z : ℝ) : C3 := !₂[(x : ℂ), (y : ℂ), (z : ℂ)]
def annihilates (op : Test → 𝓢(ℂ, C3)) (u : Plane) : Prop :=
  ∀ g, inner ℂ u ((op g).toLp 2) = 0

/-- Weak divergence and curl equations for the y-independent mode. -/
def Maxwell (u v : Plane) : Prop :=
  annihilates (dxz (xyz 1 0 0) (xyz 0 0 1)) (u - v) ∧
  annihilates (dxz (xyz 0 0 1) (-(xyz 1 0 0))) v ∧ annihilates (along (xyz 0 1 0)) v

def layer (h d : ℝ) (v : C3) (p : ℂ) :=
  let χ := (Icc 0 h).indicator (fun _ => (1:ℝ))
  ((((cosh (p.re/d))⁻¹ : ℝ) : ℂ) * (χ p.im : ℂ)) • v

def input (b : Bool) (φ : ℝ) :=
  if b then xyz (cos φ) (sin φ) 0 else xyz (cos φ) 0 (sin φ)
def generator (b : Bool) (φ : ℝ) :=
  if b then xyz (-sin φ) (cos φ) 0 else xyz (sin φ) 0 (-cos φ)

def Measurement (b : Bool) (φ h d r : ℝ) : Prop :=
  ∃ u j v : Plane, (⇑u =ᵐ[volume] layer h d (input b φ)) ∧
    (⇑j =ᵐ[volume] layer h d (generator b φ)) ∧ Maxwell u v ∧
    (∀ w, Maxwell u w → w = v) ∧ r = |⟪j,v⟫| / (h * (2*d))

/-- Take positive thicknesses h and widths d with h/d → ∞ for the perpendicular easy axis or h/d → 0⁺ for
the in-plane axis. The transverse sech component has a unique weak L² Maxwell field at each angle. At π/4 the ratio tends to ½. -/
theorem slab_sharp (b : Bool) (h d : ℕ → ℝ)
    (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 < d i)
    (hr : Tendsto (fun i => h i / d i) atTop (if b then atTop else 𝓝[>] 0)) :
    ∃ r : ℕ → ℝ → ℝ,
      (∀ i φ, Measurement b φ (h i) (d i) (r i φ) ∧ 0 ≤ r i φ ∧ r i φ ≤ 1/2) ∧
      Tendsto (fun i => r i (π/4)) atTop (𝓝 (1/2)) := by
  let G := if b then FilmSharp.Geometry.pma else FilmSharp.Geometry.inPlane
  let U (i : ℕ) (v : C3) := FilmSharp.field (h i) (Fourier.envelope_L1 (hd i))
    (Fourier.envelope_L2 (hd i)) v
  let r (i : ℕ) (φ : ℝ) :=
    |FilmSharp.ratio G (Fourier.envelope_L1 (hd i)) (Fourier.envelope_L2 (hd i)) φ (h i)|
  refine ⟨r, ?_, ?_⟩
  · intro i φ
    let u := U i (FilmSharp.transverse G φ)
    let j := U i (FilmSharp.rotation G φ)
    refine ⟨⟨u,j,FilmSharp.maxwell u,?_,?_,(FilmSharp.weakMaxwell_iff _ _).mpr rfl,
      fun w hw => (FilmSharp.weakMaxwell_iff u w).mp hw,?_⟩, abs_nonneg _, ?_⟩
    · have hu : ⇑u =ᵐ[volume] FilmSharp.layer (h i) (Fourier.envelope (d i))
          (FilmSharp.transverse G φ) := MemLp.coeFn_toLp _
      exact hu.trans (EventuallyEq.of_eq (by cases b <;> rfl))
    · have hj : ⇑j =ᵐ[volume] FilmSharp.layer (h i) (Fourier.envelope (d i))
          (FilmSharp.rotation G φ) := MemLp.coeFn_toLp _
      exact hj.trans (EventuallyEq.of_eq (by cases b <;> rfl))
    · unfold r FilmSharp.ratio
      rw [abs_div,FilmSharp.envelope_mass_eq (hd i),abs_of_pos (mul_pos (hh i) (mul_pos two_pos (hd i)))]
      rfl
    · have ht := FilmSharp.torque_bound G (Fourier.envelope_L1 (hd i)) (Fourier.envelope_L2 (hd i)) φ (hh i)
      have hm : 0 < FilmSharp.mass (Fourier.envelope (d i)) := by
        rw [FilmSharp.envelope_mass_eq (hd i)]
        exact mul_pos two_pos (hd i)
      unfold r FilmSharp.ratio
      rw [abs_div,abs_of_pos (mul_pos (hh i) hm),div_le_iff₀ (mul_pos (hh i) hm)]
      linarith
  · have he : Tendsto (fun i => h i / d i) atTop (FilmSharp.sharpEnd G) := by
      cases b <;> exact hr
    exact FilmSharp.wall_half G hd (.of_forall hh) he

end MicromagneticDynamicsLaw.ResultsMaxwell

end

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.ResultsSheets

open Real Set
open scoped ContDiff Matrix

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Point (L : ℝ) := ℝ × AddCircle L × ℝ
abbrev Chart := ℝ × ℝ × ℝ
def e := (EuclideanSpace.single 2 (1:ℝ) : V)

structure Profile where
  r : ℝ → V
  cont : Continuous r
  unit : ∀ x, ‖r x‖ = 1
  transverse : ∀ x, r x 0 = 0
  odd : ∀ x, r (-x) 2 = -r x 2
  scale : ℝ
  positive : 0 < scale
  left : ∀ x, x ≤ -scale → r x = e
  right : ∀ x, scale ≤ x → r x = -e
  reg : ContDiff ℝ 1 (fun x => r x 2)

def lift (L : ℝ) (p : Chart) : Point L := (p.1,p.2.1,p.2.2)
def axis (i : Fin 3) : Chart := ![(1,0,0),(0,1,0),(0,0,1)] i
variable {L : ℝ} [Fact (0 < L)]
abbrev crossSection (L : ℝ) [Fact (0 < L)] :=
  (volume : Measure (AddCircle L)).prod (volume : Measure ℝ)
abbrev ext (L : ℝ) [Fact (0 < L)] := (volume : Measure ℝ).prod (crossSection L)
abbrev inside (L h : ℝ) [Fact (0 < L)] := (volume : Measure ℝ).prod
  ((crossSection L).restrict (univ ×ˢ Ioo (-h/2) (h/2)))
abbrev above (L h : ℝ) [Fact (0 < L)] := (volume : Measure ℝ).prod
  ((volume : Measure (AddCircle L)).prod (volume.restrict (Ioi (h/2))))
def D (i : Fin 3) (g : Point L → ℝ) (p : Point L) :=
  deriv (fun t : ℝ => g (p + lift L (t • axis i))) 0
def Test (g : Point L → ℝ) := ContDiff ℝ ∞ (g ∘ lift L) ∧ HasCompactSupport g
def far (h M z : ℝ) := M • (Ioo (-h/2) (h/2)).indicator (fun _ => e) z

/-- A bounded normalized reference field on the whole cylinder.
Distributionally H = −M ∇U. The potential U satisfies the
scalar sheet Poisson equation for the normal magnetization. -/
structure Sheets (r : Profile) (h M : ℝ) (U : Point L → ℝ) (H : Point L → V) : Prop where
  potential : LocallyIntegrable U (ext L)
  measurable : AEStronglyMeasurable H (ext L)
  bounded : ∃ B : ℝ, ∀ᵐ p ∂ext L, ‖H p‖ ≤ B
  gradient : ∀ g, Test g → ∀ i : Fin 3,
    (∫ p, H p i * g p ∂ext L) = M * ∫ p, U p * D i g p ∂ext L
  laplace : ∀ g, Test g → (∫ p, U p * ∑ i, D i (D i g) p ∂ext L) =
    -(∫ p, (Ioo (-h/2) (h/2)).indicator (fun _ => r.r p.1 2) p.2.2 * D 2 g p ∂ext L)
  left : ∀ᵐ s ∂crossSection L, Tendsto (fun x => H (x,s)) atBot (𝓝 (-far h M s.2))
  right : ∀ᵐ s ∂crossSection L, Tendsto (fun x => H (x,s)) atTop (𝓝 (far h M s.2))

variable {r : Profile} {M : ℝ}

/-- Take positive period, thickness and magnetization and a continuous transverse unit Profile with odd C²
normal component and constant opposite polar tails. A bounded normalized Sheets field exists and is unique a.e. -/
theorem interior_exterior {h : ℝ} (hh : 0 < h) (hM : 0 < M)
    (hc : ContDiff ℝ 2 (fun x => r.r x 2)) :
    ∃ (U : Point L → ℝ) (H : Point L → V), Sheets r h M U H ∧
    (∀ V' H', Sheets r h M V' H' → H =ᵐ[ext L] H') ∧
    MemLp (fun p => H p 0) 2 (inside L h) ∧
    (∫ p, ‖H p 0‖ ^ 2 ∂inside L h) ≤
      M ^ 2 * (h/2)^2 * ∫ p, ‖deriv (fun x => r.r x 2) p.1‖ ^ 2 ∂inside L h ∧
    (∀ᵐ p ∂ext L, H p 1 = 0) ∧
    (∀ᵐ p ∂ext L, H (-p.1,p.2) 2 = -H p 2) ∧
    ¬ MemLp (fun p => H p 0) 2 (above L h) := by
  let m : Fourier.Periodic.Magnet :=
    ⟨r.r,r.cont,r.unit,r.transverse,r.odd,r.scale,r.positive,r.left,r.right,r.reg⟩
  have pack {h : ℝ} {U : Point L → ℝ} {H : Point L → V} (s : Sheets r h M U H) :
      Fourier.Periodic.NormalizedPoisson m h M U H :=
    ⟨s.potential,s.measurable,s.bounded,
      fun g i => s.gradient g.val ⟨g.smooth,g.compact⟩ i,
      fun g => s.laplace g.val ⟨g.smooth,g.compact⟩,s.left,s.right⟩
  have sol := m.poisson L hh M hc
  let gTest (g : Point L → ℝ) (h : Test g) : Fourier.Periodic.Test L :=
    ⟨g,h.1,h.2,fun _ _ => trivial⟩
  refine ⟨_,_,⟨sol.integrable,sol.measurable,sol.bounded,
    fun g hg i => sol.gradient (gTest g hg) i, fun g hg => sol.equation (gTest g hg),
    sol.left,sol.right⟩,?_⟩
  obtain ⟨hi,hb,hy,hz,_,he,_⟩ := sol.physical_estimates hh hM
  exact ⟨fun _ _ hs => sol.unique (pack hs),hi,hb,hy,hz,he⟩

abbrev Ext (L : ℝ) [Fact (0 < L)] := Lp V 2 (ext L)
def gradientSpace (L : ℝ) [Fact (0 < L)] : Submodule ℝ (Ext L) :=
  (Submodule.span ℝ {w : Ext L | ∃ g : Point L → ℝ, Test g ∧
    ∀ᵐ p ∂ext L, w p = WithLp.toLp 2 (fun i => D i g p)}).topologicalClosure
def excess (r : Profile) (h d : ℝ) (p : Point L) : V :=
  !₂[0,0,(-tanh (p.1/d) - r.r p.1 2) * (Ioo (-(h/2)) (h/2)).indicator (fun _ => (1:ℝ)) p.2.2]
def twist (d δ z x : ℝ) : ℂ :=
  ↑((cosh (z/δ))⁻¹ * (cosh (x/d))⁻¹) +
    ↑(tanh (z/δ) * (cosh (x/d))⁻¹) * Complex.I
def torqueRatio (H : Point L → V) (w : Ext L) (M C h d δ : ℝ) :=
  let v (p : Point L) : ℂ := ⟨-H p 0 / M + w p 0, -H p 1 / M + w p 1⟩
  (C * ∫ p, ⟪Complex.I * twist d δ p.2.2 p.1, v p⟫ ∂inside L h) /
    (C * ∫ p, 1 - (-tanh (p.1/d)) ^ 2 ∂inside L h)

/-- Take L, C, M > 0 and positive thicknesses h and widths d with normalized Sheets solutions for one Profile.
For the −tanh wall with the sech and tanh twist, the torque ratio tends to log 2 as δ → 0⁺ first, then h/d → ∞. -/
theorem twisted_slab {C : ℝ} (hC : 0 < C) (hM : 0 < M)
    {h d : ℕ → ℝ} {U : ℕ → Point L → ℝ} {H : ℕ → Point L → V}
    (s : ∀ i, Sheets r (h i) M (U i) (H i))
    (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 < d i)
    (hr : Tendsto (fun i => h i / d i) atTop atTop) :
    ∃ (f w : ℕ → Ext L) (b : ℕ → ℝ),
      (∀ i, (⇑(f i) =ᵐ[ext L] excess r (h i) (d i)) ∧
        w i ∈ gradientSpace L ∧ (∀ v ∈ gradientSpace L, ⟪f i - w i,v⟫ = 0) ∧
        (0 < C * ∫ p, 1 - (-tanh (p.1 / d i)) ^ 2 ∂inside L (h i)) ∧
        Tendsto (torqueRatio (H i) (w i) M C (h i) (d i)) (𝓝[>] 0) (𝓝 (b i))) ∧
      Tendsto b atTop (𝓝 (log 2)) ∧ 1/2 < log 2 := by
  let m : Fourier.Periodic.Magnet :=
    ⟨r.r,r.cont,r.unit,r.transverse,r.odd,r.scale,r.positive,r.left,r.right,r.reg⟩
  have pack {h : ℝ} {U : Point L → ℝ} {H : Point L → V} (s : Sheets r h M U H) :
      Fourier.Periodic.NormalizedPoisson m h M U H :=
    ⟨s.potential,s.measurable,s.bounded,
      fun g i => s.gradient g.val ⟨g.smooth,g.compact⟩ i,
      fun g => s.laplace g.val ⟨g.smooth,g.compact⟩,s.left,s.right⟩
  let A := fun i => Fourier.Periodic.fromPoisson (pack (s i)) (hh i) hM
  let f := fun i => Fourier.Periodic.projectedNormal (A i) (hd i)
  let W := Fourier.Periodic.gradients L
  have hw : W = gradientSpace L := by
    unfold W Fourier.Periodic.gradients gradientSpace
    rw [Fourier.Periodic.generators_eq]
    congr 2
    ext w
    constructor
    · rintro ⟨g,hg,hc,he⟩
      exact ⟨g,⟨hg,hc⟩,he⟩
    · rintro ⟨g,⟨hg,hc⟩,he⟩
      exact ⟨g,hg,hc,he⟩
  let w := fun i => W.starProjection (f i)
  refine ⟨f,w,fun i => Fourier.scaledRatio (h i / d i),?_,
    Fourier.scaledRatio_limit.comp hr,Fourier.half_lt_log_two⟩
  intro i
  rw [← hw]
  refine ⟨Fourier.Periodic.vertical_ae L (h i) ((A i).contrast (hd i)).l2,
    W.starProjection_apply_mem _, fun v hv => Submodule.starProjection_inner_eq_zero _ v hv,?_,?_⟩
  · have he := Fourier.Periodic.cycle_inside L (h i)
    have hp := Fourier.ratio_denominator_pos (ν := (volume : Measure (AddCircle L))) hC (hh i) (hd i)
    rw [← he.integral_comp' (fun q => 1 - Fourier.normal (d i) q.2.2 ^ 2)] at hp
    exact hp
  · have ht := Fourier.ratio_twist_limit (volume : Measure (AddCircle L)) hC (hh i) (hd i)
    refine ht.congr' (.of_forall fun δ => ?_)
    rw [← (A i).ratio_eq (Fourier.Periodic.liouville L) (hh i) C (hd i) δ]
    exact Fourier.Periodic.measured_ratio (A i) C (hd i) δ

abbrev SpinField (L h : ℝ) [Fact (0 < L)] := Lp V 2 (inside L h)

def Projected {h : ℝ} (u : SpinField L h) (w : Ext L) :=
  ∃ f : Ext L, (⇑f =ᵐ[ext L] (univ ×ˢ (univ ×ˢ Ioo (-h/2) (h/2))).indicator u) ∧
    w ∈ gradientSpace L ∧ ∀ v ∈ gradientSpace L, ⟪f - w,v⟫ = 0

def energy {h : ℝ} (H : Point L → V) (μ₀ M : ℝ) (u : SpinField L h) (w : Ext L) :=
  μ₀ * M^2 / 2 * ‖w‖^2 - μ₀ * M * ∫ p, ⟪H p, u p⟫ ∂inside L h

/-- For positive period and thickness take a bounded normalized Sheets solution for a Profile and an L¹ ∩ L²
perturbation. Every longitudinal shift preserves excess stray energy about the same reference. -/
theorem shift_invariance {h : ℝ} {U : Point L → ℝ} {H : Point L → V}
    (hh : 0 < h) (s : Sheets r h M U H) (μ₀ : ℝ) (u : SpinField L h)
    (hu : Integrable u (inside L h)) :
    ∃ w : Ext L, Projected u w ∧ Integrable (fun p => ⟪H p,u p⟫) (inside L h) ∧
      ∀ t : ℝ, ∃ v : SpinField L h, ∃ z : Ext L, Integrable v (inside L h) ∧
        (∀ᵐ p ∂inside L h, r.r p.1 + v p = r.r (p.1 + t) + u (p.1 + t, p.2)) ∧
        Projected v z ∧ Integrable (fun p => ⟪H p,v p⟫) (inside L h) ∧
        energy H μ₀ M v z = energy H μ₀ M u w := by
  let m : Fourier.Periodic.Magnet :=
    ⟨r.r,r.cont,r.unit,r.transverse,r.odd,r.scale,r.positive,r.left,r.right,r.reg⟩
  have pack {h : ℝ} {U : Point L → ℝ} {H : Point L → V} (s : Sheets r h M U H) :
      Fourier.Periodic.NormalizedPoisson m h M U H :=
    ⟨s.potential,s.measurable,s.bounded,
      fun g i => s.gradient g.val ⟨g.smooth,g.compact⟩ i,
      fun g => s.laplace g.val ⟨g.smooth,g.compact⟩,s.left,s.right⟩
  let B := Noether.Cylinder.slab L h
  let R := ((pack s).profile hh).reference
  let X := Noether.TestFamily.exterior L
  let A := X.exterior B
  have hw : Fourier.Periodic.gradients L = gradientSpace L := by
    unfold Fourier.Periodic.gradients gradientSpace
    rw [Fourier.Periodic.generators_eq]
    congr 2
    ext w
    constructor
    · rintro ⟨g,hg,hc,he⟩
      exact ⟨g,⟨hg,hc⟩,he⟩
    · rintro ⟨g,⟨hg,hc⟩,he⟩
      exact ⟨g,hg,hc,he⟩
  have hp (v : SpinField L h) : Projected v (A.P v) := by
    refine ⟨B.Z v,B.extend_ae v,?_⟩
    rw [← hw]
    exact ⟨(Fourier.Periodic.gradients L).starProjection_apply_mem _,
      fun w h => Submodule.starProjection_inner_eq_zero _ w h⟩
  have hc : A.Covariant R M := X.covariant_of_poisson B R M ((pack s).poisson_difference hh)
  refine ⟨A.P u,hp u,R.pair_int hu,fun t => ?_⟩
  let v := R.move t u
  have hi := R.move_int t hu
  exact ⟨v,A.P v,hi,R.move_ae t u,hp v,R.pair_int hi,A.stray_invariant R M hc μ₀ t u hu⟩

end MicromagneticDynamicsLaw.ResultsSheets

end

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.ResultsSwitch
open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace Matrix ContDiff

/-! Theorem 1.4. Time is in [0,T]. Write γ = γₑ, s = Mₛ/γₑ, B = μ₀ Hₐ
and h = μ₀ γₑ times the internal field. Spatial L² fields are taken modulo volume-null sets. -/

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Spin (Ω : Set X) := Lp X 2 (volume.restrict Ω)
abbrev times (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)
def z : X := !₂[0, 0, 1]
def cross (u v : X) : X := WithLp.toLp 2 (crossProduct u v)

variable {Ω : Set X} {T α γ s : ℝ} {m p h B : ℝ → Spin Ω}

def meanZ (u : Spin Ω) : ℝ := (∫ x in Ω, u x 2) / volume.real Ω
def azimuth (u f : Spin Ω) : ℝ := ∫ x in Ω, ⟪f x, cross z (u x)⟫
def impulse (B : ℝ → Spin Ω) (T : ℝ) : ℝ :=
  √((∫ t in Ioc 0 T, ∫ x in Ω, ‖B t x‖ ^ 2) / (volume.real Ω * T)) * T

def SphereMotion (m p : ℝ → Spin Ω) (T : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval m 0 T ∧ (∀ᵐ t ∂times T, HasDerivAt m (p t) t) ∧
  MemLp p 2 (times T) ∧ ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict Ω, ‖m t x‖ = 1

def FieldOnly (m p h B : ℝ → Spin Ω) (T α γ : ℝ) : Prop :=
  SphereMotion m p T ∧ MemLp B 2 (times T) ∧
  ∀ᵐ t ∂times T, ∀ᵐ x ∂volume.restrict Ω,
    p t x = -cross (m t x) (h t x + γ • B t x) + α • cross (m t x) (p t x)

private lemma path {E : ℝ → ℝ} (ht : 0 < T) (hm : SphereMotion m p T) :
    Switching.SpherePath (μ := volume.restrict Ω) ⟨m, p, h, B, E⟩ T :=
  ⟨ht, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩

private lemma azimuth_eq [IsFiniteMeasure (volume.restrict Ω)] (u f : Spin Ω) :
    azimuth u f = ⟪f, Switching.eta Switching.axis_unit u⟫ := by
  rw [azimuth, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Switching.eta_ae Switching.axis_unit u] with x hx
  rw [hx]
  rfl

private lemma mean_eq [IsFiniteMeasure (volume.restrict Ω)] (u : Spin Ω) :
    Switching.mean Switching.axis u = meanZ u := by
  rw [Switching.mean_axis, Switching.V_restrict]
  rfl

/-- On a Lebesgue measurable magnet of positive finite volume assume T > 0, α, s ≥ 0 and SphereMotion,
an absolutely continuous unit-spin path in L² with square-integrable velocity. -/
theorem dissipation_on_magnet (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T)
    (ha : 0 ≤ α) (hs : 0 ≤ s) (hm : SphereMotion m p T) :
    let d := fun x => arccos ⟪m 0 x, m T x⟫
    α * s * volume.real Ω * ((∫ x in Ω, d x) / volume.real Ω) ^ 2 ≤
      α * s * (∫ x in Ω, d x ^ 2) ∧
    α * s * (∫ x in Ω, d x ^ 2) ≤ α * s * (∫ t in Ioc 0 T, ∫ x in Ω, ‖p t x‖ ^ 2) * T := by
  let _ := Ellipsoid.finite_volume hv
  have hp : Switching.SpherePath (μ := volume.restrict Ω) ⟨m,p,0,0,0⟩ T :=
    path (h := 0) (B := 0) (E := 0) ht hm
  have hd := Switching.dissipation_on_magnet (Ω := Ω) (v := ⟨m,p,0,0,0⟩) hp hv ha hs
  simpa only using! hd

private lemma force [IsFiniteMeasure (volume.restrict Ω)] (ht : 0 < T)
    (heq : FieldOnly m p h B T α γ) :
    ∀ᵐ t ∂times T, Switching.LLG α γ (m t) (p t)
      (Switching.Motion.projected (μ := volume.restrict Ω) ⟨m,p,h,B,0⟩ |>.h t) (B t) := by
  let u : Switching.Motion (volume.restrict Ω) := ⟨m,p,h,B,0⟩
  have hp : Switching.SpherePath u T := path (h := h) (B := B) (E := 0) ht heq.1
  filter_upwards [hp.tangent, heq.2.2, ae_restrict_mem (μ := volume) measurableSet_Ioc]
    with t htan he ht'
  have hu := hp.unit t (Ioc_subset_Icc_self ht')
  change Switching.LLG α γ (u.m t) (u.p t) (u.projected.h t) (u.B t)
  rw [Switching.projected_eq hu]
  apply Switching.LLG.of_ae hu htan
  filter_upwards [he, hu, htan, Switching.project_ae hu (u.h t)] with x hf hm hpx hx
  rw [hx]
  exact Switching.force_of_gilbert hm hpx hf

/-- Take T, α, s > 0 and FieldOnly Gilbert motion on a Lebesgue measurable magnet of positive finite volume.
This includes SphereMotion, L² drive and spatial L² internal field. At almost every time the axial mean
has a derivative and, if the mean is nonpolar, the escape bound holds. -/
theorem escape (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α)
    (hs : 0 < s) (heq : FieldOnly m p h B T α γ) :
    let M := fun t => meanZ (m t)
    ∀ᵐ t ∂times T, HasDerivAt M (meanZ (p t)) t ∧ (|M t| < 1 →
      let V := volume.real Ω
      let w := 1 - M t ^ 2
      let τ := -s * azimuth (m t) (h t) - s * γ * azimuth (m t) (B t)
      V * deriv M t ^ 2 / w + 1 / α ^ 2 * ((V * deriv M t - τ / s) ^ 2 / (V * w)) ≤
        ∫ x in Ω, ‖p t x‖ ^ 2) := by
  let _ := Ellipsoid.finite_volume hv
  have hv' : 0 < Switching.V (volume.restrict Ω) := by rwa [Switching.V_restrict]
  let u : Switching.Motion (volume.restrict Ω) := ⟨m,p,h,B,0⟩
  filter_upwards [force ht heq, heq.1.2.1] with t hf hd
  have hm : HasDerivAt (fun r => meanZ (m r)) (meanZ (p t)) t := by
    simpa only [mean_eq] using Switching.mean_deriv hd Switching.axis
  refine ⟨hm, fun hi => ?_⟩
  change Switching.LLG α γ (m t) (p t) (u.projected.h t) (B t) at hf
  have hu : Switching.UnitField (u.m t) := hf.unit
  have e := hf.escape Switching.axis_unit hv' ha hs (by rwa [mean_eq])
  rw [Switching.projected_eq hu, Switching.torque,
    Switching.project_inner hu _ (Switching.eta_tangent Switching.axis_unit (u.m t))] at e
  simpa only [hm.deriv, azimuth_eq, Switching.V_restrict, mean_eq, Switching.norm_sq_integral, u]
    using! e

/-- Take T, α, γ, s > 0 and FieldOnly Gilbert motion on a Lebesgue measurable magnet of positive finite volume.
Assume absolutely continuous internal energy with its chain rule a.e. and nonnegative net change. Zero net internal
axial torque a.e. gives the vector bound and, for uniform axial drive, the RMS bound, strict for Δ > 0. -/
theorem switching_on_magnet {E : ℝ → ℝ} (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T)
    (ha : 0 < α) (hg : 0 < γ) (hs : 0 < s) (heq : FieldOnly m p h B T α γ)
    (hE : AbsolutelyContinuousOnInterval E 0 T)
    (hc : ∀ᵐ t ∂times T, HasDerivAt E (s * (-⟪h t, p t⟫)) t) (he : E 0 ≤ E T) :
    let M := fun t => meanZ (m t)
    let Δ := |arccos (M T) - arccos (M 0)|
    let τ := fun t => -s * azimuth (m t) (h t)
    let I := impulse B T
    let K := (1 + α ^ 2) / (α * γ)
    α / γ * Δ ≤ I ∧
    α / γ * ((∫ x in Ω, arccos ⟪m 0 x, m T x⟫) / volume.real Ω) ≤ I ∧
    (I < √(1 + α ^ 2) / γ * Δ → 0 < times T {t | τ t ≠ 0}) ∧
    ((∀ᵐ t ∂times T, τ t = 0) →
      √(1 + α ^ 2) / γ * Δ ≤ I ∧
      ∀ A : ℝ → ℝ, (∀ᵐ t ∂times T, ∀ᵐ x ∂volume.restrict Ω, B t x = A t • z) →
        let W := ∫ t in Ioc 0 T, A t ^ 2 * (1 - M t ^ 2)
        let P := ∫ t in Ioc 0 T, A t ^ 2
        K ^ 2 * (Δ ^ 2 / T) ≤ W ∧ W ≤ P ∧ K * Δ ≤ √(P / T) * T ∧
        (0 < Δ → W < P ∧ K * Δ < √(P / T) * T)) := by
  let _ := Ellipsoid.finite_volume hv
  let u : Switching.Motion (volume.restrict Ω) := ⟨m,p,h,B,E⟩
  have hp : Switching.SpherePath u T := path (h := h) (B := B) (E := E) ht heq.1
  have hv' : 0 < Switching.V (volume.restrict Ω) := by rwa [Switching.V_restrict]
  have sol := hp.strong_of_gilbert hv' ha hg hs heq.2.1 heq.2.2 hE hc
  have limits := Switching.switching_on_magnet (Ω := Ω) (v := u.projected) sol he
  have symm (hτ : ∀ᵐ t ∂times T, -s * azimuth (m t) (h t) = 0) :
      u.projected.Symmetric Switching.axis_unit T := by
    filter_upwards [hτ, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hzero ht'
    have hu := hp.unit t (Ioc_subset_Icc_self ht')
    change ⟪u.projected.h t, Switching.eta Switching.axis_unit (u.m t)⟫ = 0
    rw [Switching.projected_eq hu,
      Switching.project_inner hu _ (Switching.eta_tangent Switching.axis_unit _)]
    rw [azimuth_eq] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hs.ne')
  refine ⟨limits.1, limits.2.1, ?_, fun hτ => ?_⟩
  · intro hcost
    by_contra! hle
    have hτ := ae_iff.mpr (nonpos_iff_eq_zero.mp hle)
    exact (not_lt_of_ge (limits.2.2 (symm hτ)).1) hcost
  · have hi := symm hτ
    obtain ⟨hvec,hax⟩ := limits.2.2 hi
    refine ⟨hvec, fun A hb => ?_⟩
    have hz : u.projected.Axial Switching.axis A T := by
      filter_upwards [hb] with t ht'
      apply Lp.ext
      filter_upwards [ht', Switching.uniform_ae (μ := volume.restrict Ω) (A t • z)]
        with x hx hx'
      exact hx.trans hx'.symm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hax A hz
    refine ⟨h₁,h₂,h₃, fun hd => ⟨?_, h₄ hd⟩⟩
    have hd' : 0 < u.projected.delta Switching.axis T := by
      simpa only [Switching.Motion.delta, Switching.Motion.M, mean_eq] using! hd
    simpa only [Switching.weighted, Switching.Motion.weight, Switching.Motion.M, mean_eq,
      Switching.pulse] using! sol.weighted_lt Switching.axis_unit hi he hz
        (sol.angular Switching.axis_unit) hd'

section Uniform
variable [IsFiniteMeasure (volume.restrict Ω)]

def uniform (Ω : Set X) [IsFiniteMeasure (volume.restrict Ω)] (v : ℝ → X) (t : ℝ) : Spin Ω :=
  Lp.const 2 (volume.restrict Ω) (v t)
def axial (Ω : Set X) [IsFiniteMeasure (volume.restrict Ω)] (A : ℝ → ℝ) : ℝ → Spin Ω :=
  uniform Ω (fun t => A t • z)

private lemma raw_eq {u v b : X} (hu : ‖u‖ = 1) (hv : ⟪v,u⟫ = 0)
    (he : γ • Switching.perp u b = Switching.cross u v + α • v) :
    v = -cross u (γ • b) + α • cross u v := by
  have hf : γ • (b - ⟪b,u⟫ • u) = J u v + α • v := he
  have h := congrArg (J u) hf
  rw [map_smul, map_sub, map_smul, Ellipsoid.cross_self_vec, smul_zero, sub_zero,
    map_add, J_sq_tangent u v hu (by rwa [real_inner_comm]), map_smul] at h
  change v = -J u (γ • b) + α • J u v
  rw [map_smul, h]
  abel

private lemma from_free {u : Switching.Motion (volume.restrict Ω)}
    (sol : Switching.Strong u T α γ s) (hf : u.Free T) :
    FieldOnly u.m u.p 0 u.B T α γ := by
  refine ⟨⟨sol.path, sol.velocity, sol.velocity_sq, sol.unit_all⟩, sol.field_sq, ?_⟩
  filter_upwards [sol.equation, hf] with t he h0
  rw [h0] at he
  have eqn := he.force
  rw [sub_zero] at eqn
  filter_upwards [he.unit, he.tangent, Switching.J_ae he.unit (u.p t),
    Switching.project_ae he.unit (u.B t), Lp.coeFn_smul γ (Switching.project he.unit (u.B t)),
    Lp.coeFn_smul α (u.p t), Lp.coeFn_add (Switching.J he.unit (u.p t)) (α • u.p t),
    Lp.coeFn_zero X 2 (volume.restrict Ω)] with x hm hp hj hb hg ha hs' hz
  have hx := congrArg (fun f : Spin Ω => f x) eqn
  simp only [hg, hs', Pi.add_apply, ha, Pi.smul_apply, hj, hb] at hx
  simp only [Pi.zero_apply, hz, zero_add]
  exact raw_eq hm hp hx

private lemma to_free (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    (he : FieldOnly m p 0 B T α γ) :
    let u : Switching.Motion (volume.restrict Ω) := ⟨m,p,0,B,0⟩
    Switching.Strong u.projected T α γ 1 ∧ u.projected.Free T := by
  let u : Switching.Motion (volume.restrict Ω) := ⟨m,p,0,B,0⟩
  have hp : Switching.SpherePath u T := path (h := 0) (B := B) (E := 0) ht he.1
  have hv' : 0 < Switching.V (volume.restrict Ω) := by rwa [Switching.V_restrict]
  refine ⟨hp.strong_of_gilbert hv' ha hg zero_lt_one he.2.1 he.2.2 ?_ ?_, ?_⟩
  · exact (contDiffOn_const (c := (0 : ℝ))).absolutelyContinuousOnInterval
  · filter_upwards with t
    change HasDerivAt (fun _ => (0 : ℝ)) (1 * (-⟪(0 : Spin Ω), p t⟫)) t
    rw [inner_zero_left, neg_zero, mul_zero]
    exact hasDerivAt_const _ _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht'
    have hu := hp.unit t (Ioc_subset_Icc_self ht')
    change u.projected.h t = 0
    rw [Switching.projected_eq hu]
    change Switching.project hu 0 = 0
    apply Lp.ext
    filter_upwards [Switching.project_ae hu 0, Lp.coeFn_zero X 2 (volume.restrict Ω)] with x h₁ h₂
    rw [h₁, h₂]
    simp [Switching.perp]

/-- Take T, α, γ > 0 on a Lebesgue measurable magnet of positive finite volume. In FieldOnly Gilbert motion
with zero internal field and a uniform axial L² drive, an initially polar mean stays fixed on [0,T]. -/
theorem pole_fixed {A : ℝ → ℝ} (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    (he : FieldOnly m p 0 (axial Ω A) T α γ) (hp : |meanZ (m 0)| = 1) :
    ∀ t ∈ Icc 0 T, meanZ (m t) = meanZ (m 0) := by
  obtain ⟨sol,hf⟩ := to_free hv ht ha hg he
  have eqn := sol.pole_fixed Switching.axis_unit hf (A := A)
    (Eventually.of_forall fun _ => rfl) (by simpa only [Switching.Motion.M, mean_eq] using! hp)
  simpa only [Switching.Motion.M, mean_eq] using! eqn

/-- Take T, α, γ > 0 and 0 < a < π/2 on a Lebesgue measurable magnet of positive finite volume. Minimize impulse
over FieldOnly paths with zero internal field, uniform axial L² drive and end means cos a and cos(π−a). -/
theorem axial_minimum (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    {a : ℝ} (h₀ : a ∈ Ioo 0 (π/2)) :
    let C := fun r => (1 + α ^ 2) / (α * γ) * (2 * log (cot (r/2)))
    IsLeast {c : ℝ | ∃ m p A, FieldOnly m p 0 (axial Ω A) T α γ ∧ meanZ (m 0) = cos a ∧
      meanZ (m T) = cos (π-a) ∧ c = √((∫ t in Ioc 0 T, A t ^ 2) / T) * T} (C a) ∧
    Tendsto C (𝓝[>] 0) atTop := by
  have hv' : 0 < Switching.V (volume.restrict Ω) := by rwa [Switching.V_restrict]
  have hmin := Switching.ConstantPulse.minimum hv' ht ha hg zero_lt_one h₀
  refine ⟨⟨?_, ?_⟩, Switching.ConstantPulse.divergence ha hg⟩
  · obtain ⟨u,A,sol,hf,hb,h₁,h₂,hc⟩ := hmin.1
    have hfield := from_free sol hf
    have he : u.B =ᵐ[times T] axial Ω A := hb
    refine ⟨u.m,u.p,A,⟨hfield.1, (memLp_congr_ae he).mp hfield.2.1, ?_⟩, ?_, ?_, hc⟩
    · filter_upwards [hfield.2.2, he] with t ht' he'
      rw [← he']
      exact ht'
    · simpa only [Switching.Motion.M, mean_eq] using h₁
    · simpa only [Switching.Motion.M, mean_eq] using h₂
  · rintro c ⟨v,q,A,he,h₁,h₂,hc⟩
    obtain ⟨sol,hf⟩ := to_free hv ht ha hg he
    refine hmin.2 ⟨_, A, sol, hf, Eventually.of_forall (fun _ => rfl), ?_, ?_, hc⟩
    · simpa only [Switching.Motion.M, mean_eq] using! h₁
    · simpa only [Switching.Motion.M, mean_eq] using! h₂

/-- Take T, α, γ > 0 and polar angles 0 < a,b < π on a Lebesgue measurable magnet of positive finite volume.
The uniform spiral fixes the azimuths and attains the weighted axial bound with zero internal field. -/
theorem axial_attainment (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    {a b : ℝ} (h₀ : a ∈ Ioo 0 π) (h₁ : b ∈ Ioo 0 π) :
    let θ := fun t => a + (b-a)/T * t
    let φ := fun t => (log (1 + cos (θ t)) - log (1 - cos (θ t))) / (2 * α)
    let u := uniform Ω fun t => !₂[sin (θ t) * cos (φ t), sin (θ t) * sin (φ t), cos (θ t)]
    let K := (1 + α ^ 2) / (α * γ)
    let A := fun t => -K * ((b-a)/T) / sin (θ t)
    (∃ p, FieldOnly u p 0 (axial Ω A) T α γ) ∧ (∀ t, meanZ (u t) = cos (θ t)) ∧
      (∫ t in Ioc 0 T, A t ^ 2 * (1 - meanZ (u t) ^ 2)) = K ^ 2 * ((b-a) ^ 2 / T) := by
  have hv' : 0 < Switching.V (volume.restrict Ω) := by rwa [Switching.V_restrict]
  obtain ⟨sol,_,_,_,_,hΔ,hw⟩ := Switching.Spiral.attainment hv' ht ha hg zero_lt_one h₀ h₁
  have hf := from_free sol (Eventually.of_forall fun _ => rfl)
  refine ⟨⟨_, hf⟩, ?_, ?_⟩
  · intro t
    have hM := Switching.Spiral.mean_curve hv' (Switching.Spiral.angle a b T)
      (fun _ => (b-a)/T) α γ t
    simpa only [Switching.Motion.M, mean_eq] using! hM
  · rw [hΔ, sq_abs] at hw
    simpa only [Switching.weighted, Switching.Motion.weight, Switching.Motion.M, mean_eq] using! hw

/-- Take T, α, γ, s > 0 and σ = ±1 on a Lebesgue measurable magnet of positive finite volume. The uniform
meridian reversal at constant speed uses the specified transverse pulse and zero internal field. -/
theorem vector_attainment (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    (hs : 0 < s) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    let k := π/T
    let v := fun t => (!₂[0, sin (k*t), -σ * cos (k*t)] : X)
    let b := fun t => (!₂[σ*k/γ, α*k*cos (k*t)/γ, α*σ*k*sin (k*t)/γ] : X)
    let u := uniform Ω v
    let d := fun x => arccos ⟪u 0 x, u T x⟫
    (∀ t, ⟪b t, v t⟫ = 0 ∧ ‖b t‖ ^ 2 = (1 + α ^ 2) * k ^ 2 / γ ^ 2) ∧
    |arccos (meanZ (u T)) - arccos (meanZ (u 0))| = π ∧
    impulse (uniform Ω b) T = √(1 + α ^ 2) / γ * π ∧
    (∫ x in Ω, d x) / volume.real Ω = π ∧ (∫ x in Ω, d x ^ 2) = volume.real Ω * π ^ 2 ∧
    ∃ p, FieldOnly u p 0 (uniform Ω b) T α γ ∧
      α * s * (∫ t in Ioc 0 T, ∫ x in Ω, ‖p t x‖ ^ 2) * T = α * s * volume.real Ω * π ^ 2 := by
  have hv' : 0 < Switching.V (volume.restrict Ω) := by rwa [Switching.V_restrict]
  obtain ⟨sol,_,_,_,hΔ,hI⟩ := Switching.Meridian.attainment hv' ht ha hg hs hσ
  obtain ⟨hd,hd₂,hp⟩ := Switching.Meridian.dissipation_attainment hv' ht hσ α γ s
  have hf := from_free sol (Eventually.of_forall fun _ => rfl)
  refine ⟨fun t => ⟨Switching.Meridian.transverse hσ (π/T) α γ t,
    Switching.Meridian.drive_sq hσ (π/T) α γ t⟩, ?_, ?_, ?_, ?_, ⟨_, hf, ?_⟩⟩
  · simpa only [Switching.Motion.delta, Switching.Motion.M, mean_eq] using! hΔ
  · rw [hΔ] at hI
    simpa only [impulse, Switching.Motion.rms_integral, Switching.V_restrict] using! hI
  · simpa only [Switching.meanDistance, Switching.distance, Switching.V_restrict] using! hd
  · simpa only [Switching.distance, Switching.V_restrict] using! hd₂
  · simpa only [Switching.Motion.dissipation, Switching.action_integral, Switching.V_restrict] using! hp

end Uniform

end MicromagneticDynamicsLaw.ResultsSwitch

end

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.ResultsPlane
open MeasureTheory Set Real Filter Topology Matrix
open scoped RealInnerProductSpace ComplexOrder

/-! Theorem 1.3. Coordinates are (t,z,x,y). The thickness faces are included.
The estimates hold for real charge and require no degree quantization. -/

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane
abbrev Event := ℝ × Space
def T : Event := (1, 0)
def X : Event := (0, 0, 1, 0)
def Y : Event := (0, 0, 0, 1)
def J (a b : V) : V := WithLp.toLp 2 (crossProduct a b)
def layer (h : ℝ) := Icc (-(h/2)) (h/2)
def slab (h : ℝ) : Set Space := layer h ×ˢ univ

structure Film where
  m : Event → V
  h : ℝ
  S : Set Space

abbrev vol (F : Film) := volume.restrict F.S
def D (F : Film) (v : Event) (p : Event) := fderiv ℝ F.m p v
def density (F : Film) (v w p : Event) := ⟪F.m p, J (D F v p) (D F w p)⟫
def area (F : Film) (v w p : Event) := (4 * π)⁻¹ * density F v w p
def number (F : Film) (t : ℝ) := (∫ p in F.S, area F X Y (t,p)) / F.h
def Q (F : Film) := number F 0
def gyro (F : Film) := 4 * π * Q F * F.h
def moment (F : Film) (t : ℝ) : Plane :=
  (∫ p in F.S, p.2.1 * area F X Y (t,p), ∫ p in F.S, p.2.2 * area F X Y (t,p))
def flux (F : Film) (t : ℝ) : Plane :=
  (∫ p in F.S, area F Y T (t,p), ∫ p in F.S, area F T X (t,p))
def velocity (F : Film) (t : ℝ) := (F.h * Q F)⁻¹ • flux F t
def P (F : Film) (t : ℝ) : Plane :=
  (∫ p in F.S, density F X T (t,p), ∫ p in F.S, density F Y T (t,p))

def Smooth (F : Film) (R : ℝ) : Prop :=
  0 < F.h ∧ 0 < R ∧ ∀ p ∈ Icc 0 R ×ˢ slab F.h, ContDiffAt ℝ 2 F.m p ∧ ‖F.m p‖ = 1
def Finite (F : Film) (R : ℝ) : Prop :=
  (∀ v ∈ ({X,Y,T} : Set Event), MemLp (D F v) 2 ((volume.restrict (Icc 0 R)).prod (vol F)) ∧
    ∀ t ∈ Icc 0 R, MemLp (fun p => D F v (t,p)) 2 (vol F)) ∧
  ∀ t ∈ Icc 0 R, IntegrableOn (fun p : Space =>
    √(p.2.1 ^ 2 + p.2.2 ^ 2) * |area F X Y (t,p)|) F.S
def Cell (F : Film) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ F.S = layer F.h ×ˢ (Icc 0 a ×ˢ Icc 0 b) ∧
  Function.Periodic F.m (0,0,a,0) ∧ Function.Periodic F.m (0,0,0,b)
def Guided (F : Film) (t : ℝ) : Prop :=
  let v := velocity F t
  number F t = Q F ∧ (Q F ≠ 0 → flux F t = (F.h * Q F) • v ∧ P F t = gyro F • (-v.2,v.1))
def seam (F : Film) (a b t : ℝ) : Plane :=
  (a * ∫ z in layer F.h, ∫ y in Icc 0 b, area F Y T (t,z,a,y),
   b * ∫ z in layer F.h, ∫ x in Icc 0 a, area F T X (t,z,x,b))

variable {F G : Film} {R t a b : ℝ}

/-- For Smooth spins (C² and unit on the closed slab, h, R > 0), the law holds for 0 ≤ t ≤ R and −h/2 ≤ z ≤ h/2. -/
theorem continuity (hs : Smooth F R) {z x y : ℝ} (ht : t ∈ Icc 0 R) (hz : z ∈ layer F.h) :
    deriv (fun r => area F X Y (r,z,x,y)) t +
    deriv (fun r => area F Y T (t,z,r,y)) x +
    deriv (fun r => area F T X (t,z,x,r)) y = 0 := by
  exact Dynamics.theorem_1_3_a_pointwise
    (m := F.m) (h := F.h) (a := 0) (b := R) (x := x) (y := y)
    ⟨hs.1,hs.2.1,fun p hp => (hs.2.2 p hp).1,fun p hp => (hs.2.2 p hp).2⟩ ht hz

private lemma smoothSlab (hs : Smooth F R) : Dynamics.SmoothSlab F.m F.h 0 R :=
  ⟨hs.1, hs.2.1, fun p hp => (hs.2.2 p hp).1, fun p hp => (hs.2.2 p hp).2⟩

private lemma finiteSlab (hs : Smooth F R) (hS : F.S = slab F.h) (hf : Finite F R) :
    Dynamics.FiniteEnergy F.m F.h 0 R ∧
    ∀ t ∈ Icc 0 R, MemLp (Dynamics.Bridge.partialField F.m t Dynamics.T) 2 (vol F) := by
  obtain ⟨hx,xx⟩ := hf.1 X (by simp)
  obtain ⟨hy,yy⟩ := hf.1 Y (by simp)
  obtain ⟨ht,tt⟩ := hf.1 T (by simp)
  have hm := hf.2
  unfold vol at hx hy ht xx yy
  rw [hS] at hx hy ht xx yy hm
  exact ⟨⟨hs.2.1.le,hx,hy,ht,xx,yy,hm⟩,tt⟩

private lemma periodicCell (hc : Cell F a b) :
    Dynamics.PeriodicCell F.m ⟨0,a,0,b,hc.1.le,hc.2.1.le⟩ := by
  refine ⟨hc.1,hc.2.1,?_,?_⟩ <;> simp only [sub_zero]
  · exact hc.2.2.2.1
  · exact hc.2.2.2.2

/-- On the whole slab assume Smooth unit spins and Finite data (L² planar and time derivatives in space-time
and on each slice, finite absolute first charge moment on each slice). The moment derivative is flux
a.e. and everywhere within [0,R] if flux is continuous. The velocity identities require nonzero charge. -/
theorem transport (hs : Smooth F R) (hS : F.S = slab F.h) (hf : Finite F R) :
    (∀ t ∈ Icc 0 R, Guided F t) ∧
    (∀ u v, 0 ≤ u → u ≤ v → v ≤ R → moment F v - moment F u = ∫ r in u..v, flux F r) ∧
    AbsolutelyContinuousOnInterval (moment F) 0 R ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 R), HasDerivAt (moment F) (flux F t) t) ∧
    (ContinuousOn (flux F) (Icc 0 R) → ∀ t ∈ Icc 0 R,
      HasDerivWithinAt (moment F) (flux F t) (Icc 0 R) t) := by
  obtain ⟨he,ht⟩ := finiteSlab hs hS hf
  unfold vol at ht
  rw [hS] at ht
  obtain ⟨hg,h⟩ := Dynamics.theorem_1_3_a_slab (smoothSlab hs) he ht
  unfold Guided velocity gyro Q number flux P moment
  rw [hS]
  exact ⟨fun t hp => (hg t hp).2,h⟩

/-- For Smooth spins on a doubly periodic rectangular Cell at 0 ≤ t ≤ R, the velocity identity needs nonzero charge. -/
theorem periodic_transport (hs : Smooth F R) (hc : Cell F a b) (ht : t ∈ Icc 0 R) :
    let M := fun s => moment F s + ∫ r in (0 : ℝ)..s, seam F a b r
    Guided F t ∧ HasDerivWithinAt (moment F) (flux F t - seam F a b t) (Icc 0 R) t ∧
    HasDerivWithinAt M (flux F t) (Icc 0 R) t ∧ (Q F ≠ 0 →
      HasDerivWithinAt (fun r => (F.h * Q F)⁻¹ • M r) (velocity F t) (Icc 0 R) t) := by
  obtain ⟨_,hq,hd,hu,hv⟩ :=
    Dynamics.theorem_1_3_a_torus (smoothSlab hs) (periodicCell hc) t ht
  unfold Dynamics.unfoldedDipole at hu hv
  simp only [Dynamics.seamFlux, sub_zero] at hd hu hv
  dsimp only [Guided, velocity, gyro, Q, number, flux, P, moment, seam]
  unfold moment
  rw [hc.2.2.1]
  exact ⟨⟨hq,fun hn => (hv hn).1⟩,hd,hu,fun hn => (hv hn).2⟩

def Window (F : Film) (R : ℝ) : Prop :=
  Smooth F R ∧ ((F.S = slab F.h ∧ Finite F R) ∨ ∃ a b, Cell F a b)

structure Tensor where
  xx : ℝ
  xy : ℝ
  yy : ℝ

def dot (u v : Plane) := u.1 * v.1 + u.2 * v.2
def cross (u v : Plane) := u.1 * v.2 - u.2 * v.1
def eps (v : Plane) : Plane := (v.2, -v.1)
def detD (A : Tensor) := A.xx * A.yy - A.xy ^ 2
def act (A : Tensor) (v : Plane) : Plane :=
  (A.xx * v.1 + A.xy * v.2, A.xy * v.1 + A.yy * v.2)
def quad (A : Tensor) (v : Plane) := dot v (act A v)
def adj (A : Tensor) : Tensor := ⟨A.yy,-A.xy,A.xx⟩
def tensor (F : Film) (t : ℝ) : Tensor :=
  ⟨∫ p in F.S, ‖D F X (t,p)‖ ^ 2, ∫ p in F.S, ⟪D F X (t,p), D F Y (t,p)⟫,
   ∫ p in F.S, ‖D F Y (t,p)‖ ^ 2⟩
def corr (F : Film) (t : ℝ) : Plane :=
  (-(∫ p in F.S, ⟪D F X (t,p), D F T (t,p)⟫), -(∫ p in F.S, ⟪D F Y (t,p), D F T (t,p)⟫))
def loss (F : Film) (t : ℝ) := ∫ p in F.S, ‖D F T (t,p)‖ ^ 2
def avg (f : ℝ → ℝ) (R : ℝ) := (∫ t in Ioc 0 R, f t) / R
def avg₂ (f : ℝ → Plane) (R : ℝ) : Plane := (avg (fun t => (f t).1) R, avg (fun t => (f t).2) R)
def meanD (F : Film) (R : ℝ) : Tensor :=
  ⟨avg (fun t => (tensor F t).xx) R, avg (fun t => (tensor F t).xy) R,
   avg (fun t => (tensor F t).yy) R⟩

def defect (F : Film) (v : Plane) (R : ℝ) :=
  (∫ p, ‖-(v.1 • D F X p + v.2 • D F Y p) - D F T p‖ ^ 2
    ∂(volume.restrict (Icc 0 R)).prod (vol F)) / R

def Penrose {K : Type} [RCLike K] (A B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧ (A * B).IsHermitian ∧ (B * A).IsHermitian

/-- The complex block has last column (C − iP, d). The adjugate form of the
deformation cost avoids inverting the real tensor. The neutral split includes rank loss. -/
def Schur (A : Tensor) (g : ℝ) (C p : Plane) (d : ℝ) : Prop :=
  let G : Matrix (Fin 2) (Fin 2) ℂ :=
    !![A.xx, (A.xy : ℂ) + g * Complex.I; (A.xy : ℂ) - g * Complex.I, A.yy]
  let w := ![(C.1 : ℂ) - p.1 * Complex.I, (C.2 : ℂ) - p.2 * Complex.I]
  let M := !![G 0 0, G 0 1, w 0; G 1 0, G 1 1, w 1; star (w 0), star (w 1), (d : ℂ)]
  let L := !![A.xx, A.xy; A.xy, A.yy]
  let c := ![C.1,C.2]
  let q := ![p.1,p.2]
  M.PosSemidef ∧ G.PosSemidef ∧ L.PosSemidef ∧ |g| ≤ √(detD A) ∧ g ^ 2 ≤ detD A ∧
  w ∈ LinearMap.range G.mulVecLin ∧
  ∃ B, Penrose G B ∧
    let e := star w ⬝ᵥ (B *ᵥ w)
    e.im = 0 ∧ e.re ≤ d ∧
    (∀ v, p = -g • eps v → C = act A v → e.re = quad A v) ∧
    (g = 0 → c ∈ LinearMap.range L.mulVecLin ∧ q ∈ LinearMap.range L.mulVecLin ∧
      (∃ N, Penrose L N ∧ e.re = c ⬝ᵥ (N *ᵥ c) + q ⬝ᵥ (N *ᵥ q)) ∧
      (0 < detD A → e.re = quad (adj A) C / detD A + quad (adj A) p / detD A)) ∧
    (g ≠ 0 → ∀ v, p = -g • eps v →
      let δ := C - act A v
      (g ^ 2 < detD A → e.re = quad A v + 2 * dot v δ + quad (adj A) δ / (detD A - g ^ 2)) ∧
      (detD A = g ^ 2 → C = act A v))

def Rigid (F : Film) (t : ℝ) (v : Plane) : Prop :=
  ∀ᵐ p ∂vol F, D F T (t,p) = -(v.1 • D F X (t,p) + v.2 • D F Y (t,p))
def Saturates (A : Tensor) (g : ℝ) (C p : Plane) (d : ℝ) (v : Plane) : Prop :=
  C = act A v ∧ p = -g • eps v ∧ d = quad A v

private lemma sharp_value {k : Skyrmion.Gram} (hp : k.PSD) {v : Plane}
    (hv : k.Flux v) (hc : k.C = k.D.act v) :
    (star k.w ⬝ᵥ (k.G.pinv *ᵥ k.w)).re = k.D.quad v := by
  have hs : k.Solves v 0 := by
    unfold Skyrmion.Gram.Solves
    rw [hc,show k.P = _ from hv]
    simp [Skyrmion.Tensor.act,Skyrmion.eps]
  have hm := Skyrmion.Gram.solves_of_mulVec (hp.preimage k.G.isMoorePenroseInverse_pinv.1)
  rw [Skyrmion.Gram.real_value,hm.same_value hs,Skyrmion.Gram.value,hc]
  simp [Skyrmion.Tensor.quad,Skyrmion.dot]

private lemma full_value {k : Skyrmion.Gram} (hp : k.PSD) (hd : 0 < k.gap) :
    (star k.w ⬝ᵥ (k.G.pinv *ᵥ k.w)).re = k.numerator / k.gap := by
  have hm := Skyrmion.Gram.solves_of_mulVec (hp.preimage k.G.isMoorePenroseInverse_pinv.1)
  rw [Skyrmion.Gram.real_value,hm.same_value (k.full_solution hd.ne')]
  simp only [Skyrmion.Gram.value,Skyrmion.Gram.numerator,Skyrmion.Tensor.quad,
    Skyrmion.Tensor.act,Skyrmion.eps,Skyrmion.dot,Skyrmion.cross,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,
    Skyrmion.Tensor.adj]
  ring

private lemma schur_of_psd {A : Tensor} {g d : ℝ} {C p : Plane}
    (hp : Skyrmion.Gram.PSD ⟨⟨A.xx,A.xy,A.yy⟩,g,C,p,d⟩) : Schur A g C p d := by
  let k : Skyrmion.Gram := ⟨⟨A.xx,A.xy,A.yy⟩,g,C,p,d⟩
  let L := !![A.xx,A.xy; A.xy,A.yy]
  let c := ![C.1,C.2]
  let q := ![p.1,p.2]
  have hb := k.G.isMoorePenroseInverse_pinv
  have hd : L.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,fun z => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [L]
    · have h := hp (z 0,z 1) 0 0 0
      simpa [L,mulVec,dotProduct,Fin.sum_univ_succ,Skyrmion.Gram.form,Skyrmion.Tensor.quad,
        Skyrmion.dot,Skyrmion.Tensor.act,Skyrmion.cross] using h
  have he := Complex.le_def.mp (hp.matrix_schur hb.1)
  refine ⟨hp.matrix_pos,hp.spatial_pos,hd,hp.bp_sqrt,hp.bp,hp.w_mem_range,k.G.pinv,
    ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2⟩,he.2,he.1,fun v hv hc => sharp_value hp hv hc,?_,?_⟩
  case refine_2 =>
    intro hg v hv
    refine ⟨?_,hp.rank_drop hg hv⟩
    intro hlt
    have hgap : 0 < k.gap := sub_pos.mpr hlt
    have hflux : k.Flux v := hv
    change (star k.w ⬝ᵥ (k.G.pinv *ᵥ k.w)).re =
      k.D.quad v + 2 * Skyrmion.dot v (k.delta v) + k.D.adj.quad (k.delta v) / k.gap
    rw [full_value hp hgap,hflux.split,add_div,mul_div_cancel_left₀ _ hgap.ne']
  intro hg
  have hG : k.G = Gram.complexify L := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k,Skyrmion.Gram.G,hg,L,Gram.complexify]
  have hw : k.w = Gram.flux c q := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp [k,Skyrmion.Gram.w,c,q,Gram.flux]
  have hr : k.w ∈ LinearMap.range k.G.mulVecLin := hp.w_mem_range
  rw [hG,hw] at hr
  obtain ⟨hc,hq⟩ := Gram.real_ranges L c q hr
  have hn := L.isMoorePenroseInverse_pinv
  refine ⟨hc,hq,⟨L.pinv,⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2⟩,?_⟩,?_⟩
  · change (star k.w ⬝ᵥ (k.G.pinv *ᵥ k.w)).re = _
    rw [hG,hw]
    exact Gram.schur_split_re L c q
  · intro hdet
    have hg' : k.g = 0 := hg
    have hgap : k.gap = k.D.det := by simp [Skyrmion.Gram.gap,hg']
    change (star k.w ⬝ᵥ (k.G.pinv *ᵥ k.w)).re = _
    rw [full_value hp (hgap.symm ▸ (show 0 < k.D.det from hdet)),Skyrmion.Gram.numerator,
      hg',hgap,mul_zero,zero_mul,sub_zero,add_div]
    rfl

private lemma realize {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m x y p : Ω → V}
    (hm : AEStronglyMeasurable m μ) (hu : ∀ᵐ r ∂μ, ‖m r‖ = 1)
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hp : MemLp p 2 μ)
    (tx : ∀ᵐ r ∂μ, ⟪m r,x r⟫ = 0) (ty : ∀ᵐ r ∂μ, ⟪m r,y r⟫ = 0) :
    ∃ i : Skyrmion.Instant μ, i.q.m = m ∧ (∀ᵐ r ∂μ, i.x r = x r) ∧
    (∀ᵐ r ∂μ, i.y r = y r) ∧ (∀ᵐ r ∂μ, i.p r = p r) ∧
    i.data = ⟨⟨∫ r, ‖x r‖ ^ 2 ∂μ, ∫ r, ⟪x r,y r⟫ ∂μ, ∫ r, ‖y r‖ ^ 2 ∂μ⟩,
      ∫ r, ⟪m r,J (x r) (y r)⟫ ∂μ, (-(∫ r, ⟪x r,p r⟫ ∂μ), -(∫ r, ⟪y r,p r⟫ ∂μ)),
      (∫ r, ⟪m r,J (x r) (p r)⟫ ∂μ, ∫ r, ⟪m r,J (y r) (p r)⟫ ∂μ), ∫ r, ‖p r‖ ^ 2 ∂μ⟩ := by
  let q : Spin μ := ⟨m,hm,hu⟩
  have ht {u : Ω → V} (h : MemLp u 2 μ) (hz : ∀ᵐ r ∂μ, ⟪m r,u r⟫ = 0) :
      q.Tangent (h.toLp _) := by
    filter_upwards [h.coeFn_toLp,hz] with r hr h₀
    rw [hr]
    exact h₀
  let i : Skyrmion.Instant μ :=
    ⟨q,hx.toLp _,hy.toLp _,hp.toLp _,0,ht hx tx,ht hy ty⟩
  refine ⟨i,rfl,hx.coeFn_toLp,hy.coeFn_toLp,hp.coeFn_toLp,?_⟩
  have pair {u v : Ω → V} (h : MemLp u 2 μ) (k : MemLp v 2 μ) :
      ⟪q.turn (h.toLp _),k.toLp _⟫ = ∫ r, ⟪m r,J (u r) (v r)⟫ ∂μ := by
    rw [q.turn_inner]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp,k.coeFn_toLp] with r hr hr'
    rw [hr,hr',real_inner_comm]
    rfl
  simp only [i, Skyrmion.Instant.data, Skyrmion.Instant.frame, Skyrmion.Frame.gram,
    Skyrmion.Frame.D, Skyrmion.Frame.g, pair, Gram.inner_toLp,
    real_inner_self_eq_norm_sq, Gram.norm_sq_toLp]

private lemma saturates {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (i : Skyrmion.Instant μ) {x y p : Ω → V} (hx : ∀ᵐ r ∂μ, i.x r = x r)
    (hy : ∀ᵐ r ∂μ, i.y r = y r) (hp : ∀ᵐ r ∂μ, i.p r = p r)
    (v : Plane) (hv : ∀ᵐ r ∂μ, p r = -(v.1 • x r + v.2 • y r)) :
    Saturates ⟨i.data.D.xx,i.data.D.xy,i.data.D.yy⟩ i.data.g i.data.C i.data.P i.data.Dt v := by
  have e : i.p = i.frame.rigid v := by
    apply Lp.ext
    filter_upwards [hx,hy,hp,hv,Lp.coeFn_neg (v.1 • i.x + v.2 • i.y),
      Lp.coeFn_add (v.1 • i.x) (v.2 • i.y),Lp.coeFn_smul v.1 i.x,Lp.coeFn_smul v.2 i.y]
      with r h1 h2 h3 h4 h5 h6 h7 h8
    change i.p r = (-(v.1 • i.x + v.2 • i.y) : Field μ) r
    rw [h3,h4,h5,Pi.neg_apply,h6,Pi.add_apply,h7,h8,Pi.smul_apply,Pi.smul_apply,h1,h2]
  rw [Skyrmion.Instant.data,e,Skyrmion.Frame.gram_rigid]
  exact ⟨rfl,rfl,rfl⟩

private lemma saturation_iff {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (i : Skyrmion.Instant μ) {x y p : Ω → V} (hx : ∀ᵐ r ∂μ, i.x r = x r)
    (hy : ∀ᵐ r ∂μ, i.y r = y r) (hp : ∀ᵐ r ∂μ, i.p r = p r) (v : Plane) :
    (∀ᵐ r ∂μ, p r = -(v.1 • x r + v.2 • y r)) ↔
    Saturates ⟨i.data.D.xx,i.data.D.xy,i.data.D.yy⟩ i.data.g i.data.C i.data.P i.data.Dt v := by
  refine ⟨saturates i hx hy hp v,fun hs => ?_⟩
  have he : i.p = i.frame.rigid v := (i.frame.rigid_iff i.p v).mpr ⟨hs.1,hs.2.2⟩
  filter_upwards [hx,hy,hp,Lp.coeFn_neg (v.1 • i.x + v.2 • i.y),
    Lp.coeFn_add (v.1 • i.x) (v.2 • i.y),Lp.coeFn_smul v.1 i.x,Lp.coeFn_smul v.2 i.y]
    with r h1 h2 h3 h5 h6 h7 h8
  rw [← h3,he]
  change (-(v.1 • i.x + v.2 • i.y) : Field μ) r = _
  rw [h5,Pi.neg_apply,h6,Pi.add_apply,h7,h8,Pi.smul_apply,Pi.smul_apply,h1,h2]

private lemma bounds (hw : Window F R) :
    MeasurableSet F.S ∧ F.S ⊆ slab F.h ∧
    ∀ v ∈ ({X,Y,T} : Set Event), MemLp (D F v) 2 ((volume.restrict (Icc 0 R)).prod (vol F)) ∧
      ∀ t ∈ Icc 0 R, MemLp (fun p => D F v (t,p)) 2 (vol F) := by
  rcases hw.2 with ⟨hs,hf⟩|⟨a,b,hc⟩
  · exact ⟨hs.symm ▸ Dynamics.slab_measurable F.h,hs.subset,hf.1⟩
  have hk : IsCompact F.S := hc.2.2.1.symm ▸ isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : F.S ⊆ slab F.h := by
    rw [hc.2.2.1]
    exact fun p hp => ⟨hp.1,mem_univ _⟩
  refine ⟨hk.measurableSet,hsub,fun v _ => ⟨?_,?_⟩⟩
  · rw [vol, Measure.prod_restrict]
    apply Dynamics.Bridge.square_compact (isCompact_Icc.prod hk)
    exact fun p hp => (Dynamics.Bridge.continuous_partial
      (hw.1.2.2 _ ⟨hp.1,hsub hp.2⟩).1 v).continuousWithinAt
  · intro s hs
    apply Dynamics.Bridge.square_compact hk
    intro p hp
    exact ((Dynamics.Bridge.continuous_partial (hw.1.2.2 _ ⟨hs,hsub hp⟩).1 v).comp
      (show ContinuousAt (fun p => (s,p)) p by fun_prop)).continuousWithinAt

private lemma tangency (hs : Smooth F R) {p : Event} (hp : p ∈ Icc 0 R ×ˢ slab F.h)
    (v : Event) : ⟪F.m p,D F v p⟫ = 0 := by
  have H := smoothSlab hs
  obtain ⟨u,he⟩ := H.extension
  change ⟪F.m p, Dynamics.D v F.m p⟫ = 0
  rw [← H.agree_D he v hp,← he hp]
  exact Dynamics.tangent_D (u.smooth.differentiable (by norm_num)) u.unit _ _

private lemma guided (hw : Window F R) (ht : t ∈ Icc 0 R) : Guided F t := by
  rcases hw.2 with ⟨hs,hf⟩|⟨a,b,hc⟩
  · exact (transport hw.1 hs hf).1 t ht
  · exact (periodic_transport hw.1 hc ht).1

private lemma spatialData (hw : Window F R) (ht : t ∈ Icc 0 R) :
    ∃ i : Skyrmion.Instant (vol F), i.q.m = (fun p => F.m (t,p)) ∧
    (∀ᵐ p ∂vol F, i.x p = D F X (t,p)) ∧ (∀ᵐ p ∂vol F, i.y p = D F Y (t,p)) ∧
    (∀ᵐ p ∂vol F, i.p p = D F T (t,p)) ∧
    i.data = ⟨⟨(tensor F t).xx,(tensor F t).xy,(tensor F t).yy⟩,
      gyro F,corr F t,P F t,loss F t⟩ := by
  obtain ⟨hm,hsub,hb⟩ := bounds hw
  have hc : ContinuousOn (fun p => F.m (t,p)) F.S := fun p hp =>
    ((hw.1.2.2 _ ⟨ht,hsub hp⟩).1.continuousAt.comp
      (show ContinuousAt (fun p => (t,p)) p by fun_prop)).continuousWithinAt
  have hu : ∀ᵐ p ∂vol F, ‖F.m (t,p)‖ = 1 :=
    ae_restrict_of_forall_mem hm fun _ hp => (hw.1.2.2 _ ⟨ht,hsub hp⟩).2
  have htan (v : Event) : ∀ᵐ p ∂vol F, ⟪F.m (t,p),D F v (t,p)⟫ = 0 :=
    ae_restrict_of_forall_mem hm fun _ hp => tangency hw.1 ⟨ht,hsub hp⟩ v
  have hg : gyro F = ∫ p in F.S, density F X Y (t,p) := by
    rw [gyro,← (guided hw ht).1,number]
    unfold area
    rw [integral_const_mul]
    field_simp [hw.1.1.ne']
  rw [hg]
  exact realize (hc.aestronglyMeasurable hm) hu ((hb X (by simp)).2 t ht)
    ((hb Y (by simp)).2 t ht) ((hb T (by simp)).2 t ht) (htan X) (htan Y)

private lemma avg_gyro (hw : Window F R) :
    avg (fun t => ∫ p in F.S, density F X Y (t,p)) R = gyro F := by
  have e : EqOn (fun t => ∫ p in F.S, density F X Y (t,p)) (fun _ => gyro F) (Ioc 0 R) := by
    intro t ht
    dsimp
    rw [gyro, ← (guided hw (Ioc_subset_Icc_self ht)).1,number]
    unfold area
    rw [integral_const_mul]
    field_simp [hw.1.1.ne']
  rw [avg, setIntegral_congr_fun measurableSet_Ioc e,setIntegral_const,volume_real_Ioc]
  have h := hw.1.2.1
  simp [h.le,smul_eq_mul]
  field_simp

/-- Take a Window of Smooth spins on a periodic rectangular Cell or the whole slab with Finite action and moments. -/
theorem integrability (hw : Window F R) :
    let μ := (volume.restrict (Icc 0 R)).prod (vol F)
    (∀ t ∈ Icc 0 R, Integrable (fun p : Space => area F X Y (t,p) • p.2) (vol F)) ∧
    ∀ v ∈ ({X,Y,T} : Set Event), ∀ w ∈ ({X,Y,T} : Set Event),
      Integrable (fun p => ⟪D F v p,D F w p⟫) μ ∧ Integrable (density F v w) μ ∧
      ∀ t ∈ Icc 0 R, Integrable (fun p => ⟪D F v (t,p),D F w (t,p)⟫) (vol F) ∧
        Integrable (fun p => density F v w (t,p)) (vol F) := by
  intro μ
  obtain ⟨hm,hsub,hb⟩ := bounds hw
  have hs (t : ℝ) (ht : t ∈ Icc 0 R) : Dynamics.SliceIntegrable F.m (vol F) t := by
    rcases hw.2 with ⟨hS,hf⟩|⟨a,b,hc⟩
    · obtain ⟨he,hd⟩ := finiteSlab hw.1 hS hf
      unfold vol at hd ⊢
      rw [hS] at hd ⊢
      exact (smoothSlab hw.1).slice_integrable he ht (hd t ht)
    · rw [vol,hc.2.2.1]
      exact (smoothSlab hw.1).cell_integrable ⟨0,a,0,b,hc.1.le,hc.2.1.le⟩ ht
  refine ⟨fun t ht => (hs t ht).dipole_vector.1,?_⟩
  intro v hv w hw'
  obtain ⟨h₁,h₂⟩ := hb v hv
  obtain ⟨h₃,h₄⟩ := hb w hw'
  refine ⟨Gram.integrable_dot h₁ h₃,?_,fun t ht => ⟨Gram.integrable_dot (h₂ t ht) (h₄ t ht),?_⟩⟩
  · have hmem : ∀ᵐ p ∂μ, p ∈ Icc 0 R ×ˢ slab F.h := by
      rw [show μ = volume.restrict (Icc 0 R ×ˢ F.S) from Measure.prod_restrict _ _]
      exact ae_restrict_of_forall_mem (measurableSet_Icc.prod hm) fun _ hp => ⟨hp.1,hsub hp.2⟩
    obtain ⟨u,heu⟩ := (smoothSlab hw.1).extension
    have ht : ∀ᵐ p ∂μ, ⟪u.m p,D F v p⟫ = 0 := by
      filter_upwards [hmem] with p hp
      rw [heu hp,tangency hw.1 hp v]
    refine (Gram.integrable_triple u.smooth.continuous.measurable
      (ae_of_all μ u.unit) h₁ ht h₃).congr ?_
    filter_upwards [hmem] with p hp
    rw [heu hp]
    rfl
  · have hi : Integrable (fun p => area F v w (t,p)) (vol F) := (hs t ht).areas v hv w hw'
    apply (hi.const_mul (4 * π)).congr
    filter_upwards with p
    rw [area,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

private lemma normalizedData (hw : Window F R) :
    let μ := Gram.Window.normalized (vol F) R
    let A := meanD F R
    ∃ i : Skyrmion.Instant μ, (∀ᵐ p ∂μ, i.x p = D F X p) ∧
    (∀ᵐ p ∂μ, i.y p = D F Y p) ∧ (∀ᵐ p ∂μ, i.p p = D F T p) ∧
    i.data = ⟨⟨A.xx,A.xy,A.yy⟩,gyro F,avg₂ (corr F) R,avg₂ (P F) R,avg (loss F) R⟩ := by
  intro μ A
  let ν := Gram.Window.slab (vol F) R
  let c := ENNReal.ofReal R⁻¹
  obtain ⟨hm,hsub,hb⟩ := bounds hw
  have he : ν = volume.restrict (Icc 0 R ×ˢ F.S) := Measure.prod_restrict _ _
  have hs : ∀ᵐ p ∂ν, p ∈ Icc 0 R ×ˢ slab F.h := by
    rw [he]
    exact ae_restrict_of_forall_mem (measurableSet_Icc.prod hm) fun _ hp => ⟨hp.1,hsub hp.2⟩
  have hc : AEStronglyMeasurable F.m ν := by
    rw [he]
    exact ContinuousOn.aestronglyMeasurable (fun _ hp =>
      (hw.1.2.2 _ ⟨hp.1,hsub hp.2⟩).1.continuousAt.continuousWithinAt) (measurableSet_Icc.prod hm)
  have hu : ∀ᵐ p ∂ν, ‖F.m p‖ = 1 := hs.mono fun _ hp => (hw.1.2.2 _ hp).2
  have htan (v : Event) : ∀ᵐ p ∂ν, ⟪F.m p,D F v p⟫ = 0 :=
    hs.mono fun _ hp => tangency hw.1 hp v
  have h {v : Event} (hv : v ∈ ({X,Y,T} : Set Event)) : MemLp (D F v) 2 μ :=
    (hb v hv).1.smul_measure ENNReal.ofReal_ne_top
  obtain ⟨i,_,hx,hy,hp,hi⟩ := realize (μ := μ)
    (hc.smul_measure (c := c)) (Measure.ae_smul_measure hu c)
    (h (v := X) (by simp)) (h (v := Y) (by simp)) (h (v := T) (by simp))
    (Measure.ae_smul_measure (htan X) c) (Measure.ae_smul_measure (htan Y) c)
  refine ⟨i,hx,hy,hp,?_⟩
  have av {f : Event → ℝ} (hf : Integrable f ν) :
      (∫ p, f p ∂μ) = avg (fun t => ∫ p in F.S, f (t,p)) R := by
    rw [avg, ← integral_Icc_eq_integral_Ioc]
    exact Gram.Window.integral_eq_mean hw.1.2.1 hf
  have mx := (hb X (by simp)).1
  have my := (hb Y (by simp)).1
  have mt := (hb T (by simp)).1
  have xy := (integrability hw).2 X (by simp) Y (by simp)
  have xt := (integrability hw).2 X (by simp) T (by simp)
  have yt := (integrability hw).2 Y (by simp) T (by simp)
  have sqr {v : Event} (hv : MemLp (D F v) 2 ν) :
      Integrable (fun p => ‖D F v p‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  change i.data = ⟨_,∫ z, density F X Y z ∂μ,_,
    (∫ z, density F X T z ∂μ,∫ z, density F Y T z ∂μ),_⟩ at hi
  rw [hi,av (sqr mx),av xy.1,av (sqr my),av xy.2.1,
    av xt.1,av yt.1,av xt.2.1,av yt.2.1,
    av (sqr mt),avg_gyro hw]
  simp only [A,meanD,avg₂,tensor,corr,P,loss,avg,integral_neg,neg_div]

private lemma meanFlux (hw : Window F R) (hq : Q F ≠ 0) :
    avg₂ (P F) R = -gyro F • eps (avg₂ (velocity F) R) := by
  have ex : EqOn (fun t => (P F t).1) (fun t => gyro F * -(velocity F t).2) (Ioc 0 R) :=
    fun _ ht => congrArg Prod.fst (((guided hw (Ioc_subset_Icc_self ht)).2 hq).2)
  have ey : EqOn (fun t => (P F t).2) (fun t => gyro F * (velocity F t).1) (Ioc 0 R) :=
    fun _ ht => congrArg Prod.snd (((guided hw (Ioc_subset_Icc_self ht)).2 hq).2)
  unfold avg₂ avg eps
  rw [setIntegral_congr_fun measurableSet_Ioc ex,setIntegral_congr_fun measurableSet_Ioc ey,
    integral_const_mul,integral_const_mul,integral_neg]
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- On a Window (Smooth unit spins on a periodic Cell or a whole slab with Finite data), the mean velocity
law requires nonzero charge. Saturation uses one fixed velocity for both vector identities and the loss. -/
theorem gram_schur (hw : Window F R) :
    (∀ t ∈ Icc 0 R, Schur (tensor F t) (gyro F) (corr F t) (P F t) (loss F t) ∧
      ∀ v, Rigid F t v ↔ Saturates (tensor F t) (gyro F) (corr F t) (P F t) (loss F t) v) ∧
    Schur (meanD F R) (gyro F) (avg₂ (corr F) R) (avg₂ (P F) R) (avg (loss F) R) ∧
    (Q F ≠ 0 → avg₂ (P F) R = -gyro F • eps (avg₂ (velocity F) R)) ∧
    (∀ v, defect F v R = avg (loss F) R - 2 * dot v (avg₂ (corr F) R) + quad (meanD F R) v) ∧
    (∀ v : Plane, (∀ᵐ p ∂(volume.restrict (Icc 0 R)).prod (vol F),
      D F T p = -(v.1 • D F X p + v.2 • D F Y p)) ↔
      Saturates (meanD F R) (gyro F) (avg₂ (corr F) R) (avg₂ (P F) R)
        (avg (loss F) R) v) := by
  constructor
  · intro t ht
    obtain ⟨i,_,hx,hy,hp,hi⟩ := spatialData hw ht
    constructor
    · apply schur_of_psd
      rw [← hi]
      exact i.frame.psd i.p
    · intro v
      have h := saturation_iff i hx hy hp v
      rw [hi] at h
      exact h
  obtain ⟨i,hx,hy,hp,hi⟩ := normalizedData hw
  refine ⟨schur_of_psd ?_,meanFlux hw,?_,?_⟩
  · rw [← hi]
    exact i.frame.psd i.p
  · intro v
    have he : i.data.Dt - 2 * dot v i.data.C + i.data.D.quad v = ‖i.frame.rigid v - i.p‖ ^ 2 :=
      i.frame.residual_eq i.p v
    rw [hi,norm_formula] at he
    refine Eq.trans ?_ he.symm
    have hdef : defect F v R = ∫ p, ‖-(v.1 • D F X p + v.2 • D F Y p) - D F T p‖ ^ 2
        ∂Gram.Window.normalized (vol F) R := by
      have hr := hw.1.2.1
      rw [defect,Gram.Window.normalized,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul,div_eq_inv_mul]
      rfl
    rw [hdef]
    apply integral_congr_ae
    filter_upwards [hx,hy,hp,Lp.coeFn_sub (i.frame.rigid v) i.p,
      Lp.coeFn_neg (v.1 • i.x + v.2 • i.y),Lp.coeFn_add (v.1 • i.x) (v.2 • i.y),
      Lp.coeFn_smul v.1 i.x,Lp.coeFn_smul v.2 i.y] with p h1 h2 h3 h4 h5 h6 h7 h8
    change (i.frame.rigid v) p = _ at h5
    rw [h4,Pi.sub_apply,h5,Pi.neg_apply,h6,Pi.add_apply,h7,h8,Pi.smul_apply,Pi.smul_apply,h1,h2,h3]
  · intro v
    have h := saturation_iff i hx hy hp v
    rw [hi] at h
    have hr := hw.1.2.1
    have hn : ENNReal.ofReal R⁻¹ ≠ 0 := by positivity
    simpa only [Gram.Window.normalized,Measure.ae_ennreal_smul_measure_iff hn] using! h

/-! In (c,d), γ = γ₀, sγ = μ₀ Mₛ, d = H_DL, H is the total effective field,
B = μ₀ Mₛ Hₐ and k is the L² pinning variation. -/

structure Drive where
  s : ℝ
  γ : ℝ
  α : ℝ
  β : ℝ
  u : Plane
  pol : V
  d : Space → ℝ
  H : Event → V

abbrev Energy := (Space → V) → ℝ
abbrev Pin (F : Film) := Lp V 2 (vol F)
def Gilbert (F : Film) (L : Drive) (t : ℝ) : Prop :=
  ∀ᵐ p ∂vol F,
    let m := F.m (t,p)
    let w := D F T (t,p)
    let a := L.u.1 • D F X (t,p) + L.u.2 • D F Y (t,p)
    w + a = (-L.γ) • J m (L.H (t,p)) + L.α • J m w + L.β • J m a +
      (L.γ * L.d p) • J m (J m L.pol)
def project (m f : V) := f - ⟪m,f⟫ • m
def grad (F : Film) (L : Drive) (B : V) (k : Pin F) (t : ℝ) (p : Space) :=
  -(L.s * L.γ) • project (F.m (t,p)) (L.H (t,p)) - k p + project (F.m (t,p)) B
def energy (F : Film) (I : Energy) (t : ℝ) := I (fun p => F.m (t,p))
def shift (F : Film) (t : ℝ) (v : Plane) (r : ℝ) (p : Space) := F.m ((t,p) + r • (0,0,v))

/-- Along actual shifts the internal energy is invariant and its two partial
derivatives are given by the internal first variation. -/
def Translation (F : Film) (L : Drive) (I : Energy) (B : V) (k : Pin F) (t : ℝ) : Prop :=
  (∀ v r, I (shift F t v r) = energy F I t) ∧ ∀ v ∈ ({(1,0),(0,1)} : Set Plane),
    HasDerivAt (fun r => I (shift F t v r))
      (∫ p in F.S, ⟪grad F L B k t p,deriv (fun r => shift F t v r p) 0⟫) 0
def Chain (F : Film) (I : Energy) (g : Space → V) (t : ℝ) : Prop :=
  HasDerivAt (energy F I) (∫ p in F.S, ⟪g p,deriv (fun r => F.m (r,p)) t⟫) t

variable {L K : Drive} {I U : Energy} {B ref : V} {k : Pin F} {v w : Plane}

def work (F : Film) (B : V) (v : Event) (t : ℝ) (p : Space) := ⟪B,D F v (t,p)⟫

def sot (F : Film) (L : Drive) (t : ℝ) (v : Event) :=
  -(L.s * L.γ) * ∫ p in F.S, L.d p * ⟪L.pol,J (F.m (t,p)) (D F v (t,p))⟫
def sotPower (F : Film) (L : Drive) (t : ℝ) :=
  -(L.s * L.γ) * ∫ p in F.S, L.d p * ⟪J (F.m (t,p)) L.pol,D F T (t,p)⟫
def pinForce (F : Film) (k : Pin F) (t : ℝ) : Plane :=
  (-(∫ p in F.S, ⟪k p,D F X (t,p)⟫), -(∫ p in F.S, ⟪k p,D F Y (t,p)⟫))
def external (F : Film) (L : Drive) (k : Pin F) (t : ℝ) : Plane :=
  (sot F L t X,sot F L t Y) - pinForce F k t
def drive (F : Film) (L : Drive) (k : Pin F) (t : ℝ) : Plane :=
  L.β • act (tensor F t) L.u + L.s⁻¹ • external F L k t - gyro F • eps L.u

/-- First variations at one instant. B may be time dependent. -/
structure AtTime (F : Film) (L : Drive) (k : Pin F) (I : Energy) (B : V) (t : ℝ) : Prop where
  window : ∃ R, Window F R ∧ t ∈ Icc 0 R
  torque : MemLp L.d 2 (vol F)
  equation : Gilbert F L t
  field : ∃ ref : V, Integrable (fun p => ⟪B,F.m (t,p) - ref⟫) (vol F)
  x : Integrable (work F B X t) (vol F)
  y : Integrable (work F B Y t) (vol F)
  shifts : Translation F L I B k t

private lemma shift_deriv (hs : Smooth F R) (ht : t ∈ Icc 0 R) (v : Plane)
    {p : Space} (hp : p ∈ slab F.h) :
    HasDerivAt (fun r => shift F t v r p) (D F (0,0,v) (t,p)) 0 := by
  let l := fun r : ℝ => (t,p) + r • ((0,0,v) : Event)
  have h0 : l 0 = (t,p) := by simp [l]
  have hl : HasDerivAt l (0,0,v) 0 := by
    simpa [l] using (((hasDerivAt_id' (0:ℝ)).smul_const ((0,0,v) : Event)).const_add (t,p))
  have hf : DifferentiableAt ℝ F.m (l 0) := h0.symm ▸
    (hs.2.2 _ ⟨ht,hp⟩).1.differentiableAt (by norm_num)
  have he := hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  rw [h0] at he
  exact he

private lemma plane_field (hs : Smooth F R) (ht : t ∈ Icc 0 R) (hS : F.S = slab F.h)
    (v : Plane) (hf : Integrable (fun p => ⟪B,F.m (t,p) - ref⟫) (vol F))
    (hg : Integrable (work F B (0,0,v) t) (vol F)) :
    (∫ p, work F B (0,0,v) t p ∂vol F) = 0 := by
  have he : vol F = (volume.restrict (layer F.h)).prod (volume : Measure Plane) := by
    rw [vol,hS,slab,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [he] at hf hg ⊢
  rw [integral_prod _ hg]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (layer F.h) from measurableSet_Icc),
    hf.prod_right_ae,hg.prod_right_ae] with z hz h1 h2
  have hd (x : Plane) : HasLineDerivAt ℝ (fun y => ⟪B,F.m (t,z,y) - ref⟫)
      (work F B (0,0,v) t (z,x)) x v := by
    have h := shift_deriv hs ht v (p := (z,x)) ⟨hz,mem_univ _⟩
    have h' := (hasDerivAt_const (0:ℝ) B).inner ℝ (h.sub_const ref)
    simpa [HasLineDerivAt,work,shift,Prod.mk_add_mk,Prod.smul_mk] using h'
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Plane))
    (f := fun _ => (1:ℝ)) (f' := fun _ => 0)
    (g := fun y => ⟪B,F.m (t,z,y) - ref⟫) (g' := fun y => work F B (0,0,v) t (z,y))
    (v := v) (by simp) (by simpa using h2) (by simpa using h1)
    (fun x _ => hasDerivAt_const (0:ℝ) (1:ℝ)) (fun x _ => hd x)
  simpa using e

private lemma uniform_field (h : AtTime F L k I B t) :
    (∫ p, work F B X t p ∂vol F) = 0 ∧ (∫ p, work F B Y t p ∂vol F) = 0 := by
  obtain ⟨R,hw,ht⟩ := h.window
  rcases hw.2 with ⟨hS,_⟩|⟨a,b,hc⟩
  · obtain ⟨ref,hf⟩ := h.field
    exact ⟨plane_field hw.1 ht hS (1,0) hf h.x,plane_field hw.1 ht hS (0,1) hf h.y⟩
  let C : Dynamics.Box := ⟨0,a,0,b,hc.1.le,hc.2.1.le⟩
  have hS : F.S = C.cell F.h := hc.2.2.1
  have H := smoothSlab hw.1
  obtain ⟨u,he,hu⟩ := H.periodic_extension (periodicCell hc)
  let f := fun q : Event => ⟪B,u.m q⟫
  have hf : ContDiff ℝ 1 f := contDiff_const.inner ℝ (u.smooth.of_le (by norm_num))
  have eq (v : Event) : (∫ p, work F B v t p ∂vol F) =
      ∫ p in C.cell F.h, Dynamics.D v f (t,p) := by
    rw [vol,hS]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (C.compact F.h).measurableSet] with p hp
    have hpt : (t,p) ∈ Dynamics.cylinder F.h 0 R := ⟨ht,C.subset_slab _ hp⟩
    change ⟪B,Dynamics.D v F.m (t,p)⟫ = _
    rw [← H.agree_D he v hpt]
    unfold Dynamics.D f
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (u.smooth.differentiable (by norm_num) _) v]
    simp
  rw [eq X,eq Y]
  change (∫ p in C.cell F.h, Dynamics.D Dynamics.X f (t,p)) = 0 ∧
    (∫ p in C.cell F.h, Dynamics.D Dynamics.Y f (t,p)) = 0
  rw [C.integral_X F.h hf t,C.integral_Y F.h hf t]
  have hx (z y : ℝ) : u.m (t,z,C.b,y) = u.m (t,z,C.a,y) := by
    simpa [C,Prod.mk_add_mk] using hu.x (t,z,C.a,y)
  have hy (z x : ℝ) : u.m (t,z,x,C.d) = u.m (t,z,x,C.c) := by
    simpa [C,Prod.mk_add_mk] using hu.y (t,z,x,C.c)
  simp [Dynamics.Box.jumpX,Dynamics.Box.jumpY,f,hx,hy]

private lemma local_force (h : AtTime F L k I B t) (i : Skyrmion.Instant (vol F))
    (hm : i.q.m = fun p => F.m (t,p)) (hx : ∀ᵐ p ∂vol F, i.x p = D F X (t,p))
    (hy : ∀ᵐ p ∂vol F, i.y p = D F Y (t,p)) (hp : ∀ᵐ p ∂vol F, i.p p = D F T (t,p)) :
    ∃ g j : Pin F, i.q.Force i.p (L.u.1 • i.x + L.u.2 • i.y) g k 0 j L.α L.β L.s ∧
      (∀ᵐ p ∂vol F, grad F L B k t p = g p + project (F.m (t,p)) B) ∧
      (∀ᵐ p ∂vol F, j p = (L.s * (L.γ * L.d p)) • J (F.m (t,p)) L.pol) := by
  obtain ⟨R,hw,ht⟩ := h.window
  have hd : MemLp (fun p => L.d p • L.pol) 2 (vol F) := by
    refine (h.torque.norm.mul_const ‖L.pol‖).of_le
      (h.torque.aestronglyMeasurable.smul aestronglyMeasurable_const) ?_
    filter_upwards with p
    rw [norm_smul,norm_mul,norm_norm,norm_norm]
  let j := (L.s * L.γ) • i.q.turn (hd.toLp _)
  have hj : ∀ᵐ p ∂vol F, j p = (L.s * (L.γ * L.d p)) • J (F.m (t,p)) L.pol := by
    filter_upwards [hd.coeFn_toLp,i.q.turn_ae (hd.toLp _),
      Lp.coeFn_smul (L.s * L.γ) (i.q.turn (hd.toLp _))] with p h1 h2 h3
    rw [show j p = _ from h3,Pi.smul_apply,h2,h1,map_smul,smul_smul,mul_assoc,hm]
    rfl
  let a := L.u.1 • i.x + L.u.2 • i.y
  let l := i.q.turn i.p + L.α • i.p
  let r := i.q.turn a + L.β • a
  let g := -(L.s • (l + r)) - j - k
  refine ⟨g,j,?_,?_,hj⟩
  · unfold Spin.Force g l r a
    abel
  have ha : ∀ᵐ p ∂vol F, a p = L.u.1 • D F X (t,p) + L.u.2 • D F Y (t,p) := by
    filter_upwards [hx,hy,Lp.coeFn_add (L.u.1 • i.x) (L.u.2 • i.y),
      Lp.coeFn_smul L.u.1 i.x,Lp.coeFn_smul L.u.2 i.y] with p e1 e2 e3 e4 e5
    rw [show a p = _ from e3,Pi.add_apply,e4,e5,Pi.smul_apply,Pi.smul_apply,e1,e2]
  obtain ⟨hmeas,hsub,_⟩ := bounds hw
  filter_upwards [h.equation,hp,ha,hj,ae_restrict_mem hmeas,
    Lp.coeFn_sub (-(L.s • (l+r)) - j) k,Lp.coeFn_sub (-(L.s • (l+r))) j,
    Lp.coeFn_neg (L.s • (l+r)), Lp.coeFn_smul L.s (l+r),Lp.coeFn_add l r,
    Lp.coeFn_add (i.q.turn i.p) (L.α • i.p),Lp.coeFn_add (i.q.turn a) (L.β • a),
    Lp.coeFn_smul L.α i.p,Lp.coeFn_smul L.β a,i.q.turn_ae i.p,i.q.turn_ae a]
    with p heq ep ea ej hS e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hs : (t,p) ∈ Icc 0 R ×ˢ slab F.h := ⟨ht,hsub hS⟩
  have ha' : ⟪F.m (t,p),a p⟫ = 0 := by
    rw [ea,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      tangency hw.1 hs X,tangency hw.1 hs Y,mul_zero,mul_zero,add_zero]
  have he := force_form (F.m (t,p)) (i.p p) (a p) (L.H (t,p)) L.pol L.α L.β L.γ (L.d p)
    (hw.1.2.2 _ hs).2 (ep.symm ▸ tangency hw.1 hs T) ha' (by rw [ep,ea]; exact heq)
  change j p = (L.s * (L.γ * L.d p)) • MicromagneticDynamicsLaw.J (F.m (t,p)) L.pol at ej
  change l p = _ at e6
  change r p = _ at e7
  rw [show g p = _ from e1,Pi.sub_apply,e2,Pi.sub_apply,e3,Pi.neg_apply,e4,Pi.smul_apply,
    e5,Pi.add_apply,e6,e7,Pi.add_apply,Pi.add_apply,e8,e9,Pi.smul_apply,Pi.smul_apply,
    e10,e11,hm,he,ej,smul_sub,smul_smul,smul_smul]
  unfold grad project tangent
  rw [neg_smul]
  abel

private lemma grad_pair {v : Event} {g u : Pin F} (hw : Window F R) (ht : t ∈ Icc 0 R)
    (hg : ∀ᵐ p ∂vol F, grad F L B k t p = g p + project (F.m (t,p)) B)
    (hu : ∀ᵐ p ∂vol F, u p = D F v (t,p)) (hi : Integrable (work F B v t) (vol F)) :
    (∫ p in F.S, ⟪grad F L B k t p,D F v (t,p)⟫) = ⟪g,u⟫ + ∫ p in F.S, work F B v t p := by
  rw [L2.inner_def, ← integral_add (L2.integrable_inner (𝕜 := ℝ) g u) hi]
  apply integral_congr_ae
  obtain ⟨hm,hs,_⟩ := bounds hw
  filter_upwards [hg,hu,ae_restrict_mem hm] with p h1 h2 h3
  rw [h1,h2,inner_add_left,project,inner_sub_left,real_inner_smul_left,
    tangency hw.1 ⟨ht,hs h3⟩ v,mul_zero,sub_zero]
  rfl

private lemma translation_test {v : Plane} {g u : Pin F} (h : AtTime F L k I B t)
    (hg : ∀ᵐ p ∂vol F, grad F L B k t p = g p + project (F.m (t,p)) B)
    (hv : v ∈ ({(1,0),(0,1)} : Set Plane)) (hu : ∀ᵐ p ∂vol F, u p = D F (0,0,v) (t,p))
    (hi : Integrable (work F B (0,0,v) t) (vol F))
    (hz : (∫ p, work F B (0,0,v) t p ∂vol F) = 0) : ⟪g,u⟫ = 0 := by
  obtain ⟨R,hw,ht⟩ := h.window
  have he := (h.shifts.2 v hv).unique ((hasDerivAt_const (0:ℝ) (energy F I t)).congr_of_eventuallyEq
    (Eventually.of_forall (h.shifts.1 v)))
  have e := grad_pair hw ht hg hu hi
  rw [hz,add_zero] at e
  rw [← e]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  obtain ⟨hm,hs,_⟩ := bounds hw
  filter_upwards [ae_restrict_mem hm] with p hp
  rw [(shift_deriv hw.1 ht v (hs hp)).deriv]

private lemma sot_pair {v : Event} {j u : Pin F}
    (hj : ∀ᵐ p ∂vol F, j p = (L.s * (L.γ * L.d p)) • J (F.m (t,p)) L.pol)
    (hu : ∀ᵐ p ∂vol F, u p = D F v (t,p)) : ⟪j,u⟫ = sot F L t v := by
  rw [sot,L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hj,hu] with p h1 h2
  rw [h1,h2,real_inner_smul_left,real_inner_comm _ L.pol]
  have he : ⟪J (F.m (t,p)) L.pol,D F v (t,p)⟫ = -⟪J (F.m (t,p)) (D F v (t,p)),L.pol⟫ :=
    J_skew _ _ _
  rw [he]
  ring

private lemma pin_pair {v : Event} {u : Pin F} (k : Pin F)
    (hu : ∀ᵐ p ∂vol F, u p = D F v (t,p)) :
    ⟪k,u⟫ = ∫ p in F.S, ⟪k p,D F v (t,p)⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with p hp
  rw [hp]

private lemma tested (i : Skyrmion.Instant (vol F)) {g j : Pin F}
    (h : i.q.Force i.p (L.u.1 • i.x + L.u.2 • i.y) g k 0 j L.α L.β L.s)
    (hx : ⟪g,i.x⟫ = 0) (hy : ⟪g,i.y⟫ = 0) :
    L.s • i.data.P + (L.s * i.data.g) • eps L.u + (L.α * L.s) • i.data.C =
      (L.β * L.s) • i.data.D.act L.u + ((⟪j,i.x⟫,⟪j,i.y⟫) - (-⟪k,i.x⟫,-⟪k,i.y⟫)) ∧
    ⟪g,i.p⟫ + ⟪k,i.p⟫ + L.α * L.s * i.data.Dt + L.s * dot L.u i.data.P -
      L.β * L.s * dot L.u i.data.C = -⟪j,i.p⟫ := by
  obtain ⟨ex,ep⟩ := i.q.planar_tests _ _ _ _ _ _ _ _ _ _ _ _ h hx (by simp)
  rw [add_comm (L.u.1 • i.x)] at h
  have ey := (i.q.planar_tests i.y i.x _ _ _ _ _ _ _ _ _ _ h hy (by simp)).1
  rw [i.q.skew i.y i.x,real_inner_comm i.x i.y] at ey
  simp only [inner_zero_left,add_zero] at ep
  simp only [Skyrmion.Instant.data,Skyrmion.Instant.frame,Skyrmion.Frame.gram,
    Skyrmion.Frame.g,Skyrmion.Frame.D,eps,dot,Skyrmion.Tensor.act,real_inner_self_eq_norm_sq]
  constructor
  · apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]
      linarith only [ex]
    · simp only [Prod.snd_add,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
      linarith only [ey]
  · exact ep

private lemma time_pair (hw : Window F R) (ht : t ∈ Icc 0 R) {f : Space → V}
    (hc : Chain F I f t) : HasDerivAt (energy F I) (∫ p in F.S, ⟪f p,D F T (t,p)⟫) t := by
  apply hc.congr_deriv
  apply integral_congr_ae
  obtain ⟨hm,hs,_⟩ := bounds hw
  filter_upwards [ae_restrict_mem hm] with p hp
  have hd : HasDerivAt (fun r => F.m (r,p)) (D F T (t,p)) t :=
    ((hw.1.2.2 _ ⟨ht,hs hp⟩).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))
  rw [hd.deriv]

/-- Assume AtTime in a Window, with Gilbert dynamics, L² torque amplitude and pinning variation, integrable
excess field pairing and planar work, and Translation invariance and first variations. Only power needs
integrable field work on the velocity and the internal and pinning energy chain rules. -/
theorem balance (h : AtTime F L k I B t) :
    L.s • P F t + (L.s * gyro F) • eps L.u + (L.α * L.s) • corr F t =
      (L.β * L.s) • act (tensor F t) L.u + external F L k t ∧
    (∀ U : Energy, Integrable (work F B T t) (vol F) →
      Chain F I (grad F L B k t) t → Chain F U k t →
      HasDerivAt (fun r => energy F I r + energy F U r)
        (sotPower F L t + (∫ p in F.S, work F B T t p) - L.α * L.s * loss F t -
          L.s * dot L.u (P F t) + L.β * L.s * dot L.u (corr F t)) t) := by
  obtain ⟨R,hw,ht⟩ := h.window
  obtain ⟨i,hm,hx,hy,hp,hi⟩ := spatialData hw ht
  obtain ⟨g,j,he,hg,hj⟩ := local_force h i hm hx hy hp
  obtain ⟨h₁,h₂⟩ := uniform_field h
  have tx := translation_test (v := (1,0)) h hg (by simp) hx h.x h₁
  have ty := translation_test (v := (0,1)) h hg (by simp) hy h.y h₂
  obtain ⟨hf,hd⟩ := tested i he tx ty
  constructor
  · rw [hi,sot_pair hj hx,sot_pair hj hy,pin_pair k hx,pin_pair k hy] at hf
    exact hf
  intro U ht' hI hU
  have hpower : -⟪j,i.p⟫ = sotPower F L t := by
    rw [sotPower,L2.inner_def,← integral_neg,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hj,hp] with p h1 h2
    rw [h1,h2,real_inner_smul_left]
    ring
  have hdI := time_pair hw ht hI
  have hdU := time_pair hw ht hU
  rw [grad_pair hw ht hg hp ht'] at hdI
  rw [← pin_pair k hp] at hdU
  apply (hdI.add hdU).congr_deriv
  rw [hi,hpower] at hd
  change ⟪g,i.p⟫ + ⟪k,i.p⟫ + L.α * L.s * loss F t + L.s * dot L.u (P F t) -
    L.β * L.s * dot L.u (corr F t) = sotPower F L t at hd
  linarith only [hd]

def zeeman (F : Film) (B ref : V) (t : ℝ) := -(∫ p in F.S, ⟪B,F.m (t,p) - ref⟫)
def total (F : Film) (I : Energy) (B ref : V) (t : ℝ) := energy F I t + zeeman F B ref t
def sublinear (E : ℝ → ℝ) := Tendsto (fun r => (E r - E 0) / r) atTop (𝓝 0)

/-- On the infinite plane use alignment with the reference spin or space-time L¹ velocity. -/
structure Localized (F : Film) (B ref : V) : Prop where
  windows : ∀ R, 0 < R → Window F R
  decay : F.S = slab F.h → ∀ t, 0 ≤ t → Integrable (fun p => F.m (t,p) - ref) (vol F) ∧
    Integrable (fun p => D F X (t,p)) (vol F) ∧ Integrable (fun p => D F Y (t,p)) (vol F)
  field : F.S = slab F.h → (∃ c : ℝ, B = c • ref) ∨
    ∀ R, 0 < R → Integrable (D F T) ((volume.restrict (Icc 0 R)).prod (vol F))

/-- Static uniform field, pure adiabatic STT and zero pinning. -/
structure Pure (F : Film) (L : Drive) (I : Energy) (B ref : V) : Prop
    extends Localized F B ref where
  spin : 0 < L.s
  beta : L.β = 0
  amplitude : L.d = 0
  equation : ∀ t, 0 < t → Gilbert F L t
  shifts : ∀ t, 0 < t → Translation F L I B 0 t
  regular : (ContinuousAt (energy F I) 0 ∧ ∀ t, 0 < t → DifferentiableAt ℝ (energy F I) t) ∨
    (∀ R, 0 < R → AbsolutelyContinuousOnInterval (energy F I) 0 R)
  first : ∀ᵐ t, 0 < t → Chain F I (grad F L B 0 t) t

def ellipse (A : Tensor) (g b : ℝ) (u : Plane) : Set Plane :=
  {v | b ^ 2 * quad A (v - u) + g ^ 2 * quad A v - (detD A + g ^ 2) * b * cross u v ≤ 0}

private lemma domain (hw : ∀ R, 0 < R → Window F R) :
    (F.S = Dynamics.slab F.h ∧ ∀ r, 0 < r → Dynamics.FiniteEnergy F.m F.h 0 r ∧
      ∀ t ∈ Icc 0 r, MemLp (Dynamics.Bridge.partialField F.m t Dynamics.T) 2 (vol F)) ∨
    ∃ C : Dynamics.Box, F.S = C.cell F.h ∧ Dynamics.PeriodicCell F.m C := by
  rcases (hw 1 one_pos).2 with ⟨h,_⟩|⟨a,b,hc⟩
  · left
    refine ⟨h, fun r hr => ?_⟩
    rcases (hw r hr).2 with ⟨_,hf⟩|⟨a,b,hc⟩
    · exact finiteSlab (hw r hr).1 h hf
    have hm : ((0,a+1,0) : Space) ∈ F.S := by
      rw [h]
      have hh := (hw r hr).1.1
      exact ⟨⟨by linarith,by linarith⟩,mem_univ _⟩
    rw [hc.2.2.1] at hm
    exact ((not_le.mpr (lt_add_one a)) hm.2.1.2).elim
  · exact .inr ⟨⟨0,a,0,b,hc.1.le,hc.2.1.le⟩,hc.2.2.1,periodicCell hc⟩

private lemma bridge_means (f : Dynamics.Bridge.Film) {r : ℝ} (hr : 0 < r) :
    let F : Film := ⟨f.m,f.h,f.S⟩
    let A := meanD F r
    f.averages r =
      ⟨⟨A.xx,A.xy,A.yy⟩,gyro F,avg₂ (corr F) r,avg₂ (P F) r,avg (loss F) r⟩ := by
  intro F A
  have he {z w : ℝ → ℝ} (h : ∀ t, 0 ≤ t → z t = w t) :
      (∫ t, z t ∂Skyrmion.timeMeasure r) = avg w r := by
    rw [Skyrmion.time_average _ hr,avg]
    exact congrArg (· / r) (setIntegral_congr_fun measurableSet_Ioc fun t ht => h t ht.1.le)
  have hp (t : ℝ) (ht : 0 ≤ t) : (f.gram t).P = P F t := f.P_eq ht
  have hd (t : ℝ) (ht : 0 ≤ t) :
      (f.gram t).D = ⟨(tensor F t).xx,(tensor F t).xy,(tensor F t).yy⟩ := by
    rw [f.data ht]
    rfl
  have hc (t : ℝ) (ht : 0 ≤ t) : (f.gram t).C = corr F t := by rw [f.data ht]; rfl
  have hl (t : ℝ) (ht : 0 ≤ t) : (f.gram t).Dt = loss F t := by rw [f.data ht]; rfl
  have hg : (∫ t, (f.gram t).g ∂Skyrmion.timeMeasure r) = gyro F := f.window_g hr
  change Skyrmion.Gram.integrated (Skyrmion.timeMeasure r) f.gram = _
  simp only [Skyrmion.Gram.integrated,A,meanD,avg₂,hg]
  congr 2
  all_goals
    apply he
    intro t ht
    first | rw [hd t ht] | rw [hc t ht] | rw [hp t ht] | rw [hl t ht]

/-- Assume Localized on all positive windows. On the whole slab require L¹ spin excess and planar derivatives
at every t ≥ 0, plus B = c ref for some scalar c or space-time L¹ velocity on every positive window.
For R > 0 the static field gives zero planar force and the Zeeman derivative holds almost everywhere. -/
theorem static_field (h : Localized F B ref) (hr : 0 < R) :
    (∀ t ∈ Icc 0 R, Integrable (fun p => ⟪B,F.m (t,p) - ref⟫) (vol F) ∧
      (∫ p in F.S, work F B X t p) = 0 ∧ (∫ p in F.S, work F B Y t p) = 0) ∧
    Integrable (fun p => ⟪B,D F T p⟫) ((volume.restrict (Icc 0 R)).prod (vol F)) ∧
    AbsolutelyContinuousOnInterval (zeeman F B ref) 0 R ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 R),
      HasDerivAt (zeeman F B ref) (-(∫ p in F.S, work F B T t p)) t := by
  let f : Dynamics.Bridge.Film :=
    ⟨F.m,F.h,F.S,fun r hr => smoothSlab (h.windows r hr).1,domain h.windows⟩
  have hL : Dynamics.Bridge.Localization f B ref :=
    ⟨fun hs t ht => (h.decay hs t ht).1,fun hs t ht => (h.decay hs t ht).2.1,
     fun hs t ht => (h.decay hs t ht).2.2,h.field⟩
  have hc := hL.control
  have hz := f.zeeman_motion B ref hr hc.projection (hc.time R hr)
  refine ⟨?_,hc.time R hr,hz.ac,hz.ae_derivative⟩
  intro t ht
  exact ⟨hc.projection t ht.1,f.field_cancellation (hc.atTime ht.1) ht.1⟩

/-- Take R > 0 and Pure adiabatic motion, Localized on all positive windows, with static uniform field,
s > 0, β = 0, d = 0, no pinning, Gilbert and Translation at each t > 0 and the energy chain rule a.e.
Internal energy is absolutely continuous on each window or continuous at zero and differentiable thereafter. -/
theorem adiabatic_windows (h : Pure F L I B ref) (hr : 0 < R) :
    let E := total F I B ref
    let p := avg₂ (P F) R
    AbsolutelyContinuousOnInterval E 0 R ∧
    p + gyro F • eps L.u + L.α • avg₂ (corr F) R = 0 ∧
    (E R - E 0) / R + L.s * (L.α * avg (loss F) R + dot L.u p) = 0 := by
  let f : Dynamics.Bridge.Film :=
    ⟨F.m,F.h,F.S,fun r hr => smoothSlab (h.windows r hr).1,domain h.windows⟩
  have hd : MemLp L.d 2 (vol F) := by rw [h.amplitude]; exact MemLp.zero
  let l : Dynamics.Bridge.Flow f :=
    ⟨L.s,L.γ,L.α,L.β,L.u,L.pol,L.d,hd,L.H,h.equation⟩
  have hL : Dynamics.Bridge.Localization f B ref :=
    ⟨fun hs t ht => (h.decay hs t ht).1, fun hs t ht => (h.decay hs t ht).2.1,
     fun hs t ht => (h.decay hs t ht).2.2,h.field⟩
  have hU : Dynamics.Bridge.Unpinned l I B ref := by
    refine ⟨h.spin,h.beta,h.amplitude,hL,?_,h.regular,?_⟩
    · intro t ht
      exact ⟨(h.shifts t ht).1,(h.shifts t ht).2⟩
    · filter_upwards [h.first] with t ht ht' _ using ht ht'
  have ht := hU.adiabatic.windows.translation R hr
  have hp := hU.adiabatic.windows.power R hr
  rw [bridge_means f hr] at ht hp
  exact ⟨(hU.adiabatic.internal_ac hr).add
    (f.zeeman_motion B ref hr hL.control.projection (hL.control.time R hr)).ac,ht,hp⟩

private lemma psd_limit {ℓ : Filter ℝ} [ℓ.NeBot] (hl : ℓ ≤ atTop)
    (hw : ∀ R, 0 < R → Window F R) {A : Tensor} {p C : Plane} {d : ℝ}
    (hx : Tendsto (fun r => (meanD F r).xx) ℓ (𝓝 A.xx))
    (hy : Tendsto (fun r => (meanD F r).xy) ℓ (𝓝 A.xy))
    (hz : Tendsto (fun r => (meanD F r).yy) ℓ (𝓝 A.yy))
    (hp : Tendsto (avg₂ (P F)) ℓ (𝓝 p)) (hc : Tendsto (avg₂ (corr F)) ℓ (𝓝 C))
    (hd : Tendsto (avg (loss F)) ℓ (𝓝 d)) :
    Skyrmion.Gram.PSD ⟨⟨A.xx,A.xy,A.yy⟩,gyro F,C,p,d⟩ := by
  let W (r : ℝ) : Skyrmion.Gram :=
    ⟨⟨(meanD F r).xx,(meanD F r).xy,(meanD F r).yy⟩,gyro F,avg₂ (corr F) r,
      avg₂ (P F) r,avg (loss F) r⟩
  let M : Skyrmion.Gram := ⟨⟨A.xx,A.xy,A.yy⟩,gyro F,C,p,d⟩
  have hq (v : Plane) : Tendsto (fun r => (W r).D.quad v) ℓ (𝓝 (M.D.quad v)) :=
    (((hx.mul_const v.1).add (hy.mul_const v.2)).const_mul v.1).add
      (((hy.mul_const v.1).add (hz.mul_const v.2)).const_mul v.2)
  have hdot {f : ℝ → Plane} {z : Plane} (hf : Tendsto f ℓ (𝓝 z)) (v : Plane) :
      Tendsto (fun r => dot v (f r)) ℓ (𝓝 (dot v z)) :=
    (hf.fst_nhds.const_mul v.1).add (hf.snd_nhds.const_mul v.2)
  intro a b t s
  have h1 := ((hq a).add (hq b)).sub_const (2 * gyro F * cross a b)
  have h2 := ((hdot hc a).sub (hdot hp b)).const_mul t
  have h3 := ((hdot hp a).add (hdot hc b)).const_mul s
  have h4 : Tendsto (fun r => (W r).form a b t s) ℓ (𝓝 (M.form a b t s)) :=
    (h1.add ((h2.add h3).const_mul 2)).add (hd.const_mul (t ^ 2 + s ^ 2))
  apply ge_of_tendsto h4
  filter_upwards [(eventually_gt_atTop (0:ℝ)).filter_mono hl] with r hr
  obtain ⟨i,_,_,_,hi⟩ := normalizedData (hw r hr)
  change 0 ≤ (W r).form a b t s
  have hw' : i.data = W r := hi
  rw [← hw']
  exact i.frame.psd i.p a b t s

/-- Assume Pure adiabatic motion, Localized on all positive windows, with α > 0, nonzero current and nonzero
charge. Along one proper filter at infinity assume the mean tensor and mean unfolded velocity converge
and total energy change is sublinear. At det A = g² the mean-square rigid transport residual tends to zero. -/
theorem velocity_ellipse (h : Pure F L I B ref) (ha : 0 < L.α) (hu : L.u ≠ 0) (hq : Q F ≠ 0)
    {ℓ : Filter ℝ} [ℓ.NeBot] (hl : ℓ ≤ atTop) {A : Tensor}
    (hx : Tendsto (fun r => (meanD F r).xx) ℓ (𝓝 A.xx))
    (hy : Tendsto (fun r => (meanD F r).xy) ℓ (𝓝 A.xy))
    (hz : Tendsto (fun r => (meanD F r).yy) ℓ (𝓝 A.yy))
    (hv : Tendsto (avg₂ (velocity F)) ℓ (𝓝 v))
    (he : Tendsto (fun r => (total F I B ref r - total F I B ref 0) / r) ℓ (𝓝 0)) :
    let g := gyro F
    let b := g / L.α
    let E := ellipse A g b L.u
    let z := (detD A + b ^ 2)⁻¹ • (b ^ 2 • L.u - b • eps (act A L.u))
    let C := b • eps (v - L.u)
    let p := -g • eps v
    ∃ d : ℝ, Tendsto (avg (loss F)) ℓ (𝓝 d) ∧ Tendsto (avg₂ (corr F)) ℓ (𝓝 C) ∧
      Tendsto (avg₂ (P F)) ℓ (𝓝 p) ∧ Schur A g C p d ∧ 0 < A.xx ∧ g ^ 2 ≤ detD A ∧
      L.α * d = g * cross L.u v ∧ 0 < d ∧ v ≠ 0 ∧ 0 < Q F * cross L.u v ∧
      v ∈ E ∧ IsClosed E ∧ (0 : Plane) ∉ E ∧ (∀ w ∈ E, 0 < Q F * cross L.u w) ∧
      (∀ w, act A w = b • eps (w - L.u) ↔ w = z) ∧ z ∈ frontier E ∧
      (g ^ 2 < detD A → (interior E).Nonempty) ∧
      (detD A = g ^ 2 → E = {z} ∧ v = z ∧ C = act A v ∧ d = quad A v ∧
        Tendsto (defect F z) ℓ (𝓝 0)) := by
  intro g b E z C p
  have hh := (h.windows 1 one_pos).1.1
  have hg : g ≠ 0 := Skyrmion.gyro_ne hq hh
  have hpos := (eventually_gt_atTop (0:ℝ)).filter_mono hl
  have hp : Tendsto (avg₂ (P F)) ℓ (𝓝 p) := by
    have hε : Continuous eps := by unfold eps; fun_prop
    have hh' := (tendsto_const_nhds (x := -g)).smul (hε.continuousAt.tendsto.comp hv)
    exact hh'.congr' (hpos.mono fun _ hr => (meanFlux (h.windows _ hr) hq).symm)
  let C' := L.α⁻¹ • -(p + g • eps L.u)
  have hc : Tendsto (avg₂ (corr F)) ℓ (𝓝 C') := by
    have hh' := (tendsto_const_nhds (x := L.α⁻¹)).smul (hp.add_const (g • eps L.u)).neg
    refine hh'.congr' (hpos.mono fun r hr => ?_)
    rw [← eq_neg_of_add_eq_zero_right (adiabatic_windows h hr).2.1,smul_smul,
      inv_mul_cancel₀ ha.ne',one_smul]
  let d := (-dot L.u p) / L.α
  have hd : Tendsto (avg (loss F)) ℓ (𝓝 d) := by
    have hw : Continuous (dot L.u) := by unfold dot; fun_prop
    have hh' := ((he.neg.div_const L.s).sub (hw.continuousAt.tendsto.comp hp)).div_const L.α
    simp only [neg_zero,zero_div,zero_sub] at hh'
    refine hh'.congr' (hpos.mono fun r hr => ?_)
    simp only [Function.comp_apply]
    rw [div_eq_iff ha.ne',sub_eq_iff_eq_add,div_eq_iff h.spin.ne']
    linarith only [(adiabatic_windows h hr).2.2]
  let M : Skyrmion.Gram := ⟨⟨A.xx,A.xy,A.yy⟩,g,C',p,d⟩
  have hm : M.PSD := psd_limit hl h.windows hx hy hz hp hc hd
  have had : M.Adiabatic L.α L.u := by
    constructor
    · change p + g • eps L.u + L.α • C' = 0
      unfold C'
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul,add_neg_cancel]
    · change L.α * d + dot L.u p = 0
      unfold d
      field_simp
      ring
  have law := had.law hm ha hh hq rfl hu (v := v) rfl
  have heq : C' = C := law.correlation
  have sch : Schur A g C' p d := schur_of_psd hm
  rw [heq] at hc sch
  refine ⟨d,hd,hc,hp,sch,law.tensor.1,law.bp,law.power,law.dissipation,law.moves,law.hall,
    law.inside,law.closed,law.excludes_zero,?_,fun _ => Skyrmion.thiele_iff law.tensor,
    law.boundary,fun hlt => ⟨_,law.full hlt⟩,?_⟩
  · intro w hw
    have he' : 0 < b * cross L.u w :=
      Skyrmion.region_strict law.tensor hg (div_ne_zero hg ha.ne') hu hw
    have hmul : 0 < 4 * π * F.h / L.α * (Q F * cross L.u w) := by
      convert he' using 1
      unfold b g gyro
      ring
    exact pos_of_mul_pos_right hmul (by positivity)
  · intro hdet
    obtain ⟨e₁,e₂,e₃,e₄⟩ := law.collapse hdet
    have hc' : C = act A v := heq.symm.trans e₃
    have hd' : d = quad A v := e₄
    refine ⟨e₁,e₂,hc',hd',?_⟩
    rw [← show v = z from e₂]
    have hquad : Tendsto (fun r => quad (meanD F r) v) ℓ (𝓝 (quad A v)) :=
      (((hx.mul_const v.1).add (hy.mul_const v.2)).const_mul v.1).add
        (((hy.mul_const v.1).add (hz.mul_const v.2)).const_mul v.2)
    have hdot := (hc.fst_nhds.const_mul v.1).add (hc.snd_nhds.const_mul v.2)
    have hres : Tendsto (fun r => avg (loss F) r - 2 * dot v (avg₂ (corr F) r) + quad (meanD F r) v)
        ℓ (𝓝 (d - 2 * dot v C + quad A v)) := (hd.sub (hdot.const_mul 2)).add hquad
    rw [show d - 2 * dot v C + quad A v = 0 by rw [hd',hc',← quad]; ring] at hres
    exact hres.congr' (hpos.mono fun r hr => ((gram_schur (h.windows r hr)).2.2.2.1 v).symm)

/-- On the whole slab assume Window for every R > 0 and a uniform dipole bound for t ≥ 0. Mean flux tends to zero. -/
theorem bounded_dipole (hw : ∀ R, 0 < R → Window F R) (hs : F.S = slab F.h)
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖moment F t‖ ≤ C) :
    Tendsto (avg₂ (P F)) atTop (𝓝 0) := by
  let f : Dynamics.Bridge.Film :=
    ⟨F.m,F.h,F.S,fun r hr => smoothSlab (hw r hr).1,domain hw⟩
  have h := (f.moment hs).flux_zero hb
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun r hr => by
    rw [bridge_means f hr])

/-- Assume Pure adiabatic motion on the whole slab, Localized on all positive windows, α > 0, a uniform
dipole bound for t ≥ 0 and sublinear total energy change. Mean flux and loss tend to zero even at zero current. -/
theorem neutral (h : Pure F L I B ref) (ha : 0 < L.α) (hs : F.S = slab F.h)
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖moment F t‖ ≤ C) (he : sublinear (total F I B ref)) :
    Tendsto (avg₂ (P F)) atTop (𝓝 0) ∧ Tendsto (avg (loss F)) atTop (𝓝 0) := by
  let f : Dynamics.Bridge.Film :=
    ⟨F.m,F.h,F.S,fun r hr => smoothSlab (h.windows r hr).1,domain h.windows⟩
  have hw : Skyrmion.Gram.Windows f.averages (total F I B ref) L.α L.s L.u := by
    constructor <;> intro r hr <;> rw [bridge_means f hr]
    · exact (adiabatic_windows h hr).2.1
    · exact (adiabatic_windows h hr).2.2
  have hd := (hw.neutral h.spin ha (f.moment hs) hb he).2
  exact ⟨bounded_dipole h.windows hs hb,hd.congr' ((eventually_gt_atTop (0:ℝ)).mono fun r hr => by
    rw [bridge_means f hr])⟩

/-- Either rigid transport or, for nonzero charge, vanishing correlation
residual at the measured velocity. The net drive is per unit spin density. -/
def Response (F : Film) (L : Drive) (k : Pin F) (t : ℝ) (v : Plane) : Prop :=
  0 < L.s ∧ (∃ I B, AtTime F L k I B t) ∧
  (Rigid F t v ∨ (Q F ≠ 0 ∧ velocity F t = v ∧ corr F t = act (tensor F t) v))

/-- Response requires positive spin density, AtTime for some energy and field, and either rigid transport
or nonzero charge with zero correlation residual at measured v. Identifying v by flux needs nonzero charge. -/
theorem rigid_force (h : Response F L k t v) :
    P F t = -gyro F • eps v ∧ (Q F ≠ 0 → velocity F t = v) ∧
    L.α • act (tensor F t) v - gyro F • eps v = drive F L k t := by
  obtain ⟨hs,⟨I,B,ht⟩,hr⟩ := h
  obtain ⟨R,hw,ht'⟩ := ht.window
  have hg (hq : Q F ≠ 0) : P F t = -gyro F • eps (velocity F t) := by
    rw [((guided hw ht').2 hq).2]
    ext <;> simp [eps]
  have hm : P F t = -gyro F • eps v ∧ corr F t = act (tensor F t) v := by
    rcases hr with hr|⟨hq,rfl,hc⟩
    · have e := (((gram_schur hw).1 t ht').2 v).mp hr
      exact ⟨e.2.1,e.1⟩
    · exact ⟨hg hq,hc⟩
  refine ⟨hm.1,?_,?_⟩
  · intro hq
    have hg' : gyro F ≠ 0 := Skyrmion.gyro_ne hq hw.1.1
    have he := smul_right_injective (M := Plane) (neg_ne_zero.mpr hg') ((hg hq).symm.trans hm.1)
    exact Prod.ext (neg_injective (congrArg Prod.snd he)) (congrArg Prod.fst he)
  · have hf := (balance ht).1
    rw [hm.1,hm.2,neg_smul] at hf
    apply smul_right_injective (M := Plane) hs.ne'
    simp only [drive,smul_sub,smul_add,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,
      mul_comm L.s L.α,mul_comm L.s L.β]
    rw [← hf,smul_neg,smul_smul]
    abel

/-- Take two Response states sharing nonzero charge, thickness, positive damping and a tensor diagonal in
the given frame. Nonzero forces act along x and y respectively. Equal diagonal entries give both tangent bounds. -/
theorem signed_hall {r f₁ f₂ : ℝ} {k' : Pin G}
    (h : Response F L k t v) (h' : Response G K k' r w)
    (hq : Q F ≠ 0) (ha : 0 < L.α) (hα : K.α = L.α) (hQ : Q G = Q F) (hh : G.h = F.h)
    (hD : tensor G r = tensor F t) (hd : (tensor F t).xy = 0)
    (hf : f₁ ≠ 0) (hf' : f₂ ≠ 0) (hx : drive F L k t = (f₁,0)) (hy : drive G K k' r = (0,f₂)) :
    let A := tensor F t
    let θ₁ := arctan (v.2 / v.1)
    let θ₂ := arctan (-w.1 / w.2)
    let M := √|tan θ₁ * tan θ₂|
    0 < A.xx ∧ 0 < A.yy ∧ v.1 ≠ 0 ∧ w.2 ≠ 0 ∧
    tan θ₁ = -gyro F / (L.α * A.yy) ∧ tan θ₂ = -gyro F / (L.α * A.xx) ∧
    M = 4 * π * |Q F| * F.h / (L.α * √(detD A)) ∧ M ≤ 1 / L.α ∧
    (M = 1 / L.α ↔ detD A = gyro F ^ 2) ∧
    (A.xx = A.yy → |tan θ₁| ≤ 1 / L.α ∧ |tan θ₂| ≤ 1 / L.α) ∧
    (1 / L.α < |tan θ₁| ↔ A.yy < |gyro F|) := by
  intro A θ₁ θ₂ M
  obtain ⟨_,_,ht⟩ := h.2.1
  obtain ⟨R,hw,ht'⟩ := ht.window
  obtain ⟨i,_,_,_,_,hi⟩ := spatialData hw ht'
  let m : Skyrmion.Gram := ⟨⟨A.xx,A.xy,A.yy⟩,gyro F,corr F t,P F t,loss F t⟩
  have hp : m.PSD := (show i.data = m from hi) ▸ (show i.data.PSD from i.frame.psd i.p)
  have hv : Skyrmion.Force m.D L.α m.g v (f₁,0) := ((rigid_force h).2.2.trans hx)
  have hw' := (rigid_force h').2.2.trans hy
  rw [hD,hα,gyro,hQ,hh] at hw'
  have hw'' : Skyrmion.Force m.D L.α m.g w (0,f₂) := hw'
  have hpos := hp.pos (Skyrmion.gyro_ne hq hw.1.1)
  obtain ⟨hv₁,he₁⟩ := hv.first ha hpos hd hf
  obtain ⟨hw₂,he₂⟩ := hw''.second ha hpos hd hf'
  obtain ⟨he,hb,heq⟩ := hp.hall ha hw.1.1 hq rfl hd hf hf' hv hw''
  refine ⟨hpos.1,hpos.yy,hv₁,hw₂,he₁,he₂,he,hb,heq,?_,hv.exceeds_iff ha hpos hd hf⟩
  intro he'
  have hi' := hp.isotropic ha hpos hd he' hf hv
  have ht₂ : tan θ₂ = tan θ₁ := by
    change tan (Skyrmion.secondAngle w) = tan (Skyrmion.firstAngle v)
    rw [he₁,he₂,show m.D.xx = m.D.yy from he']
  exact ⟨hi',ht₂.symm ▸ hi'⟩

/-- Assume a neutral Response with α > 0 and positive tensor determinant. The inverse law allows zero drive.
Zero external force gives drift proportional to current. Component and angle laws assume a tensor diagonal
in the given coordinates, with angles only for nonzero forces along the coordinate axes. -/
theorem neutral_drift (h : Response F L k t v) (hq : Q F = 0) (ha : 0 < L.α)
    (hD : 0 < detD (tensor F t)) :
    let A := tensor F t
    let f := drive F L k t
    P F t = 0 ∧ v = (L.α * detD A)⁻¹ • act (adj A) f ∧
    (external F L k t = 0 → v = (L.β / L.α) • L.u) ∧
    (A.xy = 0 → v = (f.1 / (L.α * A.xx), f.2 / (L.α * A.yy)) ∧
      (f.2 = 0 → f.1 ≠ 0 → arctan (v.2 / v.1) = 0) ∧
      (f.1 = 0 → f.2 ≠ 0 → arctan (-v.1 / v.2) = 0) ∧
      (cross f v ≠ 0 ↔ A.xx ≠ A.yy ∧ f.1 ≠ 0 ∧ f.2 ≠ 0)) := by
  intro A f
  have hg : gyro F = 0 := by simp [gyro,hq]
  obtain ⟨hp,_,he⟩ := rigid_force h
  rw [hg] at he
  have hdet : 0 < detD A := hD
  have hi (a : ℝ) (w : Plane) : act (adj A) (a • act A w) = (a * detD A) • w := by
    ext <;> simp [act,adj,detD] <;> ring
  have hv : v = (L.α * detD A)⁻¹ • act (adj A) f := by
    have hf : L.α • act A v = f := by simpa only [zero_smul,sub_zero] using he
    rw [← hf,hi,inv_smul_smul₀ (mul_pos ha hdet).ne']
  refine ⟨by rw [hp,hg,neg_zero,zero_smul],hv,?_,?_⟩
  · intro e
    have hf : f = L.β • act A L.u := by simp [f,drive,e,hg,A]
    rw [hv,hf,hi,smul_smul]
    congr 1
    field_simp
  · intro hd
    have hx : 0 < A.xx := by
      have hx₀ : 0 ≤ A.xx := integral_nonneg fun p => sq_nonneg ‖D F X (t,p)‖
      refine hx₀.lt_of_ne fun e => ?_
      simp [detD,← e,hd] at hdet
    let M : Skyrmion.Tensor := ⟨A.xx,A.xy,A.yy⟩
    have hpos : M.Pos := ⟨hx,hdet⟩
    obtain ⟨hv',hc⟩ := Skyrmion.neutral_drift (v := v) (f := f) hpos hd ha he
    refine ⟨hv',?_,?_,hc⟩
    · intro e _
      simp [hv',e]
    · intro e _
      simp [hv',e]

/-- For any real α with β = α and zero fields, a periodic wave has zero cell moment derivative and unit drift for t > 0. -/
theorem traveling_wave (α : ℝ) :
    let L : Drive := ⟨1,1,α,α,(1,0),!₂[0,0,1],0,0⟩
    ∃ F : Film, F.h = 1 ∧ Cell F (2*π) (2*π) ∧ Q F = -1 ∧
      ∀ t, 0 < t → AtTime F L 0 0 0 t ∧ Rigid F t (1,0) ∧
        velocity F t = (1,0) ∧ HasDerivAt (moment F) 0 t ∧ seam F (2*π) (2*π) t = (-1,0) ∧
        HasDerivAt (fun s => (-1 : ℝ) •
          (moment F s + ∫ r in (0 : ℝ)..s, seam F (2*π) (2*π) r)) (1,0) t := by
  intro L
  let f := Dynamics.Bridge.Traveling.film
  let F : Film := ⟨f.m,1,f.S⟩
  have hc : Cell F (2*π) (2*π) := by
    refine ⟨by positivity,by positivity,rfl,?_,?_⟩
    · simpa only [Dynamics.Wave.cell,sub_zero] using! Dynamics.Wave.periodic_x
    · simpa only [Dynamics.Wave.cell,sub_zero] using! Dynamics.Wave.periodic_y
  have hq : Q F = -1 := Dynamics.Bridge.Traveling.charge
  have hseam (r : ℝ) :
      Dynamics.Wave.cell.seam 1 Dynamics.Wave.traveling.current r = seam F (2*π) (2*π) r := by
    simp only [Dynamics.Box.seam,Dynamics.Wave.cell,sub_zero]
    rfl
  refine ⟨F,rfl,hc,hq,?_⟩
  intro t ht
  have hw : Window F t :=
    ⟨⟨one_pos,ht,fun p _ => ⟨Dynamics.Wave.traveling.smooth.contDiffAt,
        Dynamics.Wave.traveling.unit p⟩⟩,.inr ⟨_,_,hc⟩⟩
  have hp : ∀ᵐ p ∂vol F, D F T (t,p) = -D F X (t,p) :=
    ae_restrict_of_forall_mem f.measurable fun _ h => Dynamics.Bridge.Traveling.advects ht h
  obtain ⟨_,hv,hm,hu⟩ := Dynamics.Wave.motion t
  unfold Dynamics.Box.unfolded at hu
  simp_rw [hseam] at hu
  refine ⟨?_,?_,?_,hm,(hseam t).symm.trans (Dynamics.Wave.seam t),hu⟩
  · refine ⟨⟨t,hw,ht.le,le_rfl⟩,MemLp.zero,?_,?_,?_,?_,?_⟩
    · filter_upwards [hp] with p e
      change MicromagneticDynamicsLaw.Gilbert (F.m (t,p)) (D F T (t,p))
        ((1:ℝ) • D F X (t,p) + (0:ℝ) • D F Y (t,p)) 0 L.pol α α 1 0
      simp [MicromagneticDynamicsLaw.Gilbert,e]
    · exact ⟨0,by simp⟩
    · unfold work
      simp
    · unfold work
      simp
    · refine ⟨fun _ _ => rfl,?_⟩
      intro v _
      have hz : ∀ᵐ p ∂vol F, (0 : Pin F) p = 0 := Lp.coeFn_zero _ _ _
      have he : (∫ p in F.S, ⟪grad F L 0 0 t p,deriv (fun r => shift F t v r p) 0⟫) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hz] with p e
        rw [grad,e]
        simp [L,project]
      rw [he]
      exact hasDerivAt_const _ _
  · filter_upwards [hp] with p e
    simp [e]
  · rw [velocity,hq]
    exact hv

/-- For any unit spin, current (even zero) and real α, set h = s = γ = 1 and internal energy to zero.
On the whole slab take spin, reference and both fields equal and constant. This gives a neutral Pure example. -/
theorem uniform_plane {m : V} (hm : ‖m‖ = 1) (u : Plane) (α : ℝ) :
    let F : Film := ⟨fun _ => m,1,slab 1⟩
    let L : Drive := ⟨1,1,α,0,u,m,0,fun _ => m⟩
    Pure F L 0 m m ∧ Q F = 0 ∧ sublinear (total F 0 m m) ∧
      ∀ t, moment F t = 0 ∧ P F t = 0 ∧ loss F t = 0 := by
  intro F L
  have hd (v : Event) : D F v = 0 := by
    funext p
    simp [D,F]
  have hz : ∀ᵐ p ∂vol F, (0 : Pin F) p = 0 := Lp.coeFn_zero _ _ _
  have hg (t : ℝ) : ∀ᵐ p ∂vol F, grad F L m 0 t p = 0 := by
    filter_upwards [hz] with p hp
    rw [grad,hp]
    simp [L,F,project,hm]
  have hJ : J m m = 0 := by simp [J,cross_self]
  have h0 (x : V) : J x 0 = 0 := by simp [J]
  have he : total F 0 m m = fun _ => 0 := by
    funext t
    simp [total,energy,zeeman,F]
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨⟨?_,?_,?_⟩,one_pos,rfl,rfl,?_,?_,?_,?_⟩
    · intro R hr
      refine ⟨⟨one_pos,hr,fun _ _ => ⟨contDiffAt_const,hm⟩⟩,.inl ⟨rfl,?_⟩⟩
      constructor
      · intro v _
        rw [hd]
        exact ⟨MemLp.zero,fun _ _ => MemLp.zero⟩
      · intro t ht
        simp [area,density,hd,h0]
    · intro _ t _
      rw [hd,hd]
      simp [F]
    · exact fun _ => .inl ⟨1,(one_smul ℝ m).symm⟩
    · intro t _
      filter_upwards with p
      simp only [hd,Pi.zero_apply,smul_zero,add_zero]
      simp [L,F,hJ,h0]
    · intro t _
      refine ⟨fun _ _ => rfl,fun v _ => ?_⟩
      have ei : (∫ p in F.S, ⟪grad F L m 0 t p,deriv (fun r => shift F t v r p) 0⟫) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hg t] with p e
        rw [e,inner_zero_left,Pi.zero_apply]
      rw [ei]
      exact hasDerivAt_const _ _
    · exact .inl ⟨continuousAt_const,fun _ _ => differentiableAt_const _⟩
    · filter_upwards with t _ht
      simp [Chain,F]
      exact hasDerivAt_const _ _
  · simp [Q,number,area,density,hd,h0]
  · simp [sublinear,he]
  · intro t
    simp [moment,P,loss,area,density,hd,h0]

end MicromagneticDynamicsLaw.ResultsPlane

end
