-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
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

/-- For Strong wall motion on a periodic Film the explicit field solves the normalized Poisson problem and,
at almost every time, each weak Robin and Gilbert solution has L² internal force and zero translation work. -/
theorem cancellation (hs : Strong B m T) :
    Poisson B ∧ ∀ᵐ t ∂times T, ∀ g H_eff, equation B m t g H_eff →
      MemLp g 2 (vol L h) ∧ (∃ k : Grad L h, spatial (m.G t 0) k ∧ variation B m t (m.G t 0) k = 0) ∧
      (∫ y, ⟪g y,m.G t 0 y⟫ ∂vol L h) = 0 := by sorry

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
      (B.α^2 / (1 + B.α^2) * F^2 + (1 + B.α^2) * (B.s * P - F / (1 + B.α^2))^2) := by sorry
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

/-- For Strong motion on a periodic Film assume fieldOnly (positive field, zero current, torque amplitude and pinning). -/
theorem field_window (hs : Strong B m T) (hf : fieldOnly B) :
    let X := avg T (stiffness m)
    let P := avg T (phase B m)
    let V₀ := avg T (speed m) - changeRate B m T / load B
    0 < X ∧ B.α * B.s * avg T (dissipation m) = load B * V₀ ∧
    base B X ≤ floorSpeed B X P ∧ floorSpeed B X P ≤ V₀ ∧
    (V₀ = floorSpeed B X P ↔ ∃ c b : ℝ, ∀ᵐ t ∂times T, ∀ᵐ y ∂vol L h,
      m.p t y = (-c) • m.G t 0 y + b • cross (spin B m t y) (m.G t 0 y)) ∧
    (floorSpeed B X P = base B X ↔ B.s * P = load B / (1 + B.α^2)) := by sorry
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
    (floorSpeed B X P = base B X ↔ B.s * P = load B / (1 + B.α^2)) := by sorry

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
    B.α * D = -B.u * P ∧ (P = 0 ↔ D = 0) ∧ (D = 0 → v = 0) := by sorry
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
      |⟪rotate f, gradients.starProjection f⟫| < ‖f‖ ^ 2 / 2 := by sorry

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
      Tendsto (fun i => r i (π/4)) atTop (𝓝 (1/2)) := by sorry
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
    ¬ MemLp (fun p => H p 0) 2 (above L h) := by sorry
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
      Tendsto b atTop (𝓝 (log 2)) ∧ 1/2 < log 2 := by sorry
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
        energy H μ₀ M v z = energy H μ₀ M u w := by sorry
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

/-- On a Lebesgue measurable magnet of positive finite volume assume T > 0, α, s ≥ 0 and SphereMotion,
an absolutely continuous unit-spin path in L² with square-integrable velocity. -/
theorem dissipation_on_magnet (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T)
    (ha : 0 ≤ α) (hs : 0 ≤ s) (hm : SphereMotion m p T) :
    let d := fun x => arccos ⟪m 0 x, m T x⟫
    α * s * volume.real Ω * ((∫ x in Ω, d x) / volume.real Ω) ^ 2 ≤
      α * s * (∫ x in Ω, d x ^ 2) ∧
    α * s * (∫ x in Ω, d x ^ 2) ≤ α * s * (∫ t in Ioc 0 T, ∫ x in Ω, ‖p t x‖ ^ 2) * T := by sorry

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
        ∫ x in Ω, ‖p t x‖ ^ 2) := by sorry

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
        (0 < Δ → W < P ∧ K * Δ < √(P / T) * T)) := by sorry
section Uniform
variable [IsFiniteMeasure (volume.restrict Ω)]
def uniform (Ω : Set X) [IsFiniteMeasure (volume.restrict Ω)] (v : ℝ → X) (t : ℝ) : Spin Ω :=
  Lp.const 2 (volume.restrict Ω) (v t)
def axial (Ω : Set X) [IsFiniteMeasure (volume.restrict Ω)] (A : ℝ → ℝ) : ℝ → Spin Ω :=
  uniform Ω (fun t => A t • z)

/-- Take T, α, γ > 0 on a Lebesgue measurable magnet of positive finite volume. In FieldOnly Gilbert motion
with zero internal field and a uniform axial L² drive, an initially polar mean stays fixed on [0,T]. -/
theorem pole_fixed {A : ℝ → ℝ} (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    (he : FieldOnly m p 0 (axial Ω A) T α γ) (hp : |meanZ (m 0)| = 1) :
    ∀ t ∈ Icc 0 T, meanZ (m t) = meanZ (m 0) := by sorry

/-- Take T, α, γ > 0 and 0 < a < π/2 on a Lebesgue measurable magnet of positive finite volume. Minimize impulse
over FieldOnly paths with zero internal field, uniform axial L² drive and end means cos a and cos(π−a). -/
theorem axial_minimum (_body : NullMeasurableSet Ω volume)
    (hv : 0 < volume.real Ω) (ht : 0 < T) (ha : 0 < α) (hg : 0 < γ)
    {a : ℝ} (h₀ : a ∈ Ioo 0 (π/2)) :
    let C := fun r => (1 + α ^ 2) / (α * γ) * (2 * log (cot (r/2)))
    IsLeast {c : ℝ | ∃ m p A, FieldOnly m p 0 (axial Ω A) T α γ ∧ meanZ (m 0) = cos a ∧
      meanZ (m T) = cos (π-a) ∧ c = √((∫ t in Ioc 0 T, A t ^ 2) / T) * T} (C a) ∧
    Tendsto C (𝓝[>] 0) atTop := by sorry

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
      (∫ t in Ioc 0 T, A t ^ 2 * (1 - meanZ (u t) ^ 2)) = K ^ 2 * ((b-a) ^ 2 / T) := by sorry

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
      α * s * (∫ t in Ioc 0 T, ∫ x in Ω, ‖p t x‖ ^ 2) * T = α * s * volume.real Ω * π ^ 2 := by sorry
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
    deriv (fun r => area F T X (t,z,x,r)) y = 0 := by sorry

/-- On the whole slab assume Smooth unit spins and Finite data (L² planar and time derivatives in space-time
and on each slice, finite absolute first charge moment on each slice). The moment derivative is flux
a.e. and everywhere within [0,R] if flux is continuous. The velocity identities require nonzero charge. -/
theorem transport (hs : Smooth F R) (hS : F.S = slab F.h) (hf : Finite F R) :
    (∀ t ∈ Icc 0 R, Guided F t) ∧
    (∀ u v, 0 ≤ u → u ≤ v → v ≤ R → moment F v - moment F u = ∫ r in u..v, flux F r) ∧
    AbsolutelyContinuousOnInterval (moment F) 0 R ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 R), HasDerivAt (moment F) (flux F t) t) ∧
    (ContinuousOn (flux F) (Icc 0 R) → ∀ t ∈ Icc 0 R,
      HasDerivWithinAt (moment F) (flux F t) (Icc 0 R) t) := by sorry

/-- For Smooth spins on a doubly periodic rectangular Cell at 0 ≤ t ≤ R, the velocity identity needs nonzero charge. -/
theorem periodic_transport (hs : Smooth F R) (hc : Cell F a b) (ht : t ∈ Icc 0 R) :
    let M := fun s => moment F s + ∫ r in (0 : ℝ)..s, seam F a b r
    Guided F t ∧ HasDerivWithinAt (moment F) (flux F t - seam F a b t) (Icc 0 R) t ∧
    HasDerivWithinAt M (flux F t) (Icc 0 R) t ∧ (Q F ≠ 0 →
      HasDerivWithinAt (fun r => (F.h * Q F)⁻¹ • M r) (velocity F t) (Icc 0 R) t) := by sorry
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

/-- Take a Window of Smooth spins on a periodic rectangular Cell or the whole slab with Finite action and moments. -/
theorem integrability (hw : Window F R) :
    let μ := (volume.restrict (Icc 0 R)).prod (vol F)
    (∀ t ∈ Icc 0 R, Integrable (fun p : Space => area F X Y (t,p) • p.2) (vol F)) ∧
    ∀ v ∈ ({X,Y,T} : Set Event), ∀ w ∈ ({X,Y,T} : Set Event),
      Integrable (fun p => ⟪D F v p,D F w p⟫) μ ∧ Integrable (density F v w) μ ∧
      ∀ t ∈ Icc 0 R, Integrable (fun p => ⟪D F v (t,p),D F w (t,p)⟫) (vol F) ∧
        Integrable (fun p => density F v w (t,p)) (vol F) := by sorry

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
        (avg (loss F) R) v) := by sorry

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
          L.s * dot L.u (P F t) + L.β * L.s * dot L.u (corr F t)) t) := by sorry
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

/-- Assume Localized on all positive windows. On the whole slab require L¹ spin excess and planar derivatives
at every t ≥ 0, plus B = c ref for some scalar c or space-time L¹ velocity on every positive window.
For R > 0 the static field gives zero planar force and the Zeeman derivative holds almost everywhere. -/
theorem static_field (h : Localized F B ref) (hr : 0 < R) :
    (∀ t ∈ Icc 0 R, Integrable (fun p => ⟪B,F.m (t,p) - ref⟫) (vol F) ∧
      (∫ p in F.S, work F B X t p) = 0 ∧ (∫ p in F.S, work F B Y t p) = 0) ∧
    Integrable (fun p => ⟪B,D F T p⟫) ((volume.restrict (Icc 0 R)).prod (vol F)) ∧
    AbsolutelyContinuousOnInterval (zeeman F B ref) 0 R ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 R),
      HasDerivAt (zeeman F B ref) (-(∫ p in F.S, work F B T t p)) t := by sorry

/-- Take R > 0 and Pure adiabatic motion, Localized on all positive windows, with static uniform field,
s > 0, β = 0, d = 0, no pinning, Gilbert and Translation at each t > 0 and the energy chain rule a.e.
Internal energy is absolutely continuous on each window or continuous at zero and differentiable thereafter. -/
theorem adiabatic_windows (h : Pure F L I B ref) (hr : 0 < R) :
    let E := total F I B ref
    let p := avg₂ (P F) R
    AbsolutelyContinuousOnInterval E 0 R ∧
    p + gyro F • eps L.u + L.α • avg₂ (corr F) R = 0 ∧
    (E R - E 0) / R + L.s * (L.α * avg (loss F) R + dot L.u p) = 0 := by sorry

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
        Tendsto (defect F z) ℓ (𝓝 0)) := by sorry

/-- On the whole slab assume Window for every R > 0 and a uniform dipole bound for t ≥ 0. Mean flux tends to zero. -/
theorem bounded_dipole (hw : ∀ R, 0 < R → Window F R) (hs : F.S = slab F.h)
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖moment F t‖ ≤ C) :
    Tendsto (avg₂ (P F)) atTop (𝓝 0) := by sorry

/-- Assume Pure adiabatic motion on the whole slab, Localized on all positive windows, α > 0, a uniform
dipole bound for t ≥ 0 and sublinear total energy change. Mean flux and loss tend to zero even at zero current. -/
theorem neutral (h : Pure F L I B ref) (ha : 0 < L.α) (hs : F.S = slab F.h)
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖moment F t‖ ≤ C) (he : sublinear (total F I B ref)) :
    Tendsto (avg₂ (P F)) atTop (𝓝 0) ∧ Tendsto (avg (loss F)) atTop (𝓝 0) := by sorry

/-- Either rigid transport or, for nonzero charge, vanishing correlation
residual at the measured velocity. The net drive is per unit spin density. -/
def Response (F : Film) (L : Drive) (k : Pin F) (t : ℝ) (v : Plane) : Prop :=
  0 < L.s ∧ (∃ I B, AtTime F L k I B t) ∧
  (Rigid F t v ∨ (Q F ≠ 0 ∧ velocity F t = v ∧ corr F t = act (tensor F t) v))

/-- Response requires positive spin density, AtTime for some energy and field, and either rigid transport
or nonzero charge with zero correlation residual at measured v. Identifying v by flux needs nonzero charge. -/
theorem rigid_force (h : Response F L k t v) :
    P F t = -gyro F • eps v ∧ (Q F ≠ 0 → velocity F t = v) ∧
    L.α • act (tensor F t) v - gyro F • eps v = drive F L k t := by sorry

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
    (1 / L.α < |tan θ₁| ↔ A.yy < |gyro F|) := by sorry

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
      (cross f v ≠ 0 ↔ A.xx ≠ A.yy ∧ f.1 ≠ 0 ∧ f.2 ≠ 0)) := by sorry

/-- For any real α with β = α and zero fields, a periodic wave has zero cell moment derivative and unit drift for t > 0. -/
theorem traveling_wave (α : ℝ) :
    let L : Drive := ⟨1,1,α,α,(1,0),!₂[0,0,1],0,0⟩
    ∃ F : Film, F.h = 1 ∧ Cell F (2*π) (2*π) ∧ Q F = -1 ∧
      ∀ t, 0 < t → AtTime F L 0 0 0 t ∧ Rigid F t (1,0) ∧
        velocity F t = (1,0) ∧ HasDerivAt (moment F) 0 t ∧ seam F (2*π) (2*π) t = (-1,0) ∧
        HasDerivAt (fun s => (-1 : ℝ) •
          (moment F s + ∫ r in (0 : ℝ)..s, seam F (2*π) (2*π) r)) (1,0) t := by sorry

/-- For any unit spin, current (even zero) and real α, set h = s = γ = 1 and internal energy to zero.
On the whole slab take spin, reference and both fields equal and constant. This gives a neutral Pure example. -/
theorem uniform_plane {m : V} (hm : ‖m‖ = 1) (u : Plane) (α : ℝ) :
    let F : Film := ⟨fun _ => m,1,slab 1⟩
    let L : Drive := ⟨1,1,α,0,u,m,0,fun _ => m⟩
    Pure F L 0 m m ∧ Q F = 0 ∧ sublinear (total F 0 m m) ∧
      ∀ t, moment F t = 0 ∧ P F t = 0 ∧ loss F t = 0 := by sorry
end MicromagneticDynamicsLaw.ResultsPlane
end
