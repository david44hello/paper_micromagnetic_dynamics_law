-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueAnisotropy
public import MicromagneticDynamicsLaw.TorqueDomain
public import MicromagneticDynamicsLaw.TorqueBalance

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether Noether.Cylinder Fourier.Periodic

/-! ### Physical specialization of Theorem 1.2

The applied field is Hz, the spin density is Mₛ / γe, and γ₀ = μ₀ γe.
Use `solution_window` for Gilbert solutions and `weak_window` for the weak
balance formulation. `even_vanishes` and `poisson_vanishes` supply the
cross-term condition from depth reflection or the axial potential.
`uniaxial` tests the physical density and `anisotropy_axial` gives an
explicit construction for bounded measurable coefficients.

* `Body.averaged` handles Term I on arbitrary measurable bodies.
* `slab_termI`, `slab_finite`, and `slab_limit` give the physical
  coefficient, finite-window root and long-time bounds, respectively.
* `optimized_limit` allows a vanishing mean correction without a torque
  limit and handles zero limiting width. `gilbert_even` starts directly
  from the depth-even strong wall with an explicit uniaxial density.
-/

variable {L h : ℝ} [Fact (0 < L)] {T α γe μ₀ Hz : ℝ}
  {D : Model L h} {A : Exchange (sectionMeasure L h)}
  {Φ : Anisotropy (AddCircle L × ℝ)}
  {m : Path (sectionMeasure L h) T}
  {J : TestSpace (sectionMeasure L h)}

local notation "F₀" => medium D A Φ 0 0 μ₀

/-- Weak version with both the energy change and torque computed
using the original spatial integrals. -/
theorem weak_window (hp : 0 < μ₀) (hH : 0 < Hz)
    (h : Limits.Evolution m D.P.reference J) (hz : m.axis.z = DMI.z) (he : m.Ends)
    (hf : (D.M/γe)*m.phase + α*(D.M/γe)*m.correlation = m.load (μ₀*D.M*Hz))
    (hd : energyChange F₀ m + α*(D.M/γe)*(T*m.dissipation) ≤
      m.load (μ₀*D.M*Hz)*(T*m.speed))
    (hr : Limits.Rotation m α (D.M/γe) ((∫ t in Ioc 0 T, literal F₀ m t) / T)) :
    Window m F₀ J α (D.M/γe) Hz := by
  apply of_weak h hz he (mul_pos (mul_pos hp D.positive) hH) hf
  · rw [change_eq (F := F₀) h rfl rfl] at hd
    exact hd
  · rw [mean_literal (F := F₀) h rfl rfl]
    exact hr

def torqueVelocity (F : Film (sectionMeasure L h) (Ext L))
    (m : Path (sectionMeasure L h) T) (γe : ℝ) :=
  ((∫ t in Ioc 0 T, literal F m t) / T) / (2 * (L*h) * (F.M/γe))

theorem torque_velocity_eq (hh : 0 < h) (w : Window m F₀ J α (D.M/γe) Hz) :
    torqueVelocity F₀ m γe = meanTorque m F₀ / (2 * m.Sarea * (D.M/γe)) := by
  rw [torqueVelocity, area_eq hh, mean_literal w.evolution rfl rfl]
  rfl

/-- Both finite-window conclusions with the physical coefficients and
the optimal scalar root for a signed energy shift. -/
theorem slab_finite (hh : 0 < h) (hp : 0 < μ₀) (hg : 0 < γe)
    (ha : 0 < α) (hH : 0 < Hz) (hu : Axial Φ)
    (w : Window m F₀ J α (D.M/γe) Hz) (hc : Vanishes F₀ m) :
    let vτ := torqueVelocity F₀ m γe
    let cap := (μ₀*γe) * D.M * m.width / 4
    let b := (μ₀*γe) * Hz * m.width / 2
    let δ := energyChange F₀ m / (2 * (L*h) * (μ₀*D.M*Hz) * T)
    |vτ| ≤ cap ∧ m.speed^2 + (m.speed-vτ)^2 / α^2 ≤ b / α * (m.speed-δ) ∧
    m.speed ≤ FiniteRoot.upper α b cap δ ∧
      IsGreatest (FiniteRoot.allowed α b cap δ) (FiniteRoot.upper α b cap δ) := by
  rw [torque_velocity_eq hh w, change_eq w.evolution rfl rfl, ← area_eq hh m]
  exact finite (material D A Φ 0 0 hp hg) ha hH w hu rfl rfl
    (crossRate_zero _ (m := m) (F := F₀) hc)

variable {ι : Type*} {t : ι → ℝ} {M : ∀ i, Path (sectionMeasure L h) (t i)}
  {l : Filter ι} [l.NeBot] {W V B X : ℝ}

omit [l.NeBot] in
theorem physical_limits
    (hw : ∀ᶠ i in l, Window (M i) F₀ J α (D.M/γe) Hz ∧ Vanishes F₀ (M i))
    (he : Tendsto (fun i => energyChange F₀ (M i) / t i) l (𝓝 0)) :
    Tendsto (fun i => (M i).change F₀ / t i) l (𝓝 0) ∧
      Tendsto (fun i => crossRate (M i) F₀ (D.M/γe)) l (𝓝 0) := by
  constructor
  · apply he.congr'
    filter_upwards [hw] with i hi
    rw [change_eq hi.1.evolution rfl rfl]
  · apply tendsto_const_nhds.congr'
    filter_upwards [hw] with i hi
    exact (crossRate_zero _ (F := F₀) (m := M i) hi.2).symm

/-- The torque and velocity envelope of Theorem 1.2(c)(iii). No
stiffness limit is needed when the limiting width is positive. -/
theorem slab_limit (hh : 0 < h) (hp : 0 < μ₀) (hg : 0 < γe)
    (ha : 0 < α) (hH : 0 < Hz) (hu : Axial Φ)
    (win : ∀ᶠ i in l, Window (M i) F₀ J α (D.M/γe) Hz ∧ Vanishes F₀ (M i))
    (he : Tendsto (fun i => energyChange F₀ (M i) / t i) l (𝓝 0))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V))
    (ht : Tendsto (fun i => torqueVelocity F₀ (M i) γe) l (𝓝 B)) :
    let cap := (μ₀*γe) * D.M * W / 4
    let b := (μ₀*γe) * Hz * W / 2
    |B| ≤ cap ∧ V^2 + (V-B)^2 / α^2 ≤ b / α * V ∧
      0 ≤ V ∧ V ≤ envelope α b cap ∧
      (0 < W → V / cap ≤ normalizedEnvelope α (2*Hz / (α*D.M))) := by
  obtain ⟨he',hc⟩ := physical_limits win he
  have ht' : Tendsto (fun i => meanTorque (M i) F₀ /
      (2 * (sectionMeasure L h).real univ * (D.M/γe))) l (𝓝 B) :=
    ht.congr' (win.mono fun i hw' => torque_velocity_eq hh hw'.1)
  have p := material D A Φ 0 0 hp hg
  obtain ⟨hcap,hq,hn,hv'⟩ := limit p ha hH hu rfl rfl
    (win.mono fun _ h => h.1) he' hw hv ht' hc
  exact ⟨hcap,hq,hn,hv',fun hw' => dimensionless p ha hw' hv'⟩

/-- Strong Gilbert specialization with finite limiting stiffness. No
torque or phase limit is needed. Ku may vary over the cross section. -/
theorem gilbert_limit (hh : 0 < h) (hp : 0 < μ₀) (hg : 0 < γe)
    (ha : 0 < α) (hH : 0 < Hz) (Ku : AddCircle L × ℝ → ℝ)
    (hu : ∀ y (v : Vec), ‖v‖ = 1 → Φ.Φ y v = Ku y * (1-v 2^2))
    (win : ∀ᶠ i in l, Solution (M i) F₀ α γe Hz ∧ Vanishes F₀ (M i))
    (he : Tendsto (fun i => energyChange F₀ (M i) / t i) l (𝓝 0))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    0 < W ∧ 0 ≤ V ∧
      V / ((μ₀*γe)*D.M*W/4) ≤ normalizedEnvelope α (2*Hz / (α*D.M)) := by
  have hw' := win.mono fun i hi => And.intro (solution_window hh hp hg hH hi.1) hi.2
  obtain ⟨he',hc⟩ := physical_limits hw' he
  exact normalized_limit (material D A Φ 0 0 hp hg) ha hH (uniaxial Ku hu) rfl rfl
    (hw'.mono fun _ h => h.1) he' hx hw hv hc

/-- Reflection in the middle of the layer, tested directly on the
space-time spin. No parity of a field or force appears here. -/
def DepthEven (m : Path (sectionMeasure L h) T) : Prop :=
  ∀ᵐ w ∂filmMeasure T (sectionMeasure L h),
    m.q.m (w.1, flipZ L w.2) = m.q.m w

theorem vanish_of_depth_even (hh : 0 < h)
    (he : Limits.Evolution m D.P.reference J) (hs : DepthEven m)
    (A : Exchange (sectionMeasure L h)) (Φ : Anisotropy (AddCircle L × ℝ)) (μ₀ : ℝ) :
    Vanishes (medium D A Φ 0 0 μ₀) m := by
  rw [DepthEven, Limits.film_ae he.positive] at hs
  refine even_vanishes D A Φ hh he ?_ 0 0 μ₀
  filter_upwards [he.slices, Measure.ae_ae_of_ae_prod hs] with t ht ht'
  have hw := ht.2.2.1
  filter_upwards [hw, (flip_inside L h).quasiMeasurePreserving.ae hw, ht'] with p h₁ h₂ h₃
  exact h₂.symm.trans (h₃.trans h₁)

/-- Explicit physical corollary. The only symmetry hypothesis on the
motion is a.e. depth reflection. The denominator of the Walker curve
is justified by the positive width obtained from compatibility. -/
theorem gilbert_even (hh : 0 < h) (hp : 0 < μ₀) (hg : 0 < γe)
    (ha : 0 < α) (hH : 0 < Hz) (Ku : AddCircle L × ℝ → ℝ)
    (hm : Measurable Ku) (C : ℝ) (hc : 0 ≤ C) (hk : ∀ y, |Ku y| ≤ C)
    (win : ∀ᶠ i in l, Solution (M i)
      (medium D A (anisotropy Ku hm C hc hk) 0 0 μ₀) α γe Hz ∧ DepthEven (M i))
    (he : Tendsto (fun i => energyChange
      (medium D A (anisotropy Ku hm C hc hk) 0 0 μ₀) (M i) / t i) l (𝓝 0))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    let H_W := α / 2 * D.M
    0 < W ∧ 0 ≤ V ∧
      V / ((μ₀*γe)*D.M*W/4) ≤ normalizedEnvelope α (Hz / H_W) := by
  intro H_W
  have hr : Hz / H_W = 2*Hz / (α*D.M) := by unfold H_W; ring
  rw [hr]
  refine gilbert_limit (D := D) (A := A) (Φ := anisotropy Ku hm C hc hk)
    hh hp hg ha hH Ku (fun _ _ _ => rfl) ?_ he hx hw hv
  filter_upwards [win] with i hi
  have ev := Limits.evolution_of_regular (regular hh hi.1)
  exact ⟨hi.1,vanish_of_depth_even (D := D) hh ev hi.2 A _ μ₀⟩

end MicromagneticDynamicsLaw.Torque
