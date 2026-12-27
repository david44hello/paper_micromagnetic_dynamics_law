-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.TorqueAverage

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Torque

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

open Noether

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Film ν K} {J : TestSpace ν} {T s γ α Hz : ℝ} {m : Path ν T}

/-- The physical axial load per twice the cross-sectional area. -/
def load (F : Film ν K) (Hz : ℝ) := F.μ₀ * F.M * Hz

omit [CompleteSpace K] in
theorem Material.load_pos (p : Material F s γ) (hh : 0 < Hz) : 0 < load F Hz :=
  mul_pos (mul_pos p.mu p.saturation) hh

omit [CompleteSpace K] in
theorem Material.scale_width (p : Material F s γ) (Hz W : ℝ) :
    load F Hz * W / (2*s) = γ * Hz * W / 2 := by
  have hs := p.spin
  rw [load, ← p.scale]
  field_simp

/-- Common finite-window data for weak and regular field-only solutions.
The two weak balances use the physical force and the derivative of the
spin-rotation orbit. -/
structure Window (m : Path ν T) (F : Film ν K) (J : TestSpace ν) (α s Hz : ℝ) : Prop where
  evolution : Limits.Evolution m F.R J
  axis : m.axis.z = DMI.z
  weak : Limits.Weak m α s (load F Hz) (Limits.shift m F (load F Hz))
  rotation : Limits.Rotation m α s (meanTorque m F)

omit [CompleteSpace K] in
theorem of_weak (h : Limits.Evolution m F.R J) (hz : m.axis.z = DMI.z) (he : m.Ends)
    (hp : 0 < load F Hz)
    (hf : s * m.phase + α * s * m.correlation = m.load (load F Hz))
    (hd : Limits.Dissipates m F α s (load F Hz))
    (hr : Limits.Rotation m α s (meanTorque m F)) :
    Window m F J α s Hz :=
  ⟨h,hz,Limits.weak_of_energy (h.geometry he) hp hf hd,hr⟩

theorem of_regular [IsFiniteMeasure ν] (h : m.Regular F J) (hz : m.axis.z = DMI.z)
    (he : m.Ends) (hp : 0 < load F Hz)
    (hd : m.Driven α 0 s 0 (load F Hz) 0 0) :
    Window m F J α s Hz := by
  obtain ⟨hw,hr,_⟩ := Limits.of_regular h he hp hd
  rw [torque_eq h hz] at hr
  exact ⟨Limits.evolution_of_regular h,hz,hw,hr⟩

def crossRate (m : Path ν T) (F : Film ν K) (s : ℝ) :=
  rate m s (fun t => termII F (m.u t))

theorem crossRate_zero (s : ℝ)
    (hc : ∀ᵐ t ∂volume.restrict (Ioc 0 T), termII F (m.u t) = 0) :
    crossRate m F s = 0 := by
  rw [crossRate, rate, integral_eq_zero_of_ae hc, zero_div, zero_div]

/-- Theorems 1.2(a,b). The exact finite root uses the measured energy
change, with either sign, and the cap from the same window. -/
theorem finite [IsFiniteMeasure ν] (p : Material F s γ) (ha : 0 < α) (hh : 0 < Hz)
    (h : Window m F J α s Hz) (hu : Axial F.Φ) (hi : F.Di = 0) (hb : F.Db = 0)
    (hc : crossRate m F s = 0) :
    let d := Limits.shift m F (load F Hz)
    let b := γ * Hz * m.width / 2
    let cap := γ * F.M * m.width / 4
    let r := meanTorque m F / (2 * m.Sarea * s)
    |r| ≤ cap ∧ m.speed^2 + (m.speed-r)^2 / α^2 ≤ b / α * (m.speed-d) ∧
    m.speed ≤ FiniteRoot.upper α b cap d ∧
    IsGreatest (FiniteRoot.allowed α b cap d) (FiniteRoot.upper α b cap d) := by
  have ht := mean_cap p h.evolution h.axis hu hi hb hc
  have hq := h.weak.quadratic ha p.spin h.rotation
  have hv := h.weak.upper ha p.spin (p.load_pos hh) h.rotation ht
  dsimp only at hv
  rw [p.scale_width] at hq hv
  exact ⟨ht,hq,hv⟩

variable {ι : Type*} {t : ι → ℝ} {M : ∀ i, Path ν (t i)} {l : Filter ι} [l.NeBot]
  {W V B X : ℝ}

/-- Even a cross term that vanishes only in the limit suffices.
Neither stiffness nor phase convergence is needed for this conclusion. -/
theorem limit (p : Material F s γ) (ha : 0 < α) (hh : 0 < Hz)
    (hu : Axial F.Φ) (hi : F.Di = 0) (hb : F.Db = 0)
    (h : ∀ᶠ i in l, Window (M i) F J α s Hz)
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V))
    (ht : Tendsto (fun i => meanTorque (M i) F / (2 * ν.real univ * s)) l (𝓝 B))
    (hc : Tendsto (fun i => crossRate (M i) F s) l (𝓝 0)) :
    |B| ≤ γ * F.M * W / 4 ∧
    V^2 + (V-B)^2 / α^2 ≤ γ * Hz * W / 2 / α * V ∧
    0 ≤ V ∧ V ≤ envelope α (γ * Hz * W / 2) (γ * F.M * W / 4) := by
  have hcap : |B| ≤ γ * F.M * W / 4 := by
    have hb' := (ht.sub hc).abs
    rw [sub_zero] at hb'
    apply le_of_tendsto_of_tendsto hb' ((hw.const_mul (γ * F.M)).div_const 4)
    filter_upwards [h] with i h'
    have hf := (mean_split h'.evolution hu hi hb s).2
    change |meanTorque (M i) F / (2 * (M i).Sarea * s) - crossRate (M i) F s| ≤ _
    rw [hf, crossRate, add_sub_cancel_right]
    exact (termI_average p h'.evolution h'.axis).2
  have v := Limits.weak_capacity_limit (M := M) ha p.spin (p.load_pos hh)
    (h.mono fun _ h' => ⟨h'.weak,h'.rotation⟩) (Limits.shift_limit _ he) hw hv ht hcap
  rw [p.scale_width] at v
  exact ⟨hcap,v⟩

end MicromagneticDynamicsLaw.Torque
