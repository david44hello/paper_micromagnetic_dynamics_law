-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsRigid
public import MicromagneticDynamicsLaw.LimitsWeak
public import MicromagneticDynamicsLaw.LimitsCanonical
public import MicromagneticDynamicsLaw.LimitsSlices

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace


/-! Theorems 1.2(a,e) on normalized film windows. The applied load
density H is μ₀ Mₛ H_z, so H / s is γ₀ H_z. A transverse direction is
represented by a horizontal unit vector. -/

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {J : Noether.TestSpace ν}

variable [IsFiniteMeasure ν]

omit [CompleteSpace K] in
/-- Weak finite-window version with a distributional gradient, time
derivative, oriented axial traces and the two weak field balances.
The energy shift vanishes. No zero-defect premise is required. -/
theorem weak_finite (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : Evolution m F.R J) (hz : m.axis.z = Walker.ez) (hl : m.Ends)
    (hb : s * m.phase + α * s * m.correlation = m.load H)
    (hd : Dissipates m F α s H) (he : m.change F = 0) (hp : m.phase = 0) :
    let lower := m.load H / (α*s*m.stiffness)
    let upper := H * m.width / (2*α*s)
    4*m.Sarea^2 ≤ m.stiffness * (m.Sarea * m.width) ∧
    lower ≤ m.speed ∧ m.speed ≤ upper ∧
    ((m.speed = lower ∧ m.speed = upper) ↔
      ∃ Δ c : ℝ, 0 < Δ ∧ Traveling m Δ c) ∧
    ((m.speed = lower ∧ m.speed = upper) ↔
      loss m α s H 0 = 0 ∧ m.p = (-m.speed) • m.x ∧ Presented m F.R (m.width/2) m.speed) := by
  have L := h.lines hz hl
  have hw := weak_of_energy (h.geometry hl) hH hb hd
  rw [shift,he,zero_div] at hw
  have hb' := hw.bracket ha hs hH hp
  exact ⟨hw.compatibility,hb'.1,hb'.2,hw.traveling_iff ha hs hH hp hz L h,
    hw.presented_iff ha hs hH hp hz L h⟩

/-- The regular equation and the natural condition supply the force
and power laws, including zero defect. The explicit moving profile
implies alignment even when phase was not separately prescribed. -/
theorem regular_finite (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : m.Regular F J) (hz : m.axis.z = Walker.ez) (hl : m.Ends)
    (hd : m.Driven α 0 s 0 H 0 0) (he : m.change F = 0) :
    loss m α s H 0 = 0 ∧
    ((m.phase = 0 ∧ m.speed = m.load H / (α*s*m.stiffness) ∧
      m.speed = H * m.width / (2*α*s)) ↔
      ∃ Δ c : ℝ, 0 < Δ ∧ Traveling m Δ c) := by
  have he' := evolution_of_regular h
  have L := he'.lines hz hl
  obtain ⟨hw,_,h0⟩ := of_regular h hl hH hd
  rw [he,zero_div] at hw h0
  exact ⟨h0,hw.exact_iff ha hs hH hz L he'⟩

variable {ι : Type*} {t : ι → ℝ} {M : ∀ i, Path ν (t i)} {l : Filter ι}
    {X W V : ℝ} {d : ι → ℝ}

omit [IsFiniteMeasure ν] [CompleteSpace K] in
/-- Physical energy shifts, force balance and the integrated dissipation
inequality give all inputs to the weak limit theorem. -/
theorem means_of_weak (hH : 0 < H)
    (h : ∀ᶠ i in l, Geometry (M i) ∧
      s * (M i).phase + α * s * (M i).correlation = (M i).load H ∧ Dissipates (M i) F α s H)
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0))
    (hp : Tendsto (fun i => (M i).phase) l (𝓝 0))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    Means M l (fun i => shift (M i) F H) α s H X W V 0 :=
  ⟨h.mono fun _ hi => weak_of_energy hi.1 hH hi.2.1 hi.2.2, shift_limit H he,hp,hx,hw,hv⟩

theorem means_of_regular (hH : 0 < H)
    (h : ∀ᶠ i in l, (M i).Regular F J ∧ (M i).Ends ∧ (M i).Driven α 0 s 0 H 0 0)
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0))
    (hp : Tendsto (fun i => (M i).phase) l (𝓝 0))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    Means M l (fun i => shift (M i) F H) α s H X W V 0 ∧
    ∀ᶠ i in l, Rotation (M i) α s (M i).torque ∧ loss (M i) α s H (shift (M i) F H) = 0 := by
  have h' := h.mono fun _ hi => of_regular hi.1 hi.2.1 hH hi.2.2
  exact ⟨⟨h'.mono fun _ hi => hi.1, shift_limit H he,hp,hx,hw,hv⟩,h'.mono fun _ hi => hi.2⟩

variable [l.NeBot]

/-- Theorem 1.2(e), including the physical residuals on any common
filter of windows. The upper number is the sub-Walker branch of the
envelope. The bracket itself needs no torque hypothesis. -/
theorem joint_limit (h : Means M l d α s H X W V 0)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) :
    let A := ν.real univ
    let Fz := 2*A*H
    let low := Fz / (α*s*X)
    let high := H*W / (2*α*s)
    4*A^2 ≤ X * (A*W) ∧ 0 < X ∧ 0 < W ∧ low ≤ V ∧ V ≤ high ∧
    ((V = low ∧ V = high) ↔
      Tendsto (fun i => (M i).speed - d i - (α*s/Fz)*(M i).dissipation) l (𝓝 0) ∧
      Tendsto d l (𝓝 0) ∧
      Tendsto (fun i => motion (M i) V) l (𝓝 0) ∧
      Tendsto (fun i => profile (M i) (2/W)) l (𝓝 0)) ∧
    ((V = low ∧ V = high) ↔
      Vanishing M l d (fun i => (M i).correlation / (M i).stiffness)
        (fun i => 2 / (M i).width) α s H) := by
  obtain ⟨hc,hX,hW⟩ := h.compatibility
  obtain ⟨hl,hu⟩ := h.bracket ha hs hH
  exact ⟨hc,hX,hW,hl,hu,h.fixed_iff ha hs hH,h.fitted_iff ha hs hH⟩

/-- Direct specialization to the unpinned pure-field equation on the
film. Sublinear internal energy change gives the shift limit, and the
defect already vanishes on each regular window. -/
theorem regular_limit (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : ∀ᶠ i in l, (M i).Regular F J ∧ (M i).Ends ∧ (M i).Driven α 0 s 0 H 0 0)
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0))
    (hp : Tendsto (fun i => (M i).phase) l (𝓝 0))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    let low := 2 * ν.real univ * H / (α*s*X)
    let high := H * W / (2*α*s)
    4 * (ν.real univ)^2 ≤ X * (ν.real univ * W) ∧ low ≤ V ∧ V ≤ high ∧
    ((V = low ∧ V = high) ↔
      Tendsto (fun i => motion (M i) V) l (𝓝 0) ∧
      Tendsto (fun i => profile (M i) (2/W)) l (𝓝 0)) := by
  have hm := (means_of_regular hH h he hp hx hw hv).1
  obtain ⟨hl,hu⟩ := hm.bracket ha hs hH
  refine ⟨hm.compatibility.1,hl,hu,?_⟩
  exact ⟨fun hj => ((hm.fixed_iff ha hs hH).mp hj).2.2,
    fun hz => (hm.joint_profile ha hs hH tendsto_const_nhds).mpr hz.2⟩


omit [l.NeBot] in
/-- On the finite sub-Walker branch the quadratic, envelope and
aligned lower endpoint agree precisely on the moving profiles. -/
theorem Weak.finite_subWalker_iff {R : Noether.Reference ν}
    (h : Weak m α s H 0) (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (he : Evolution m R J) (hz : m.axis.z = Walker.ez) (hp : m.phase = 0)
    (hrot : Rotation m α s τ) {cap : ℝ} (hb : H*m.width/(2*s) ≤ α*cap) :
    let b := H*m.width/(2*s)
    let r := τ/(2*m.Sarea*s)
    (m.speed = m.load H / (α*s*m.stiffness) ∧ m.speed = envelope α b cap ∧
      r = m.speed ∧ m.speed^2 + (m.speed-r)^2 / α^2 = b/α * m.speed) ↔
      ∃ Δ c : ℝ, 0 < Δ ∧ Traveling m Δ c := by
  intro b r
  have hj := h.traveling_iff ha hs hH hp hz (he.lines hz h.ends) he
  rw [← hj,Joint,ceiling_eq,envelope,ite_eq_left hb]
  constructor
  · exact fun hh => ⟨hh.1,hh.2.1⟩
  · rintro ⟨hl,hu⟩
    have hq := h.quadratic ha hs hrot
    rw [sub_zero,← hu] at hq
    have hz' : (m.speed-r)^2 ≤ 0 := by
      change m.speed ^ 2 + (m.speed-r)^2 / α^2 ≤ m.speed*m.speed at hq
      have hn : (m.speed-r)^2 / α^2 ≤ 0 := by linarith
      simpa using (div_le_iff₀ (by positivity : 0 < α^2)).mp hn
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz' (sq_nonneg _)))
    refine ⟨hl,hu,heq.symm,?_⟩
    change m.speed^2 + (m.speed-r)^2 / α^2 = H*m.width/(2*s)/α * m.speed
    rw [← hu,← heq,sub_self,zero_pow (by decide),zero_div,add_zero,sq]

omit [l.NeBot] in
/-- For a regular solution even the zero energy change on the
saturation side follows from the moving formula in the converse. -/
theorem regular_exact (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : m.Regular F J) (hz : m.axis.z = Walker.ez) (hl : m.Ends)
    (hd : m.Driven α 0 s 0 H 0 0) :
    (m.change F = 0 ∧ m.phase = 0 ∧
      m.speed = m.load H / (α*s*m.stiffness) ∧ m.speed = H * m.width / (2*α*s)) ↔
      ∃ Δ c : ℝ, 0 < Δ ∧ Traveling m Δ c := by
  constructor
  · rintro ⟨he,hj⟩
    exact (regular_finite ha hs hH h hz hl hd he).2.mp hj
  · rintro ⟨_,_,hΔ,hw⟩
    obtain ⟨he,_,_,_,hp,_,_,hj⟩ := regular_converse ha hs hH h hz hd hΔ hw
    exact ⟨he,hp,hj⟩

omit [CompleteSpace K] in
/-- Direct weak version with the actual internal energy change. The
given gradient and time derivative provide the tangencies. -/
theorem weak_limit (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : ∀ᶠ i in l, Evolution (M i) F.R J ∧ (M i).Ends ∧
      s * (M i).phase + α * s * (M i).correlation = (M i).load H ∧ Dissipates (M i) F α s H)
    (he : Tendsto (fun i => (M i).change F / t i) l (𝓝 0))
    (hp : Tendsto (fun i => (M i).phase) l (𝓝 0))
    (hx : Tendsto (fun i => (M i).stiffness) l (𝓝 X))
    (hw : Tendsto (fun i => (M i).width) l (𝓝 W))
    (hv : Tendsto (fun i => (M i).speed) l (𝓝 V)) :
    let A := ν.real univ
    let low := 2*A*H / (α*s*X)
    let high := H*W / (2*α*s)
    4*A^2 ≤ X * (A*W) ∧ low ≤ V ∧ V ≤ high ∧
    ((V = low ∧ V = high) ↔
      Vanishing M l (fun i => shift (M i) F H) (fun _ => V) (fun _ => 2/W) α s H) := by
  have hm := means_of_weak hH
    (h.mono fun _ hi => ⟨hi.1.geometry hi.2.1,hi.2.2⟩) he hp hx hw hv
  obtain ⟨hl,hu⟩ := hm.bracket ha hs hH
  exact ⟨hm.compatibility.1,hl,hu,hm.fixed_iff ha hs hH⟩

/-- A single initial wall, rigid on every sufficiently long window.
The limit hypotheses on phase, speed, energy rate, stiffness and width
are consequences here. -/
theorem regular_rigid {u : Noether.Field ν} (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : ∀ᶠ i in l, (M i).Regular F J ∧ (M i).Ends ∧ (M i).Driven α 0 s 0 H 0 0 ∧
      (M i).axis.z = Walker.ez ∧ (M i).u 0 = u ∧ (M i).p = (-V) • (M i).x) :
    let A := ν.real univ
    let D := 2*A*H / (α*s*V)
    let W₀ := initialWidth F.R u
    Means M l (fun i => shift (M i) F H) α s H D W₀ V 0 ∧
    (∀ᶠ i in l, (M i).change F = 0) ∧
    V = 2*A*H / (α*s*D) ∧ V / (H*W₀/(2*s)/α) = 4*A/(D*W₀) ∧
    4*A/(D*W₀) ≤ 1 ∧
    (V = H*W₀/(2*α*s) ↔ CommonProfile M l F.R u (W₀/2) V) := by
  have hr : RigidWindows M l F.R J u V := by
    filter_upwards [h] with i hi
    obtain ⟨h1,h2,_,hz,hu,hp⟩ := hi
    have he := evolution_of_regular h1
    exact ⟨he,he.lines hz h2,hz,hu,hp⟩
  have he := h.mono fun _ hi => regular_change hi.1 hi.2.2.2.2.2
  have hs' : Tendsto (fun i => shift (M i) F H) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with i hi
    rw [shift,hi,zero_div]
  have hm := hr.means ha hs hH
    (h.mono fun _ hi => (of_regular hi.1 hi.2.1 hH hi.2.2.1).1) hs'
  obtain ⟨_,hl,hv,hb,hi⟩ := hm.rigid_exact ha hs hH hr
  exact ⟨hm,he,hl,hv,hb,hi.trans hr.common⟩

end MicromagneticDynamicsLaw.Limits
