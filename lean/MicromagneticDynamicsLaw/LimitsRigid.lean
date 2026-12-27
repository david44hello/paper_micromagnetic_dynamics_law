-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsTravel

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}

variable {R : Noether.Reference ν} {J : Noether.TestSpace ν} {c : ℝ}

def initialWidth (R : Noether.Reference ν) (u : Noether.Field ν) :=
  (∫ z, 1 - ⟪Walker.ez, R.wall u z⟫^2 ∂Noether.cyl ν) / ν.real univ

theorem width_density (m : Path ν T) :
    Integrable (fun z => 1 - ⟪m.axis.z, m.q.m z⟫ ^ 2) (filmMeasure T ν) := by
  apply (L2.integrable_inner (𝕜 := ℝ) m.axis.rot m.axis.rot).congr
  filter_upwards [m.axis.generator,m.q.unit] with z hr hu
  rw [hr,J_inner _ _ _ m.axis.unit,real_inner_self_eq_norm_sq,hu,one_pow,
    real_inner_comm m.axis.z (m.q.m z),sq]

/-- Rigid transport preserves the transverse mass at every window length. -/
theorem Evolution.rigid_width (h : Evolution m R J) (hz : m.axis.z = Walker.ez)
    (hp : m.p = (-c) • m.x) :
    m.width = initialWidth R (m.u 0) := by
  let f (z : ℝ × S) := 1 - ⟪Walker.ez,R.wall (m.u 0) z⟫ ^ 2
  rw [Path.width, Axis.width_integral, window_integral h.positive (width_density m)]
  have he : (∫ t in (0:ℝ)..T, ∫ z, 1 - ⟪m.axis.z,m.q.m (t,z)⟫^2 ∂Noether.cyl ν) =
      ∫ _t in (0:ℝ)..T, ∫ z, f z ∂Noether.cyl ν := by
    rw [intervalIntegral.integral_of_le h.positive.le,intervalIntegral.integral_of_le h.positive.le]
    apply integral_congr_ae
    filter_upwards [h.slices,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hi
    have hm := h.rigid hp (r := 0) ⟨le_rfl,h.positive.le⟩ ⟨hi.1.le,hi.2⟩
    refine Eq.trans (integral_congr_ae ?_) (Noether.integral_shift ν (-c*(t-0)) f)
    filter_upwards [ht.2.2.1,hm] with z h1 h2
    simp only [h1,h2,hz,f]
  rw [he,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_div_cancel_left₀ _ h.positive.ne']
  rfl

variable [IsFiniteMeasure ν]

/-- For rigid windows the measured speed equals the lower endpoint.
Here there is no hypothesis of zero energy change. -/
theorem Weak.rigid_profile (h : Weak m α s H δ)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) (hz : m.axis.z = Walker.ez)
    (hl : Lines m) (he : Evolution m R J) (hp : m.p = (-c) • m.x) :
    m.speed = ceilingSpeed α s H m.width ↔ Presented m R (m.width/2) c := by
  have hv := (h.rigid ha hs hH hp).2.2.1
  have hi : m.speed = ceilingSpeed α s H m.width ↔
      m.x = (-(1/(m.width/2))) • m.axis.axial := by
    rw [hv,speeds_eq_iff ha hs hH h.positive_pair.1 h.positive_pair.2, ← h.profile_min,
      profile_eq h.positive, sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg, neg_smul,
      show 1/(m.width/2) = 2/m.width by ring]
  rw [hi]
  exact ⟨fun hx => he.presented (hl.shaped h.positive hz (half_pos h.positive_pair.2) hx) hp,
    fun hw => (hw.traveling he).shaped.residual h.positive hz hl.derivatives⟩

variable {ι : Type*} {t : ι → ℝ} {M : ∀ i, Path ν (t i)} {l : Filter ι} [l.NeBot]
    {d : ι → ℝ} {X W V : ℝ} {u : Noether.Field ν}

/-- These are windows of a rigid translation of the same initial wall.
Each window has the limiting speed as its transport coefficient. -/
def RigidWindows (M : ∀ i, Path ν (t i)) (l : Filter ι) (R : Noether.Reference ν)
    (J : Noether.TestSpace ν) (u : Noether.Field ν) (V : ℝ) : Prop :=
  ∀ᶠ i in l, Evolution (M i) R J ∧ Lines (M i) ∧ (M i).axis.z = Walker.ez ∧
    (M i).u 0 = u ∧ (M i).p = (-V) • (M i).x

/-- For genuinely rigid global motion, limiting saturation is equivalent
to the exact moving tanh profile on the windows. This assertion uses the
common initial wall only for the constancy of the measured width. -/
theorem Means.rigid_exact (h : Means M l d α s H X W V 0)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) (hr : RigidWindows M l R J u V) :
    W = initialWidth R u ∧ V = floorSpeed α s H (ν.real univ) X ∧
    V / (H * W / (2*s) / α) = 4 * ν.real univ / (X * W) ∧
    4 * ν.real univ / (X * W) ≤ 1 ∧
    (V = ceilingSpeed α s H W ↔ ∀ᶠ i in l, Presented (M i) R (W/2) V) := by
  have hw : ∀ᶠ i in l, (M i).width = initialWidth R u := by
    filter_upwards [hr] with i hi
    obtain ⟨he,_,hz,hu,hp⟩ := hi
    rw [he.rigid_width hz hp,hu]
  have hw' := tendsto_nhds_unique h.width (tendsto_const_nhds.congr' (hw.mono fun _ hw0 => hw0.symm))
  obtain ⟨hv,hv',hb⟩ := h.rigid ha hs hH (hr.mono fun _ hi => ⟨V,hi.2.2.2.2⟩)
  refine ⟨hw',hv,hv',hb,?_⟩
  have hi : ∀ᶠ i in l, V = ceilingSpeed α s H W ↔ Presented (M i) R (W/2) V := by
    filter_upwards [hr,hw,h.windows] with i h1 h2 h3
    obtain ⟨he,hl,hz,_,hp⟩ := h1
    have heq := h3.rigid_profile ha hs hH hz hl he hp
    rw [(h3.rigid ha hs hH hp).1,h2,← hw'] at heq
    exact heq
  constructor
  · intro he
    exact hi.mono fun _ h' => h'.mp he
  · intro he
    obtain ⟨_,h1,h2⟩ := (hi.and he).exists
    exact h1.mpr h2


omit [l.NeBot] in
/-- Common initial data and rigid transport give convergence of all
the required observables, including stiffness and mean phase. -/
theorem RigidWindows.means (hr : RigidWindows M l R J u V)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : ∀ᶠ i in l, Weak (M i) α s H (d i)) (hd : Tendsto d l (𝓝 0)) :
    Means M l d α s H (2 * ν.real univ * H / (α*s*V)) (initialWidth R u) V 0 := by
  have hr' : ∀ᶠ i in l, (M i).speed = V ∧ (M i).phase = 0 ∧
      (M i).stiffness = 2 * ν.real univ * H / (α*s*V) ∧ (M i).width = initialWidth R u := by
    filter_upwards [hr,h] with i hi h'
    obtain ⟨he,_,hz,hu,hp⟩ := hi
    obtain ⟨hv,hp',hl,_⟩ := h'.rigid ha hs hH hp
    refine ⟨hv,hp',?_,by rw [he.rigid_width hz hp,hu]⟩
    have hX := h'.positive_pair.1
    have hA : 0 < ν.real univ := h'.area
    rw [← hv,hl, floorSpeed, Path.Sarea]
    field_simp
  exact ⟨h,hd,tendsto_const_nhds.congr' (hr'.mono fun _ hi => hi.2.1.symm),
    tendsto_const_nhds.congr' (hr'.mono fun _ hi => hi.2.2.1.symm),
    tendsto_const_nhds.congr' (hr'.mono fun _ hi => hi.2.2.2.symm),
    tendsto_const_nhds.congr' (hr'.mono fun _ hi => hi.1.symm)⟩

/-- One choice of center and azimuth for all windows, at every time
of each continuous representative. -/
def CommonProfile (M : ∀ i, Path ν (t i)) (l : Filter ι) (R : Noether.Reference ν)
    (u : Noether.Field ν) (Δ V : ℝ) : Prop :=
  ∃ b : S → ℝ, ∃ e : S → Vec, (∀ᵐ y ∂ν, ‖e y‖ = 1 ∧ e y 2 = 0) ∧
    (∀ᵐ y ∂ν, ∀ᵐ x, R.wall u (x,y) = Sharp.canonical Δ (b y) (e y) x) ∧
    ∀ᶠ i in l, ∀ r ∈ Icc 0 (t i), ∀ᵐ y ∂ν, ∀ᵐ x,
      R.wall ((M i).u r) (x,y) = Sharp.canonical Δ (b y + V*r) (e y) x

omit [IsFiniteMeasure ν] in
theorem RigidWindows.common (hr : RigidWindows M l R J u V) {Δ : ℝ} :
    (∀ᶠ i in l, Presented (M i) R Δ V) ↔ CommonProfile M l R u Δ V := by
  constructor
  · intro hw
    obtain ⟨i,hi,b,e,he,hb⟩ := (hr.and hw).exists
    have hu : ∀ᵐ y ∂ν, ∀ᵐ x, R.wall u (x,y) = Sharp.canonical Δ (b y) (e y) x := by
      simpa only [hi.2.2.2.1,mul_zero,add_zero] using hb 0 ⟨le_rfl,hi.1.positive.le⟩
    refine ⟨b,e,he,hu,?_⟩
    filter_upwards [hr] with j hj
    intro r hrt
    obtain ⟨hE,_,_,hu0,hp⟩ := hj
    have hR := hE.rigid hp (r := 0) ⟨le_rfl,hE.positive.le⟩ hrt
    rw [hu0,sub_zero] at hR
    filter_upwards [hu,Path.along hR] with y hy hy'
    have ha := (measurePreserving_add_right (volume : Measure ℝ) (-V*r)).quasiMeasurePreserving.ae hy
    filter_upwards [ha,hy'] with x hx hx'
    change R.wall u (x + -V*r,y) = Sharp.canonical Δ (b y) (e y) (x + -V*r) at hx
    rw [hx',Noether.shift_apply,hx]
    simp only [Sharp.canonical,show x + -V*r - b y = x - (b y + V*r) by ring]
  · rintro ⟨b,e,he,_,hw⟩
    exact hw.mono fun _ hi => ⟨b,e,he,hi⟩

/-- Rigid sub-Walker motion attains the quadratic and the envelope
together exactly for the common traveling profile. -/
theorem Means.rigid_subWalker (h : Means M l d α s H X W V 0)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) (hr : RigidWindows M l R J u V)
    {τ : ι → ℝ} {B cap : ℝ} (hrot : ∀ᶠ i in l, Rotation (M i) α s (τ i))
    (ht : Tendsto (fun i => τ i / (2 * ν.real univ * s)) l (𝓝 B))
    (hc : |B| ≤ cap) (hb : H * W / (2*s) ≤ α * cap) :
    (V = envelope α (H * W / (2*s)) cap ∧
      V^2 + (V - B)^2 / α^2 = H * W / (2*s) / α * V) ↔
      CommonProfile M l R u (W/2) V := by
  obtain ⟨_,hl,_,_,hw⟩ := h.rigid_exact ha hs hH hr
  rw [← hr.common, ← hw]
  constructor
  · rintro ⟨hv,_⟩
    rwa [ceiling_eq, ← show envelope α (H * W / (2*s)) cap = H * W / (2*s) / α by
      rw [envelope,ite_eq_left hb]]
  · intro hu
    have hv := (h.fixed_iff ha hs hH).mp ⟨hl,hu⟩
    have hj := (h.subWalker_iff ha hs hH hrot ht hc hb).mpr hv
    exact ⟨hj.2.1,hj.2.2.2⟩

end MicromagneticDynamicsLaw.Limits
