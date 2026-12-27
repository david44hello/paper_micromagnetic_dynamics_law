-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.LimitsTravel
public import MicromagneticDynamicsLaw.LimitsWeak

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Limits

open MeasureTheory Filter Topology Set Wall
open scoped RealInnerProductSpace


open Sharp Real MicromagneticDynamicsLaw.Fourier
open scoped NNReal

variable {Δ b c : ℝ} {e : Vec}

theorem canonical_vector (he : e 2 = 0) (Δ b x : ℝ) :
    HasDerivAt (canonical Δ b e)
      ((-(1/Δ)) • tangent (canonical Δ b e x) Walker.ez) x := by
  have hy := ((hasDerivAt_id' x).sub_const b).div_const Δ
  have hh := (((sech_deriv _).comp x hy).smul_const e).sub
    (((tanh_deriv _).comp x hy).smul_const Walker.ez)
  rw [tangent, axial_dot, canonical_axial he]
  apply hh.congr_deriv
  rw [sech_sq]
  simp only [canonical,sech]
  module

theorem canonical_ac (he : e 2 = 0) (hu : ‖e‖ = 1) (Δ b : ℝ) (j : Fin 3) (l r : ℝ) :
    AbsolutelyContinuousOnInterval (fun z => canonical Δ b e z j) l r := by
  have hl : LipschitzWith ‖(1/Δ : ℝ)‖₊ (canonical Δ b e) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun z => (canonical_vector he Δ b z).differentiableAt)
    intro z
    rw [(canonical_vector he Δ b z).deriv]
    have ht : ‖tangent (canonical Δ b e z) Walker.ez‖ ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [tangent_sq he hu, sech_sq]
      nlinarith [sq_nonneg (tanh ((z-b)/Δ))]
    have hh : ‖(-(1/Δ)) • tangent (canonical Δ b e z) Walker.ez‖ ≤ ‖(1/Δ : ℝ)‖ := by
      rw [norm_smul, norm_neg]
      exact mul_le_of_le_one_right (norm_nonneg _) ht
    exact_mod_cast hh
  let p : Vec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
  exact (p.lipschitzWith.comp hl).lipschitzOnWith.absolutelyContinuousOnInterval

theorem canonical_ends (he : e 2 = 0) (hΔ : 0 < Δ) (b : ℝ) :
    Tendsto (fun x => canonical Δ b e x 2) atBot (𝓝 1) ∧
    Tendsto (fun x => canonical Δ b e x 2) atTop (𝓝 (-1)) := by
  simp_rw [canonical_axial he, sub_eq_add_neg]
  constructor
  · have hh := (tendsto_atBot_add_const_right atBot (-b) (tendsto_id (α := ℝ))).atBot_div_const hΔ
    simpa only [Function.comp_def,id_eq,tanh_neg] using
      tanh_top.comp (tendsto_neg_atBot_atTop.comp hh)
  · have hh := (tendsto_atTop_add_const_right atTop (-b) (tendsto_id (α := ℝ))).atTop_div_const hΔ
    exact (tanh_top.comp hh).neg

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
  {T α s H δ τ : ℝ} {m : Path ν T}

variable {R : Noether.Reference ν} {J : Noether.TestSpace ν}

/-- A single sequence of difference quotients works on almost every
line and almost every point of that line. -/
theorem orbit_slopes {u v : Noether.Field ν}
    (hd : HasDerivAt (fun a => R.move a u) v 0) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝[≠] 0) ∧ ∀ᵐ y ∂ν, ∀ᵐ x,
      Tendsto (fun n => (a n)⁻¹ • (R.wall u (x + a n,y) - R.wall u (x,y))) atTop
        (𝓝 (v (x,y))) := by
  let f := fun a => R.move a u
  obtain ⟨a,ha,he⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hasDerivAt_iff_tendsto_slope.mp hd)).exists_seq_tendsto_ae'
  have heq (n : ℕ) : ∀ᵐ z ∂Noether.cyl ν, slope f 0 (a n) z =
      (a n)⁻¹ • (R.wall u (Noether.shift (a n) z) - R.wall u z) := by
    rw [slope_def_module, sub_zero]
    filter_upwards [Lp.coeFn_smul (a n)⁻¹ (f (a n) - f 0), Lp.coeFn_sub (f (a n)) (f 0),
      R.move_ae (a n) u] with z h1 h2 h3
    rw [h1,Pi.smul_apply,h2,Pi.sub_apply,← h3]
    simp only [f,Noether.Reference.move_zero,Noether.Reference.wall,add_sub_add_left_eq_sub]
  refine ⟨a,ha,?_⟩
  filter_upwards [Path.along he,Path.along (ae_all_iff.mpr heq)] with y hy hy'
  filter_upwards [hy,hy'] with x hx hx'
  exact hx.congr (fun n => hx' n)

/-- The weak derivative is forced by the a.e. formula. There is no
assumption of pointwise differentiability of the L² representative. -/
theorem Shaped.lines (hw : Shaped m Δ) (hΔ : 0 < Δ) (h : Evolution m R J) : Lines m := by
  filter_upwards [hw,h.slices,h.longitudinal] with t ht hs hd
  obtain ⟨a,ha,he⟩ := orbit_slopes hd
  filter_upwards [ht,he,Path.along hs.2.2.1,Path.along hs.2.2.2.1] with y hy hq hu hx
  obtain ⟨b,e,he1,he2,hb⟩ := hy
  have hu' : ∀ᵐ x, R.wall (m.u t) (x,y) = canonical Δ b e x := by
    filter_upwards [hu,hb] with x h1 h2
    exact h1.symm.trans h2
  have ht' (n : ℕ) : ∀ᵐ x, R.wall (m.u t) (x + a n,y) = canonical Δ b e (x + a n) :=
    (measurePreserving_add_right (volume : Measure ℝ) (a n)).quasiMeasurePreserving.ae hu'
  have hend := canonical_ends he2 hΔ b
  refine ⟨⟨canonical Δ b e,hb,canonical_unit he2 he1 Δ b,canonical_ac he2 he1 Δ b,
    ?_,hend.1,hend.2⟩⟩
  filter_upwards [hu',ae_all_iff.mpr ht',hq,hx] with x h0 hh hlim hx'
  have hv : HasDerivAt (fun z => canonical Δ b e (x+z))
      ((-(1/Δ)) • tangent (canonical Δ b e x) Walker.ez) 0 := by
    simpa only [Function.comp_def,add_zero,one_smul] using
      (canonical_vector he2 Δ b (x+0)).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add x)
  have hl := (hasDerivAt_iff_tendsto_slope.mp hv).comp ha
  have heq : m.G t 0 (x,y) = (-(1/Δ)) • tangent (canonical Δ b e x) Walker.ez := by
    apply tendsto_nhds_unique hlim
    apply hl.congr
    intro n
    simp only [Function.comp_apply,slope_def_module,sub_zero,add_zero,hh n,h0]
  intro j
  rw [hx',heq]
  exact canonical_dx he2 Δ b x j


/-- Translation determines the velocity and turns the force balance
into the unshifted power equality, with no dissipation hypothesis. -/
theorem Geometry.power_of_translation [IsFiniteMeasure ν] (g : Geometry m)
    (hb : s * m.phase + α * s * m.correlation = m.load H)
    (hp : m.p = (-c) • m.x) :
    m.speed = c ∧ α * s * m.dissipation = m.load H * m.speed := by
  have hA := g.area
  have hv : m.speed = c := by
    rw [Path.speed,Axis.velocity,hp,real_inner_smul_right,g.jump]
    field_simp
  have hz : m.phase = 0 := by
    rw [Path.phase,hp,real_inner_smul_right,real_inner_comm,m.q.orth,mul_zero]
  rw [hz,Path.correlation,hp,real_inner_smul_right,real_inner_self_eq_norm_sq] at hb
  refine ⟨hv,?_⟩
  rw [hv,Path.dissipation,hp,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination c * hb

/-- From the moving formula and the first-order equations alone.
The computed loss here uses zero shift, as on a window with unchanged
energy. All line data and phase alignment are consequences. -/
theorem Traveling.converse [IsFiniteMeasure ν] (hw : Traveling m Δ c) (hΔ : 0 < Δ)
    (ha : 0 < α) (hs : 0 < s) (hH : 0 < H) (h : Evolution m R J)
    (hz : m.axis.z = Walker.ez) (hb : s * m.phase + α * s * m.correlation = m.load H) :
    m.speed = c ∧ m.width = 2*Δ ∧ m.stiffness = 2*m.Sarea/Δ ∧
    m.phase = 0 ∧ m.p = (-c) • m.x ∧ loss m α s H 0 = 0 ∧
    Joint α s H m.Sarea m.stiffness m.width m.speed := by
  have hl := hw.shaped.lines hΔ h
  have g := h.geometry (hl.ends hz)
  have hp := hw.motion h
  have hd := (g.power_of_translation hb hp).2
  have hw' : Weak m α s H 0 := ⟨g,hb,by rw [sub_zero,hd]⟩
  obtain ⟨hv,hW,hP,hL,hj⟩ := hw.saturates hw' ha hs hH h hz hl.derivatives
  have hx := hw.shaped.residual h.positive hz hl.derivatives
  have hX : m.stiffness = 2*m.Sarea/Δ := by
    rw [Path.stiffness,hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      m.axis.axial_norm,← m.axis.width_formula m.Sarea h.area]
    change _ * (m.Sarea * m.width) = _
    rw [hW]
    field_simp
  exact ⟨hv,hW,hX,hP,hp,hL,hj⟩

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  {F : Noether.Film ν K} {J : Noether.TestSpace ν}

theorem regular_change (h : m.Regular F J) (hp : m.p = (-c) • m.x) : m.change F = 0 := by
  have he := Path.power h
  rw [hp,real_inner_smul_right,Path.noether h,mul_zero] at he
  exact (div_eq_zero_iff.mp he.symm).resolve_right h.positive.ne'

/-- For a regular driven solution the traveling formula gives all
the data for simultaneous saturation including zero energy change. -/
theorem regular_converse [IsFiniteMeasure ν] (ha : 0 < α) (hs : 0 < s) (hH : 0 < H)
    (h : m.Regular F J) (hz : m.axis.z = Walker.ez) (hd : m.Driven α 0 s 0 H 0 0)
    (hΔ : 0 < Δ) (hw : Traveling m Δ c) :
    m.change F = 0 ∧ m.speed = c ∧ m.width = 2*Δ ∧ m.stiffness = 2*m.Sarea/Δ ∧
    m.phase = 0 ∧ m.p = (-c) • m.x ∧ loss m α s H 0 = 0 ∧
    Joint α s H m.Sarea m.stiffness m.width m.speed := by
  have he := evolution_of_regular h
  have hl := hw.shaped.lines hΔ he
  have hb := (of_regular h (hl.ends hz) hH hd).1.force
  exact ⟨regular_change h (hw.motion he),hw.converse hΔ ha hs hH he hz hb⟩

end MicromagneticDynamicsLaw.Limits
