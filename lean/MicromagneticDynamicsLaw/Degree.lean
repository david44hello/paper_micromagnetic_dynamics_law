-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridgeFields
public import MicromagneticDynamicsLaw.DegreeRadial
public import MicromagneticDynamicsLaw.DegreeCell
public import MicromagneticDynamicsLaw.DegreePlane

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Degree
open MicromagneticDynamicsLaw.Dynamics

abbrev SpinVec := MicromagneticDynamicsLaw.Dynamics.Spin

/-!
# Theorem 1.3. Quantization of the layer charge

The planar degree formulas below are proved using the Pauli matrices and a
boundary phase estimate on squares, followed by a reduction of the periodic
case to the plane. For the three-dimensional statement, the evolution variable
in the area current becomes the depth. On the plane a radial test function
removes the lateral flux. On a periodic cell opposite fluxes cancel exactly.

The fixed-time results are `slab_degree` and `torus_degree`. Their conserved
versions are `theorem_1_3_slab` and `theorem_1_3_torus`. The result for the
dynamical field representation is `film_Q_integer`.
-/

/-! ## Planar degree formulas and spatial regularity -/

/-- The signed planar integral in the orientation (x,y). -/
def planarCharge (f : Plane → SpinVec) (U : Set Plane) : ℝ :=
  ∫ x in U, area f ex ey x

/-- Finite Dirichlet energy degree formula on the plane, with no limit assumption
at infinity. The proof uses a smooth eigenvector on each square and estimates
the phase around its boundary. -/
theorem plane_slice_degree (f : Plane → SpinVec) (hc : ContDiff ℝ 2 f)
    (hu : ∀ x, ‖f x‖ = 1) (hx : MemLp (D ex f) 2 volume) (hy : MemLp (D ey f) 2 volume) :
    ∃ k : ℤ, planarCharge f univ = (k : ℝ) := by
  simp only [planarCharge, setIntegral_univ]
  exact Hopf.integer hc hu hx hy

/-- Degree formula on an oriented rectangular torus. A smooth interpolation
to a constant adds regions with cancelling signed areas to one fundamental cell. -/
theorem torus_slice_degree (B : Box) (f : Plane → SpinVec)
    (hc : ContDiff ℝ 2 f) (hu : ∀ x, ‖f x‖ = 1)
    (hx : Function.Periodic f (B.b-B.a,0)) (hy : Function.Periodic f (0,B.d-B.c)) :
    ∃ k : ℤ, planarCharge f B.base = (k : ℝ) := by
  have H : Cell.Lift B f := ⟨hc,hu,hx,hy⟩
  obtain ⟨v,hv⟩ := Cell.pole H
  obtain ⟨k,hk⟩ := plane_slice_degree _ (Cell.capped_smooth H hv) (Cell.capped_unit H hv)
    (Cell.finite H hv ex) (Cell.finite H hv ey)
  rw [planarCharge, setIntegral_univ, Cell.integral_eq H hv] at hk
  exact ⟨k,hk⟩

/-- Positive thickness direction in the ambient coordinates (t,z,x,y). -/
def Z : Event := (0,1,0)

def slice (m : Event → SpinVec) (t z : ℝ) (x : Plane) := m (t,z,x)

/-- The spatial part of the derivative energy, at one physical time.
There are no plane-by-plane finiteness assumptions. -/
structure SpatialEnergy (m : Event → SpinVec) (h t : ℝ) : Prop where
  dx : MemLp (fun p => D X m (t,p)) 2 (volume.restrict (slab h))
  dy : MemLp (fun p => D Y m (t,p)) 2 (volume.restrict (slab h))
  dz : MemLp (fun p => D Z m (t,p)) 2 (volume.restrict (slab h))

/-! ## The current in the thickness direction -/

section
variable (u : Texture) (t : ℝ)

/-- Fix physical time and use z as the evolution variable. The auxiliary coordinate
is ignored, so averaging over a unit interval in it recovers the planar integral. -/
def depthFlow : Texture where
  m p := u.m (t,p.1,p.2.2)
  smooth := u.smooth.comp (f := fun p : Event => (t,p.1,p.2.2)) (by fun_prop)
  unit _ := u.unit _

theorem D_depthFlow (v p : Event) :
    D v (depthFlow u t).m p = D (0,v.1,v.2.2) u.m (t,p.1,p.2.2) := by
  have dh := hasFDerivAt_id (𝕜 := ℝ) p
  have dg := (hasFDerivAt_const (𝕜 := ℝ) t p).prodMk (dh.fst.prodMk dh.snd.snd)
  have du := (u.smooth.differentiable (by norm_num) (t,p.1,p.2.2)).hasFDerivAt
  exact congrArg (fun L : Event →L[ℝ] SpinVec => L v) (du.comp p dg).fderiv

theorem area_depthFlow (v w p : Event) :
    area (depthFlow u t).m v w p =
    area u.m (0,v.1,v.2.2) (0,w.1,w.2.2) (t,p.1,p.2.2) := by
  rw [area, D_depthFlow, D_depthFlow]
  rfl

theorem slice_smooth (z : ℝ) : ContDiff ℝ 2 (slice u.m t z) :=
  u.smooth.comp (f := fun x : Plane => (t,z,x)) (by fun_prop)

theorem D_slice (z : ℝ) (v x : Plane) :
    D v (slice u.m t z) x = D (0,0,v) u.m (t,z,x) := by
  have dg := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_prodMk_right z x)
  have du := (u.smooth.differentiable (by norm_num) (t,z,x)).hasFDerivAt
  exact congrArg (fun L : Plane →L[ℝ] SpinVec => L v) (du.comp x dg).fderiv

theorem area_slice (z : ℝ) (x : Plane) :
    area (slice u.m t z) ex ey x = area u.m X Y (t,z,x) := by
  rw [area, D_slice, D_slice]
  rfl

theorem q_depthFlow (z : ℝ) (p : Space) :
    (depthFlow u t).current.q (z,p) = area u.m X Y (t,z,p.2) :=
  area_depthFlow u t X Y (z,p)

/-- Fubini's theorem for the unit auxiliary interval. -/
theorem unit_integral (U : Set Plane) (f : Plane → ℝ) :
    (∫ p in layer 1 ×ˢ U, f p.2) = ∫ x in U, f x := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_snd,
    Measure.real, Measure.restrict_apply_univ, ← Measure.real, layer,
    volume_real_Icc_of_le (by norm_num)]
  norm_num

theorem charge_depthFlow (z : ℝ) (U : Set Plane) :
    (depthFlow u t).current.charge (volume.restrict (layer 1 ×ˢ U)) 1 z =
    planarCharge (slice u.m t z) U := by
  simp only [Current.charge, q_depthFlow, div_one, planarCharge, area_slice]
  exact unit_integral U (fun x => area u.m X Y (t,z,x))

end

/-! ## Integrability and thickness normalization -/

section
variable {h t : ℝ}

theorem slab_prod (h : ℝ) : volume.restrict (slab h) =
    (volume.restrict (layer h)).prod volume := by
  rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem unit_slab (f : Plane → ℝ) :
    (∫ p in slab 1, f p.2) = ∫ x, f x := by
  simpa only [slab, setIntegral_univ] using unit_integral univ f

theorem unit_integrable {f : Plane → ℝ} (hf : Integrable f) :
    IntegrableOn (fun p : Space => f p.2) (slab 1) := by
  rw [IntegrableOn, slab_prod, layer]
  exact hf.comp_snd _

/-- Inserting the auxiliary variable preserves integrability on the whole depth window. -/
theorem window_lift {f : Space → ℝ} (hf : Continuous f)
    (hi : Integrable f (volume.restrict (slab h))) :
    Integrable (fun p : Event => f (p.1,p.2.2)) (window 1 (-(h/2)) (h/2)) := by
  rw [slab_prod] at hi
  refine (integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))).mpr ⟨?_, ?_⟩
  · filter_upwards [hi.prod_right_ae] with z hz
    exact unit_integrable hz
  · convert! hi.integral_norm_prod_left using 1
    funext z
    exact unit_slab (fun x => ‖f (z,x)‖)

/-- Fubini for a squared norm supplies finite energy at almost every depth. -/
theorem ae_L2 {f : Space → SpinVec} (hc : Continuous f)
    (hf : MemLp f 2 (volume.restrict (slab h))) :
    ∀ᵐ z ∂volume.restrict (layer h), MemLp (fun x => f (z,x)) 2 volume := by
  rw [slab_prod, memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable] at hf
  filter_upwards [hf.prod_right_ae] with z hz
  exact (memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable
    (by fun_prop))).mpr hz

theorem layer_volume (hh : 0 < h) : volume.real (layer h) = h := by
  rw [layer, volume_real_Icc_of_le (by linarith)]
  ring

theorem layer_nonzero (hh : 0 < h) : volume.restrict (layer h) ≠ 0 := by
  intro hz
  have he := congrArg (fun μ : Measure ℝ => μ.real univ) hz
  simp only [Measure.real, Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply,
    ENNReal.toReal_zero] at he
  exact hh.ne' ((layer_volume hh).symm.trans he)

/-- A depth-independent planar charge integrates to the layer thickness times that charge. -/
theorem normalize (u : Texture) {q : ℝ} {U : Set Plane} (hh : 0 < h)
    (hi : IntegrableOn (fun p => area u.m X Y (t,p)) (layer h ×ˢ U))
    (hc : ∀ᵐ z ∂volume.restrict (layer h), planarCharge (slice u.m t z) U = q) :
    number u.m (volume.restrict (layer h ×ˢ U)) h t = q := by
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [number, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi]
  simp only [planarCharge, area_slice] at hc
  rw [integral_congr_ae hc, setIntegral_const, layer_volume hh, smul_eq_mul]
  field_simp

end

/-! ## The plane at finite total spatial energy -/

section
variable {u : Texture} {h t : ℝ}

theorem spatial_areas (A : SpatialEnergy u.m h t) :
    Integrable (fun p => area u.m X Y (t,p)) (volume.restrict (slab h)) ∧
    Integrable (fun p => area u.m Y Z (t,p)) (volume.restrict (slab h)) ∧
    Integrable (fun p => area u.m Z X (t,p)) (volume.restrict (slab h)) :=
  ⟨u.area_integrable (ρ := fun p => (t,p)) (by fun_prop) A.dx A.dy,
   u.area_integrable (ρ := fun p => (t,p)) (by fun_prop) A.dy A.dz,
   u.area_integrable (ρ := fun p => (t,p)) (by fun_prop) A.dz A.dx⟩

theorem depth_flux (A : SpatialEnergy u.m h t) :
    Integrable (depthFlow u t).current.jx (window 1 (-(h/2)) (h/2)) ∧
    Integrable (depthFlow u t).current.jy (window 1 (-(h/2)) (h/2)) := by
  obtain ⟨_,hx,hy⟩ := spatial_areas A
  have hc (v w : Event) : Continuous (fun p : Space => area u.m v w (t,p)) :=
    (smooth_area u.smooth _ _).continuous.comp (by fun_prop)
  constructor
  · exact (window_lift (hc Y Z) hx).congr
      (Eventually.of_forall fun p => (area_depthFlow u t Y T p).symm)
  · exact (window_lift (hc Z X) hy).congr
      (Eventually.of_forall fun p => (area_depthFlow u t T X p).symm)

theorem depth_q {z : ℝ} (hi : Integrable (fun x : Plane => area u.m X Y (t,z,x))) :
    IntegrableOn (fun p => (depthFlow u t).current.q (z,p)) (slab 1) := by
  simp only [q_depthFlow]
  exact unit_integrable hi

/-- The radial cutoff conservation law needs integrable densities only at the two chosen depths.
No integrability of individual intermediate planes enters this argument. -/
theorem compare_planes (A : SpatialEnergy u.m h t) {r s : ℝ}
    (hr : r ∈ layer h) (hs : s ∈ layer h)
    (hi : Integrable (fun x : Plane => area u.m X Y (t,r,x)))
    (hj : Integrable (fun x : Plane => area u.m X Y (t,s,x))) :
    planarCharge (slice u.m t r) univ = planarCharge (slice u.m t s) univ := by
  obtain ⟨hx,hy⟩ := depth_flux A
  rw [← charge_depthFlow, ← charge_depthFlow]
  rcases le_total s r with hsr | hrs
  · exact Radial.charge (depthFlow u t).current hsr (depth_q hj) (depth_q hi)
      (hx.mono_measure (window_mono hs.1 hr.2)) (hy.mono_measure (window_mono hs.1 hr.2))
  · exact (Radial.charge (depthFlow u t).current hrs (depth_q hi) (depth_q hj)
      (hx.mono_measure (window_mono hr.1 hs.2)) (hy.mono_measure (window_mono hr.1 hs.2))).symm

theorem ae_density (A : SpatialEnergy u.m h t) :
    ∀ᵐ z ∂volume.restrict (layer h), Integrable (fun x : Plane => area u.m X Y (t,z,x)) := by
  have hi := (spatial_areas A).1
  rw [slab_prod] at hi
  exact hi.prod_right_ae

theorem ae_energy (A : SpatialEnergy u.m h t) :
    ∀ᵐ z ∂volume.restrict (layer h),
      MemLp (D ex (slice u.m t z)) 2 volume ∧ MemLp (D ey (slice u.m t z)) 2 volume := by
  have hc (v : Event) : Continuous (fun p : Space => D v u.m (t,p)) :=
    (smooth_D u.smooth _).continuous.comp (by fun_prop)
  filter_upwards [ae_L2 (hc X) A.dx, ae_L2 (hc Y) A.dy] with z hx hy
  rw [funext (D_slice u t z ex), funext (D_slice u t z ey)]
  exact ⟨hx,hy⟩

/-- Every integrable plane has the same signed charge as the entire layer. -/
theorem plane_eq_number (hh : 0 < h) (A : SpatialEnergy u.m h t)
    {z : ℝ} (hz : z ∈ layer h)
    (hi : Integrable (fun x : Plane => area u.m X Y (t,z,x))) :
    planarCharge (slice u.m t z) univ = number u.m (volume.restrict (slab h)) h t := by
  refine (normalize u (U := univ) hh (spatial_areas A).1 ?_).symm
  filter_upwards [ae_restrict_mem (show MeasurableSet (layer h) from measurableSet_Icc),
    ae_density A] with r hr hi'
  exact compare_planes A hr hz hi' hi

end

/-! ## Periodic lifts -/

section
variable {u : Texture} {B : Box} {h : ℝ}

theorem depth_periodic (P : PeriodicCell u.m B) (t : ℝ) :
    PeriodicCell (depthFlow u t).m B := by
  refine ⟨P.width, P.height, ?_, ?_⟩
  · rintro ⟨z,r,x,y⟩
    simpa only [depthFlow, Prod.mk_add_mk, add_zero] using P.x (t,z,x,y)
  · rintro ⟨z,r,x,y⟩
    simpa only [depthFlow, Prod.mk_add_mk, add_zero] using P.y (t,z,x,y)

theorem slice_periodic {m : Event → SpinVec} (P : PeriodicCell m B) (t z : ℝ) :
    Function.Periodic (slice m t z) (B.b-B.a,0) ∧
    Function.Periodic (slice m t z) (0,B.d-B.c) := by
  constructor
  · rintro ⟨x,y⟩
    simpa only [slice, Prod.mk_add_mk, add_zero] using P.x (t,z,x,y)
  · rintro ⟨x,y⟩
    simpa only [slice, Prod.mk_add_mk, add_zero] using P.y (t,z,x,y)

theorem compare_cells (P : PeriodicCell u.m B) (t r s : ℝ) :
    planarCharge (slice u.m t r) B.base = planarCharge (slice u.m t s) B.base := by
  have hp := depth_periodic P t
  rw [← charge_depthFlow, ← charge_depthFlow]
  exact ((depthFlow u t).matches B hp.x hp.y).charge_conserved 1 r s

theorem cell_eq_number (hh : 0 < h) (P : PeriodicCell u.m B) (t z : ℝ) :
    planarCharge (slice u.m t z) B.base = number u.m (volume.restrict (B.cell h)) h t := by
  have hc : Continuous (fun p : Space => area u.m X Y (t,p)) :=
    (smooth_area u.smooth _ _).continuous.comp (by fun_prop)
  exact (normalize u hh (hc.continuousOn.integrableOn_compact (B.compact h))
    (Eventually.of_forall fun r => compare_cells P t r z)).symm

end

/-! ## Recovering the original magnetization on the closed slab -/

section
variable {m : Event → SpinVec} {h a b t : ℝ} {u : Texture} {B : Box}

theorem slice_agree (he : EqOn u.m m (cylinder h a b)) (ht : t ∈ Icc a b)
    {z : ℝ} (hz : z ∈ layer h) : slice u.m t z = slice m t z :=
  funext fun x => he (show (t,z,x) ∈ cylinder h a b from ⟨ht,hz,mem_univ x⟩)

theorem energy_extension (H : SmoothSlab m h a b) (he : EqOn u.m m (cylinder h a b))
    (ht : t ∈ Icc a b) (A : SpatialEnergy m h t) : SpatialEnergy u.m h t := by
  have heq (v : Event) : (fun p => D v m (t,p)) =ᵐ[volume.restrict (slab h)]
      fun p => D v u.m (t,p) :=
    ae_restrict_of_forall_mem (slab_measurable h) (fun _ hp => (H.agree_D he v ⟨ht,hp⟩).symm)
  exact ⟨A.dx.ae_eq (heq X), A.dy.ae_eq (heq Y), A.dz.ae_eq (heq Z)⟩

/-- The full measure set also carries the classical finite-energy planar map data. -/
theorem slab_slices (H : SmoothSlab m h a b) (ht : t ∈ Icc a b) (A : SpatialEnergy m h t) :
    ∀ᵐ z ∂volume.restrict (layer h),
      ContDiff ℝ 2 (slice m t z) ∧ (∀ x, ‖slice m t z x‖ = 1) ∧
      MemLp (D ex (slice m t z)) 2 volume ∧ MemLp (D ey (slice m t z)) 2 volume ∧
      Integrable (area (slice m t z) ex ey) ∧
      planarCharge (slice m t z) univ = number m (volume.restrict (slab h)) h t := by
  obtain ⟨u,he⟩ := H.extension
  have E := energy_extension H he ht A
  filter_upwards [ae_restrict_mem (show MeasurableSet (layer h) from measurableSet_Icc),
    ae_density E, ae_energy E] with z hz hi hxy
  rw [← slice_agree he ht hz, ← H.agree_number he (slab_measurable h) Subset.rfl ht]
  exact ⟨slice_smooth u t z, fun _ => u.unit _, hxy.1, hxy.2,
    by rw [funext (area_slice u t z)]; exact hi, plane_eq_number H.thickness E hz hi⟩

/-- Periodic cancellation gives equality with the layer charge at every depth. -/
theorem torus_slices (H : SmoothSlab m h a b) (ht : t ∈ Icc a b) (P : PeriodicCell m B)
    {z : ℝ} (hz : z ∈ layer h) :
    ContDiff ℝ 2 (slice m t z) ∧ (∀ x, ‖slice m t z x‖ = 1) ∧
    IntegrableOn (area (slice m t z) ex ey) B.base ∧
    planarCharge (slice m t z) B.base = number m (volume.restrict (B.cell h)) h t := by
  obtain ⟨u,he,hp⟩ := H.periodic_extension P
  rw [← slice_agree he ht hz, ← H.agree_number he (B.compact h).measurableSet (B.subset_slab h) ht]
  have hc := slice_smooth u t z
  exact ⟨hc, fun _ => u.unit _, (smooth_area hc ex ey).continuous.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc), cell_eq_number H.thickness hp t z⟩

/-- Theorem 1.3, plane. The normalized charge and almost every slice share a single integer. -/
theorem slab_degree
    (H : SmoothSlab m h a b) (ht : t ∈ Icc a b) (A : SpatialEnergy m h t) :
    ∃ k : ℤ, number m (volume.restrict (slab h)) h t = (k : ℝ) ∧
      ∀ᵐ z ∂volume.restrict (layer h), planarCharge (slice m t z) univ = (k : ℝ) := by
  have : NeZero (volume.restrict (layer h)) := ⟨layer_nonzero H.thickness⟩
  have hs := slab_slices H ht A
  obtain ⟨z,hc,hu,hx,hy,_,he⟩ := hs.exists
  obtain ⟨k,hk⟩ := plane_slice_degree _ hc hu hx hy
  have hq := he.symm.trans hk
  exact ⟨k, hq, hs.mono fun _ hz => hz.2.2.2.2.2.trans hq⟩

/-- Theorem 1.3, torus. No spatial integral estimates are required on a compact cell. -/
theorem torus_degree
    (H : SmoothSlab m h a b) (ht : t ∈ Icc a b) (P : PeriodicCell m B) :
    ∃ k : ℤ, number m (volume.restrict (B.cell h)) h t = (k : ℝ) ∧
      ∀ z ∈ layer h, planarCharge (slice m t z) B.base = (k : ℝ) := by
  have hz : 0 ∈ layer h := ⟨by linarith [H.thickness], by linarith [H.thickness]⟩
  obtain ⟨hc,hu,_,he⟩ := torus_slices H ht P hz
  obtain ⟨px,py⟩ := slice_periodic P t 0
  obtain ⟨k,hk⟩ := torus_slice_degree B _ hc hu px py
  have hq := he.symm.trans hk
  exact ⟨k, hq, fun _ h' => (torus_slices H ht P h').2.2.2.trans hq⟩

end

/-! ## Conserved integer charge for Theorem 1.3 -/

section
variable {m : Event → SpinVec} {h a b : ℝ} {B : Box}

/-- One time with finite vertical derivative energy suffices for a conserved integer
on the whole interval. At every time with that energy the planar charges agree a.e. -/
theorem theorem_1_3_slab
    (H : SmoothSlab m h a b) (A : FiniteEnergy m h a b)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hz : MemLp (fun p => D Z m (t₀,p)) 2 (volume.restrict (slab h))) :
    ∃ k : ℤ, ∀ t ∈ Icc a b, number m (volume.restrict (slab h)) h t = (k : ℝ) ∧
      (MemLp (fun p => D Z m (t,p)) 2 (volume.restrict (slab h)) →
        ∀ᵐ z ∂volume.restrict (layer h), planarCharge (slice m t z) univ = (k : ℝ)) := by
  obtain ⟨k,hk,_⟩ := slab_degree H ht₀ ⟨A.sliceX _ ht₀, A.sliceY _ ht₀, hz⟩
  refine ⟨k, fun t ht => ?_⟩
  have he := (H.conserved A ht).trans ((H.conserved A ht₀).symm.trans hk)
  refine ⟨he, fun hd => ?_⟩
  exact (slab_slices H ht ⟨A.sliceX _ ht, A.sliceY _ ht, hd⟩).mono fun _ hu =>
    hu.2.2.2.2.2.trans he

/-- On the torus the same integer works simultaneously at all times and depths. -/
theorem theorem_1_3_torus
    (H : SmoothSlab m h a b) (P : PeriodicCell m B) :
    ∃ k : ℤ, ∀ t ∈ Icc a b, number m (volume.restrict (B.cell h)) h t = (k : ℝ) ∧
      ∀ z ∈ layer h, planarCharge (slice m t z) B.base = (k : ℝ) := by
  obtain ⟨k,hk,_⟩ := torus_degree H (left_mem_Icc.mpr H.times.le) P
  refine ⟨k, fun t ht => ?_⟩
  have he := (H.periodic_conserved P ht).trans hk
  exact ⟨he, fun _ hz => (torus_slices H ht P hz).2.2.2.trans he⟩

open MicromagneticDynamicsLaw.Dynamics.Bridge

/-- Quantization of the charge used by the dynamical observables. The vertical
derivative is additional data only in the unbounded case and only at one time. -/
theorem film_Q_integer
    (F : Film) {t : ℝ} (ht : 0 ≤ t)
    (hz : F.S = slab F.h → MemLp (partialField F.m t Z) 2 F.μ) :
    ∃ k : ℤ, F.Q = (k : ℝ) ∧ ∀ s : ℝ, 0 ≤ s → number F.m F.μ F.h s = (k : ℝ) := by
  have H := F.smooth (t+1) (by linarith)
  have hu : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
  suffices hk : ∃ k : ℤ, number F.m F.μ F.h t = (k : ℝ) by
    obtain ⟨k,hk⟩ := hk
    have hq := (F.charge ht).symm.trans hk
    exact ⟨k, hq, fun _ hs => (F.charge hs).trans hq⟩
  unfold Film.μ
  rcases F.domain with ⟨e,ha⟩ | ⟨B,e,P⟩
  · have A := (ha _ H.times).1
    have hd := hz e
    unfold Film.μ at hd
    rw [e] at hd ⊢
    obtain ⟨k,hk,_⟩ := slab_degree H hu ⟨A.sliceX _ hu,A.sliceY _ hu,hd⟩
    exact ⟨k,hk⟩
  · rw [e]
    obtain ⟨k,hk,_⟩ := torus_degree H hu P
    exact ⟨k,hk⟩

end

/-! ## Nonzero signed example -/

/-- The periodic traveling texture has degree −1 on each plane, with the orientation
fixed by the order of the two spatial derivatives. -/
theorem traveling_negative (t z : ℝ) :
    planarCharge (slice Wave.traveling.m t z) Wave.cell.base = ((-1 : ℤ) : ℝ) := by
  have P : PeriodicCell Wave.traveling.m Wave.cell :=
    ⟨by simp [Wave.cell]; positivity, by simp [Wave.cell]; positivity,
      Wave.periodic_x, Wave.periodic_y⟩
  rw [cell_eq_number one_pos P, Int.cast_neg, Int.cast_one]
  exact Wave.charge t

/-! ## Textures on the infinite slab with a nonzero thickness derivative -/

namespace Shear

/-- Translate a plane texture by a distance depending linearly on depth. -/
def shift : Event →L[ℝ] Plane :=
  let S := ContinuousLinearMap.snd ℝ ℝ Space
  let x := (ContinuousLinearMap.snd ℝ ℝ Plane).comp S
  let z := (ContinuousLinearMap.fst ℝ ℝ Plane).comp S
  x + z.prod 0

theorem D_shift {f : Plane → SpinVec} (hf : ContDiff ℝ 2 f) (v p : Event) :
    D v (f ∘ shift) p = D (shift v) f (shift p) := by
  rw [D, fderiv_comp p (hf.differentiable (by norm_num) _) shift.differentiableAt,
      shift.fderiv]
  rfl

theorem square_shift {g : Plane → SpinVec} (hc : Continuous g) (hg : MemLp g 2 volume)
    (h t : ℝ) :
    MemLp (fun p => g (shift (t,p))) 2 (volume.restrict (slab h)) := by
  have hi := (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hg
  have hm : Continuous (fun p : Space => g (shift (t,p))) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, slab_prod, layer]
  refine (integrable_prod_iff (hm.norm.pow 2).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun z =>
      (measurePreserving_add_right volume ((z,0) : Plane)).integrable_comp_of_integrable hi
  · have he (z : ℝ) :
        (∫ x : Plane, ‖‖g (shift (t,z,x))‖ ^ 2‖) = ∫ x : Plane, ‖‖g x‖ ^ 2‖ :=
      integral_add_right_eq_self (fun x : Plane => ‖‖g x‖ ^ 2‖) (z,0)
    exact (integrable_const (μ := volume.restrict (Icc (-(h/2)) (h/2)))
      (∫ x : Plane, ‖‖g x‖ ^ 2‖)).congr (Eventually.of_forall fun z => (he z).symm)

/-- A signed charge realized by a finite-energy plane map. -/
def Realized (q : ℝ) : Prop :=
  ∃ f : Plane → SpinVec, ContDiff ℝ 2 f ∧ (∀ p, ‖f p‖ = 1) ∧
    MemLp (D ex f) 2 volume ∧ MemLp (D ey f) 2 volume ∧ planarCharge f univ = q

theorem negative : Realized (-1) := by
  let f := slice Wave.traveling.m 0 0
  have P : PeriodicCell Wave.traveling.m Wave.cell :=
    ⟨by simp [Wave.cell]; positivity, by simp [Wave.cell]; positivity,
      Wave.periodic_x, Wave.periodic_y⟩
  have H : Cell.Lift Wave.cell f :=
    ⟨slice_smooth Wave.traveling 0 0, fun _ => Wave.traveling.unit _,
      (slice_periodic P 0 0).1, (slice_periodic P 0 0).2⟩
  obtain ⟨v,hv⟩ := Cell.pole H
  refine ⟨_,Cell.capped_smooth H hv, Cell.capped_unit H hv,
    Cell.finite H hv ex, Cell.finite H hv ey,?_⟩
  rw [planarCharge, setIntegral_univ, Cell.integral_eq H hv]
  exact (traveling_negative 0 0).trans (by norm_num)

theorem positive : Realized 1 := by
  obtain ⟨f,hc,hu,hx,hy,hq⟩ := negative
  have hd (v : Plane) : D v (-f) = -D v f := by
    funext x
    rw [D, fderiv_neg]
    rfl
  refine ⟨-f,hc.neg,fun p => by simp [hu p],by rw [hd]; exact hx.neg,
    by rw [hd]; exact hy.neg,?_⟩
  have he : area (-f) ex ey = fun x => -area f ex ey x := by
    funext x
    rw [area, hd, hd, area, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, triple, triple,
      map_neg, map_neg]
    change _ * ⟪-f x, -(-spinCross (D ex f x) (D ey f x))⟫ = _
    rw [neg_neg, inner_neg_left, mul_neg]
  rw [planarCharge, he, integral_neg, ← planarCharge, hq, neg_neg]

/-- Shearing preserves the normalized layer charge, and a nonzero charge forces
the thickness derivative of this shear to be nonzero somewhere in the midplane. -/
theorem of_realized {q : ℝ} (hq : Realized q) (hn : q ≠ 0) :
    ∃ u : Texture, (∃ x : Plane, D Z u.m (0,0,x) ≠ 0) ∧
      ∀ h : ℝ, 0 < h → ∀ t : ℝ, SpatialEnergy u.m h t ∧
        number u.m (volume.restrict (slab h)) h t = q := by
  obtain ⟨f,hc,hu,hx,hy,he⟩ := hq
  let u : Texture := ⟨f ∘ shift,hc.comp shift.contDiff,fun p => hu _⟩
  have hz : shift Z = ex := by ext <;> simp [shift,Z,ex]
  have h₁ : shift X = ex := by ext <;> simp [shift,X,ex]
  have h₂ : shift Y = ey := by ext <;> simp [shift,Y,ey]
  have h₀ (t : ℝ) (x : Plane) : shift (t,0,x) = x := by ext <;> simp [shift]
  refine ⟨u,?_,?_⟩
  · by_contra! h
    have hd (x : Plane) : D ex f x = 0 := by
      have h' : D Z (f ∘ shift) (0,0,x) = 0 := h x
      rwa [D_shift hc, hz, h₀] at h'
    apply hn
    rw [← he]
    simp [planarCharge,area,hd,triple]
  intro h hh t
  have hs : SpatialEnergy u.m h t := by
    have hs' (v : Event) (hv : MemLp (D (shift v) f) 2 volume) :
        MemLp (fun p => D v u.m (t,p)) 2 (volume.restrict (slab h)) := by
      simp only [u,D_shift hc]
      exact square_shift (smooth_D hc _).continuous hv h t
    exact ⟨hs' X (h₁.symm ▸ hx), hs' Y (h₂.symm ▸ hy), hs' Z (hz.symm ▸ hx)⟩
  have hslice : slice u.m t 0 = f := by funext x; simp [slice,u,h₀]
  have hi := Hopf.integrable_area hc hu hx hy
  have hi' : Integrable (fun x : Plane => area u.m X Y (t,0,x)) := by
    rw [← funext (area_slice u t 0), hslice]
    exact hi
  have hm : (0:ℝ) ∈ layer h := ⟨by linarith, by linarith⟩
  exact ⟨hs, (plane_eq_number hh hs hm hi').symm.trans (by rw [hslice, he])⟩

end Shear

/-- Both signs occur on genuinely depth-dependent smooth textures, for every
positive thickness. The assertion concerns configurations only. -/
theorem signed_slab_examples {q : ℝ} (hq : q = -1 ∨ q = 1) :
    ∃ u : Texture, (∃ x : Plane, D Z u.m (0,0,x) ≠ 0) ∧
      ∀ h : ℝ, 0 < h → ∀ t : ℝ, SpatialEnergy u.m h t ∧
        number u.m (volume.restrict (slab h)) h t = q := by
  rcases hq with rfl | rfl
  · exact Shear.of_realized Shear.negative (by norm_num)
  · exact Shear.of_realized Shear.positive one_ne_zero


end MicromagneticDynamicsLaw.Degree
