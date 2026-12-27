-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsExtension

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace MicromagneticDynamicsLaw.Dynamics

/-! ## Matching fluxes and the two seam terms -/

section

/-- On opposite faces the corresponding normal components agree. -/
structure Matching (J : Current) (B : Box) : Prop where
  x : ∀ t z y, J.jx (t,z,B.b,y) = J.jx (t,z,B.a,y)
  y : ∀ t z x, J.jy (t,z,x,B.d) = J.jy (t,z,x,B.c)

theorem Texture.matches (u : Texture) (B : Box)
    (hx : Function.Periodic u.m (0,0,B.b-B.a,0))
    (hy : Function.Periodic u.m (0,0,0,B.d-B.c)) :
    Matching u.current B where
  x t z y := by
    have h := periodic_area hx Y T (t,z,B.a,y)
    simpa [Prod.mk_add_mk, current] using h
  y t z x := by
    have h := periodic_area hy T X (t,z,x,B.c)
    simpa [Prod.mk_add_mk, current] using h

def Box.faceX (B : Box) (h : ℝ) (J : Current) (t : ℝ) :=
  ∫ z in layer h, ∫ y in Icc B.c B.d, J.jx (t,z,B.b,y)

def Box.faceY (B : Box) (h : ℝ) (J : Current) (t : ℝ) :=
  ∫ z in layer h, ∫ x in Icc B.a B.b, J.jy (t,z,x,B.d)

variable {J : Current} {B : Box}

/-- Constant increments of the test function across a cell multiply the seam fluxes. -/
theorem Matching.weighted (hp : Matching J B) (h : ℝ) {w : Plane → ℝ}
    (hw : ContDiff ℝ 1 w) (a b : ℝ)
    (dx : ∀ y, w (B.b,y) - w (B.a,y) = a)
    (dy : ∀ x, w (x,B.d) - w (x,B.c) = b) (t : ℝ) :
    HasDerivAt (J.moment (volume.restrict (B.cell h)) w)
      ((∫ p in B.cell h, J.source w (t,p)) - a * B.faceX h J t - b * B.faceY h J t) t := by
  have hx : B.jumpX h (lift w * J.jx) t = a * B.faceX h J t := by
    simp only [Box.jumpX, Pi.mul_apply, lift, ← hp.x, ← sub_mul, dx, integral_const_mul, Box.faceX]
  have hy : B.jumpY h (lift w * J.jy) t = b * B.faceY h J t := by
    simp only [Box.jumpY, Pi.mul_apply, lift, ← hp.y, ← sub_mul, dy, integral_const_mul, Box.faceY]
  rw [← hx, ← hy]
  exact J.cell_law B h hw t

theorem Matching.charge_conserved (hp : Matching J B) (h s t : ℝ) :
    J.charge (volume.restrict (B.cell h)) h s =
    J.charge (volume.restrict (B.cell h)) h t := by
  have hd (r : ℝ) : HasDerivAt
      (J.moment (volume.restrict (B.cell h)) (fun _ => 1)) 0 r := by
    simpa only [J.source_one, Pi.zero_apply, integral_zero, zero_mul, sub_zero] using
      hp.weighted h (w := fun _ => 1) contDiff_const 0 0 (fun _ => sub_self _)
        (fun _ => sub_self _) r
  rw [J.charge_moment, J.charge_moment,
    is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t]

/-- The single-cell x moment has the negative seam contribution at the right face. -/
theorem Matching.seam_x (hp : Matching J B) (h t : ℝ) :
    HasDerivAt (J.moment (volume.restrict (B.cell h)) Prod.fst)
      ((J.flux (volume.restrict (B.cell h)) t).1 - (B.b-B.a) * B.faceX h J t) t := by
  simpa only [J.source_x, zero_mul, sub_zero, Current.flux] using
    hp.weighted h contDiff_fst (B.b-B.a) 0 (fun _ => rfl) (fun _ => sub_self _) t

theorem Matching.seam_y (hp : Matching J B) (h t : ℝ) :
    HasDerivAt (J.moment (volume.restrict (B.cell h)) Prod.snd)
      ((J.flux (volume.restrict (B.cell h)) t).2 - (B.d-B.c) * B.faceY h J t) t := by
  simpa only [J.source_y, zero_mul, sub_zero, Current.flux] using
    hp.weighted h contDiff_snd 0 (B.d-B.c) (fun _ => sub_self _) (fun _ => rfl) t

end

/-! ## Unfolding and independence of the chosen cell -/

section

/-- Fluxes through the chosen right and upper seams, weighted by the two periods. -/
def Box.seam (B : Box) (h : ℝ) (J : Current) (t : ℝ) : Plane :=
  ((B.b-B.a) * B.faceX h J t, (B.d-B.c) * B.faceY h J t)

theorem Box.seam_cont (B : Box) (h : ℝ) (J : Current) : Continuous (B.seam h J) := by
  have hx := J.cx.continuous
  have hy := J.cy.continuous
  have hc : Continuous (B.faceX h J) := by
    apply continuous_parametric_integral_of_continuous
      (f := fun t z => ∫ y in Icc B.c B.d, J.jx (t,z,B.b,y)) _ isCompact_Icc
    exact continuous_parametric_integral_of_continuous
      (f := fun p : ℝ × ℝ => fun y => J.jx (p.1,p.2,B.b,y))
      (by unfold Function.uncurry; fun_prop) isCompact_Icc
  have hd : Continuous (B.faceY h J) := by
    apply continuous_parametric_integral_of_continuous
      (f := fun t z => ∫ x in Icc B.a B.b, J.jy (t,z,x,B.d)) _ isCompact_Icc
    exact continuous_parametric_integral_of_continuous
      (f := fun p : ℝ × ℝ => fun x => J.jy (p.1,p.2,x,B.d))
      (by unfold Function.uncurry; fun_prop) isCompact_Icc
  exact (continuous_const.mul hc).prodMk (continuous_const.mul hd)

/-- Add the accumulated seam crossings to the moment computed in a fixed cell. -/
def Box.unfolded (B : Box) (h : ℝ) (J : Current) (s t : ℝ) : Plane :=
  J.dipole (volume.restrict (B.cell h)) t + ∫ r in s..t, B.seam h J r

variable {B : Box} {J : Current}

theorem Matching.dipole_derivative (hp : Matching J B) (h t : ℝ) :
    HasDerivAt (J.dipole (volume.restrict (B.cell h)))
      (J.flux (volume.restrict (B.cell h)) t - B.seam h J t) t :=
  (hp.seam_x h t).prodMk (hp.seam_y h t)

/-- Both seam terms cancel exactly after unfolding. -/
theorem Matching.unfolded_derivative (hp : Matching J B) (h s t : ℝ) :
    HasDerivAt (B.unfolded h J s) (J.flux (volume.restrict (B.cell h)) t) t := by
  have he := (hp.dipole_derivative h t).add
    (((B.seam_cont h J).integral_hasStrictDerivAt s t).hasDerivAt)
  rw [sub_add_cancel] at he
  exact he

theorem Matching.center_derivative (hp : Matching J B) {h Q : ℝ}
    (hh : 0 < h) (hQ : Q ≠ 0) (s t : ℝ) :
    HasDerivAt (fun r => (h*Q)⁻¹ • B.unfolded h J s r)
      (J.guiding (volume.restrict (B.cell h)) h Q t) t ∧
    HasDerivAt (B.unfolded h J s)
      ((h*Q) • J.guiding (volume.restrict (B.cell h)) h Q t) t := by
  constructor
  · exact (hp.unfolded_derivative h s t).const_smul ((h*Q)⁻¹)
  · rw [← J.flux_guiding _ hh hQ]
    exact hp.unfolded_derivative h s t

/-- Integration over one period is independent of the starting point. -/
theorem integral_shift {f : ℝ → ℝ} (hf : Continuous f) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hl : d-c = b-a) (hp : Function.Periodic f (b-a)) :
    (∫ x in Icc a b, f x) = ∫ x in Icc c d, f x := by
  let F := fun x : ℝ => ∫ r in (0:ℝ)..x, f r
  have hF (x : ℝ) : HasDerivAt F (f x) x := (hf.integral_hasStrictDerivAt _ _).hasDerivAt
  have he (x : ℝ) : HasDerivAt (fun s => F (s+(b-a)) - F s) 0 x := by
    have e := ((hF (x+(b-a))).comp x ((hasDerivAt_id' x).add_const (b-a))).sub (hF x)
    simpa only [Function.comp_def, hp x, mul_one, sub_self] using! e
  have e := is_const_of_deriv_eq_zero (fun r => (he r).differentiableAt) (fun r => (he r).deriv) a c
  rw [integral_partial hab hF hf, integral_partial hcd hF hf]
  simpa only [show a+(b-a) = b by ring, show c+(b-a) = d by linarith] using e

theorem Box.planar_slice (B : Box) {f : Plane → ℝ} (hf : Continuous f) :
    (∫ p in B.base, f p) = ∫ x in Icc B.a B.b, ∫ y in Icc B.c B.d, f (x,y) := by
  have hi := hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact B.base) (μ := volume)
  unfold IntegrableOn at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [base, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hi]

theorem Box.periodic_integral (B C : Box) (h t : ℝ) {f : Event → ℝ} (hf : Continuous f)
    (lx : C.b-C.a = B.b-B.a) (ly : C.d-C.c = B.d-B.c)
    (hx : Function.Periodic f (0,0,B.b-B.a,0)) (hy : Function.Periodic f (0,0,0,B.d-B.c)) :
    (∫ p in B.cell h, f (t,p)) = ∫ p in C.cell h, f (t,p) := by
  have hc : Continuous (fun p : Space => f (t,p)) := by fun_prop
  rw [B.slice h hc, C.slice h hc]
  apply integral_congr_ae
  filter_upwards with z
  have hd : Continuous (fun p : Plane => f (t,z,p)) := by fun_prop
  rw [B.planar_slice hd, C.planar_slice hd]
  have hI : Continuous (fun x => ∫ y in Icc B.c B.d, f (t,z,x,y)) :=
    continuous_parametric_integral_of_continuous (f := fun x y => f (t,z,x,y)) hd isCompact_Icc
  have hp : Function.Periodic (fun x => ∫ y in Icc B.c B.d, f (t,z,x,y)) (B.b-B.a) := by
    intro x
    apply integral_congr_ae
    filter_upwards with y
    simpa [Prod.mk_add_mk] using hx (t,z,x,y)
  rw [integral_shift hI B.hx C.hx lx hp]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_shift (by fun_prop) B.hy C.hy ly
  intro y
  simpa [Prod.mk_add_mk] using hy (t,z,x,y)

theorem Texture.guiding_cell_independent (u : Texture) (B C : Box) (h Q t : ℝ)
    (lx : C.b-C.a = B.b-B.a) (ly : C.d-C.c = B.d-B.c)
    (hx : Function.Periodic u.m (0,0,B.b-B.a,0))
    (hy : Function.Periodic u.m (0,0,0,B.d-B.c)) :
    u.current.charge (volume.restrict (B.cell h)) h t =
      u.current.charge (volume.restrict (C.cell h)) h t ∧
    u.current.guiding (volume.restrict (B.cell h)) h Q t =
      u.current.guiding (volume.restrict (C.cell h)) h Q t := by
  have he (v w : Event) := B.periodic_integral C h t (smooth_area u.smooth v w).continuous
    lx ly (periodic_area hx v w) (periodic_area hy v w)
  simp only [Current.charge, Current.guiding, Current.flux, current, he, and_self]

end

/-! ## Preservation of periodicity in the extension -/

section

/-- Two independent planar periods of the lifted magnetization. -/
structure PeriodicCell (m : Event → Spin) (B : Box) : Prop where
  width : B.a < B.b
  height : B.c < B.d
  x : Function.Periodic m (0,0,B.b-B.a,0)
  y : Function.Periodic m (0,0,0,B.d-B.c)

variable {m : Event → Spin} {h a b : ℝ} {B : Box}

theorem periodic_good {v p : Event} (hp : Function.Periodic m v) (hg : p - v ∈ good m) :
    p ∈ good m := by
  have he : m ∘ (fun q => q - v) = m := funext hp.sub_eq
  constructor
  · have hh := hg.1.comp p (show ContDiffAt ℝ 2 (fun q => q-v) p by fun_prop)
    rw [he] at hh
    exact hh
  · rw [← hp.sub_eq p]
    exact hg.2

theorem PeriodicCell.all_good (P : PeriodicCell m B) {t z : ℝ}
    (hg : ∀ q ∈ B.base, (t,z,q) ∈ good m) (x y : ℝ) : (t,z,x,y) ∈ good m := by
  obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico (sub_pos.mpr P.width) x B.a
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico (sub_pos.mpr P.height) y B.c
  rw [add_sub_cancel] at hi hj
  apply periodic_good (P.x.zsmul i)
  apply periodic_good (P.y.zsmul j)
  have he : (t,z,x,y) - i • ((0,0,B.b-B.a,0) : Event) - j • ((0,0,0,B.d-B.c) : Event) =
      (t,z,x - i • (B.b-B.a),y - j • (B.d-B.c)) := by
    ext <;> simp
  rw [he]
  exact hg _ ⟨Ico_subset_Icc_self hi, Ico_subset_Icc_self hj⟩

/-- The extension can be made periodic by modifying only the time and height variables. -/
theorem SmoothSlab.periodic_extension (H : SmoothSlab m h a b) (P : PeriodicCell m B) :
    ∃ u : Texture, EqOn u.m m (cylinder h a b) ∧ PeriodicCell u.m B := by
  let S := Icc a b ×ˢ layer h
  let join := fun q : Plane × Plane => (q.1.1,q.1.2,q.2)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hC : IsCompact B.base := isCompact_Icc.prod isCompact_Icc
  have ho : IsOpen (join ⁻¹' good m) := (good_open m).preimage (by unfold join; fun_prop)
  have hs : S ×ˢ B.base ⊆ join ⁻¹' good m :=
    fun _ hq => H.subset_good ⟨hq.1.1,hq.1.2,mem_univ _⟩
  obtain ⟨U,V,hU,_,hSU,hBV,hUV⟩ := generalized_tube_lemma hS hC ho hs
  have hn : S.Nonempty :=
    ⟨(a,0), ⟨le_rfl,H.times.le⟩,by linarith [H.thickness],by linarith [H.thickness]⟩
  have hc : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨r,hr,he,hrU⟩ := smooth_into hS.isClosed hn hc hU hSU
  let R := fun p : Event => ((r (p.1,p.2.1)).1,(r (p.1,p.2.1)).2,p.2.2)
  have hg (p : Event) : R p ∈ good m := by
    refine P.all_good (t := (r (p.1,p.2.1)).1) (z := (r (p.1,p.2.1)).2) ?_ p.2.2.1 p.2.2.2
    intro q hq
    exact hUV (show (r (p.1,p.2.1),q) ∈ U ×ˢ V from ⟨hrU _,hBV hq⟩)
  obtain ⟨u,hu⟩ := texture_of_range (show ContDiff ℝ 2 R by unfold R; fun_prop) hg
  refine ⟨u, ?_, P.width, P.height, ?_, ?_⟩
  · intro p hp
    have he' : R p = p := by
      unfold R
      rw [he (show (p.1,p.2.1) ∈ S from ⟨hp.1,hp.2.1⟩)]
      rfl
    simp [hu, he', normalizeSpin, H.unit p hp]
  · rintro ⟨t,z,x,y⟩
    simp only [hu, R, Prod.mk_add_mk, add_zero]
    simpa only [Prod.mk_add_mk, add_zero] using congrArg normalizeSpin
      (P.x ((r (t,z)).1,(r (t,z)).2,x,y))
  · rintro ⟨t,z,x,y⟩
    simp only [hu, R, Prod.mk_add_mk, add_zero]
    simpa only [Prod.mk_add_mk, add_zero] using congrArg normalizeSpin
      (P.y ((r (t,z)).1,(r (t,z)).2,x,y))

end

/-! ## The seam formulas on the original domain -/

section

def seamFlux (m : Event → Spin) (B : Box) (h t : ℝ) : Plane :=
  ((B.b-B.a) * ∫ z in layer h, ∫ y in Icc B.c B.d, area m Y T (t,z,B.b,y),
   (B.d-B.c) * ∫ z in layer h, ∫ x in Icc B.a B.b, area m T X (t,z,x,B.d))

def unfoldedDipole (m : Event → Spin) (B : Box) (h a t : ℝ) : Plane :=
  dipole m (volume.restrict (B.cell h)) t + ∫ r in a..t, seamFlux m B h r

variable {m : Event → Spin} {h a b : ℝ} {u : Texture} {B : Box}

theorem Box.subset_slab (B : Box) (h : ℝ) : B.cell h ⊆ slab h :=
  fun _ hp => ⟨hp.1, mem_univ _⟩

theorem SmoothSlab.agree_seam (H : SmoothSlab m h a b) (he : EqOn u.m m (cylinder h a b))
    (B : Box) : EqOn (B.seam h u.current) (seamFlux m B h) (Icc a b) := by
  intro t ht
  have hh (v w : Event) (z : ℝ) (hz : z ∈ layer h) (x y : ℝ) :
      area u.m v w (t,z,x,y) = area m v w (t,z,x,y) :=
    H.agree_area he v w ⟨ht,hz,mem_univ _⟩
  apply Prod.ext
  · refine congrArg ((B.b-B.a) * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (show MeasurableSet (layer h) from measurableSet_Icc)] with z hz
    exact integral_congr_ae (Eventually.of_forall (hh Y T z hz B.b))
  · refine congrArg ((B.d-B.c) * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem (show MeasurableSet (layer h) from measurableSet_Icc)] with z hz
    exact integral_congr_ae (Eventually.of_forall fun x => hh T X z hz x B.d)

theorem SmoothSlab.agree_unfolded (H : SmoothSlab m h a b)
    (he : EqOn u.m m (cylinder h a b)) (B : Box) :
    EqOn (B.unfolded h u.current a) (unfoldedDipole m B h a) (Icc a b) := by
  intro t ht
  unfold Box.unfolded unfoldedDipole
  rw [H.agree_dipole he (B.compact h).measurableSet (B.subset_slab h) ht]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact (H.agree_seam he B).mono (Icc_subset_Icc_right ht.2)

theorem SmoothSlab.periodic_conserved (H : SmoothSlab m h a b) (P : PeriodicCell m B)
    {t : ℝ} (ht : t ∈ Icc a b) :
    number m (volume.restrict (B.cell h)) h t = number m (volume.restrict (B.cell h)) h a := by
  obtain ⟨u,he,hp⟩ := H.periodic_extension P
  have hn := H.agree_number he (B.compact h).measurableSet (B.subset_slab h)
  rw [← hn ht, ← hn (left_mem_Icc.mpr H.times.le)]
  exact (u.matches B hp.x hp.y).charge_conserved h t a

/-- Before unfolding the cell moment loses the two seam fluxes. -/
theorem SmoothSlab.cell_derivative (H : SmoothSlab m h a b) (P : PeriodicCell m B)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (dipole m (volume.restrict (B.cell h)))
      (flux m (volume.restrict (B.cell h)) t - seamFlux m B h t) (Icc a b) t := by
  obtain ⟨u,he,hp⟩ := H.periodic_extension P
  have hc := (B.compact h).measurableSet
  have hs := B.subset_slab h
  rw [← H.agree_flux he hc hs ht, ← H.agree_seam he B ht]
  exact ((u.matches B hp.x hp.y).dipole_derivative h t).hasDerivWithinAt.congr_of_mem
    (fun _ hr => (H.agree_dipole he hc hs hr).symm) ht

/-- After unfolding the velocity is the full integrated current. -/
theorem SmoothSlab.unfolded_derivative (H : SmoothSlab m h a b) (P : PeriodicCell m B)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (unfoldedDipole m B h a) (flux m (volume.restrict (B.cell h)) t)
      (Icc a b) t := by
  obtain ⟨u,he,hp⟩ := H.periodic_extension P
  rw [← H.agree_flux he (B.compact h).measurableSet (B.subset_slab h) ht]
  exact ((u.matches B hp.x hp.y).unfolded_derivative h a t).hasDerivWithinAt.congr_of_mem
    (fun _ hr => (H.agree_unfolded he B hr).symm) ht

theorem SmoothSlab.cell_independent (H : SmoothSlab m h a b) (P : PeriodicCell m B)
    (C : Box) (lx : C.b-C.a = B.b-B.a) (ly : C.d-C.c = B.d-B.c)
    (Q : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    number m (volume.restrict (B.cell h)) h t = number m (volume.restrict (C.cell h)) h t ∧
    velocity m (volume.restrict (B.cell h)) h Q t =
      velocity m (volume.restrict (C.cell h)) h Q t := by
  obtain ⟨u,he,hp⟩ := H.periodic_extension P
  unfold velocity
  rw [← H.agree_number he (B.compact h).measurableSet (B.subset_slab h) ht,
    ← H.agree_number he (C.compact h).measurableSet (C.subset_slab h) ht,
    ← H.agree_flux he (B.compact h).measurableSet (B.subset_slab h) ht,
    ← H.agree_flux he (C.compact h).measurableSet (C.subset_slab h) ht]
  exact u.guiding_cell_independent B C h Q t lx ly hp.x hp.y

end

end MicromagneticDynamicsLaw.Dynamics
