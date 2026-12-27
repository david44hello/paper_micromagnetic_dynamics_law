-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.StressLocal
public import MicromagneticDynamicsLaw.StressQuadratic

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.Stress

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge

/-! ## The spatial energy of a film -/

variable {F : Film} {t : ℝ} {p : Space}

theorem profile_regular (ht : 0 ≤ t) (hp : p ∈ F.S) :
    ContDiffAt ℝ 2 (profile F t) p :=
  (F.regular ht (F.sub hp)).comp p (f := fun p => (t,p)) (by fun_prop)

theorem profile_partial (ht : 0 ≤ t) (hp : p ∈ F.S) (w : Space) :
    D w (profile F t) p = D (0,w) F.m (t,p) := by
  have hd := (F.regular ht (F.sub hp)).differentiableAt (by norm_num)
  have he := hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) t p)
  exact DFunLike.congr_fun he.fderiv w

theorem along_eq (ht : 0 ≤ t) (hp : p ∈ F.S) (v : Dynamics.Plane) :
    along (profile F t) v p = D (axis v) F.m (t,p) := profile_partial ht hp _

theorem along_tangent (ht : 0 ≤ t) (v : Dynamics.Plane) (p : Space) (hp : p ∈ F.S) :
    ⟪profile F t p,along (profile F t) v p⟫ = 0 := by
  rw [along_eq ht hp]
  exact F.tangent ht (F.sub hp) _

theorem jet_move (f : Space → Vec) (a : Dynamics.Plane) (p : Space) :
    jet (fun x => f (move a x)) p = jet f (move a p) := by
  have he (x : Space) : move a x = x + planeDir a :=
    Prod.ext (add_zero _).symm rfl
  simp only [jet,D,he,fderiv_comp_add_right]

/-- The L² class of the reference-subtracted spin, extended by zero outside
its domain. Only the square-integrable case occurs on the physical orbit. -/
def excess (F : Film) (ref : Vec) (f : Space → Vec) : Field F.μ := by
  classical
  exact if h : MemLp (fun p => f p - ref) 2 F.μ then h.toLp _ else 0

theorem excess_eq {ref : Vec} {f : Space → Vec} (hm : MemLp (fun p => f p - ref) 2 F.μ) :
    excess F ref f = hm.toLp _ := by
  simp [excess,hm]

theorem excess_move (hS : F.S = slab F.h) {ref : Vec} {f : Space → Vec}
    (hm : MemLp (fun p => f p - ref) 2 F.μ) (a : Dynamics.Plane) :
    excess F ref (fun p => f (move a p)) = pull hS a (excess F ref f) := by
  have he := pull_rep hS a hm.coeFn_toLp
  have hh := (Lp.memLp _).ae_eq he
  rw [excess_eq hm,excess_eq hh]
  apply Lp.ext
  filter_upwards [hh.coeFn_toLp,he] with p hp hq using hp.trans hq.symm

/-- Local energy plus interaction of the L² deviation and a linear reference term. -/
def energy (F : Film) (e : Density) (Q : Interaction F) (ref c : Vec) (f : Space → Vec) :=
  (∫ p, density e f p ∂F.μ) + Q.value (excess F ref f) + ∫ p, ⟪c,f p - ref⟫ ∂F.μ

theorem energy_move {Q : Interaction F} (hS : F.S = slab F.h) (hQ : Q.Invariant hS)
    (e : Density) {ref : Vec} (c : Vec) {f : Space → Vec}
    (hm : MemLp (fun p => f p - ref) 2 F.μ) (a : Dynamics.Plane) :
    energy F e Q ref c (fun p => f (move a p)) = energy F e Q ref c f := by
  have he (p : Space) : density e (fun p => f (move a p)) p = density e f (move a p) := by
    unfold density
    rw [jet_move]
    rfl
  have mp := move_mp hS a
  unfold energy
  simp_rw [he]
  rw [mp.integral_comp' (density e f),excess_move hS hm,hQ,
    mp.integral_comp' (fun p => ⟪c,f p - ref⟫)]

theorem energy_shift {Q : Interaction F} (hS : F.S = slab F.h) (hQ : Q.Invariant hS)
    (e : Density) {ref : Vec} (c : Vec) (hm : MemLp (deviation F t ref) 2 F.μ)
    (v : Dynamics.Plane) (r : ℝ) :
    energy F e Q ref c (shift F.m t v r) = energy F e Q ref c (profile F t) := by
  rw [show shift F.m t v r = _ from funext (move_shift F.m t v r)]
  exact energy_move hS hQ e c (f := profile F t) hm (r • v)

/-- Instantaneous spatial localization, with no time-derivative condition. -/
structure Decay (F : Film) (t : ℝ) (ref : Vec) : Prop where
  excess : Integrable (deviation F t ref) F.μ
  dx : Integrable (partialField F.m t X) F.μ
  dy : Integrable (partialField F.m t Y) F.μ

variable {ref : Vec}

theorem Decay.work (H : Decay F t ref) (B : Vec)
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    Integrable (F.work B (axis v) t) F.μ := by
  rcases (show v = ex ∨ v = ey by simpa using hv) with rfl | rfl
  · exact H.dx.const_inner B
  · exact H.dy.const_inner B

theorem Decay.atTime (H : Decay F t ref) (B : Vec) : F.AtTime B ref t :=
  ⟨H.excess.const_inner B,H.dx.const_inner B,H.dy.const_inner B⟩

theorem Decay.square (H : Decay F t ref) (ht : 0 ≤ t) :
    MemLp (deviation F t ref) 2 F.μ := deviation_square ht H.excess

/-- The remaining local field after subtracting the tangent nonlocal source
and the tangent part of the reference contribution. -/
def remainder (L : Flow F) (Q : Interaction F) (ref c B : Vec)
    (pin : Field F.μ) (t : ℝ) (p : Space) :=
  L.internalGradient B pin t p - projected F t (Q.source (excess F ref (profile F t))) c p

/-- The Gilbert equation yields the L² part. Only scalar work of the uniform
field has to be integrable. -/
theorem internal_pair (L : Flow F) (ht : 0 < t) (B : Vec) (pin : Field F.μ)
    {w : Event} (hw : w ∈ ({X,Y,T} : Set Event)) (hi : Integrable (F.work B w t) F.μ) :
    Integrable (fun p => ⟪L.internalGradient B pin t p,D w F.m (t,p)⟫) F.μ := by
  apply ((L2.integrable_inner (𝕜 := ℝ) (L.gradient t - pin) (F.field t w hw)).add hi).congr
  filter_upwards [Lp.coeFn_sub (L.gradient t) pin,L.gradient_ae ht,F.coe t w hw,
    ae_restrict_mem F.measurable] with p hs he hd hp
  rw [Pi.add_apply,hs,Pi.sub_apply,he,hd,clock_eq ht.le,Flow.internalGradient,inner_add_left,
    tangent_pair _ _ _ (F.tangent ht.le (F.sub hp) w)]
  rfl

variable {e : Density} {Q : Interaction F} {L : Flow F} {c B : Vec} {pin : Field F.μ}

/-- The local field paired against the spatial derivative has zero integral.
Its integrability follows from the first-order decay and the equation. -/
theorem remainder_test (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t))
    (hn : CutoffRule F e (profile F t) (remainder L Q ref c B pin t))
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    (∫ p, ⟪remainder L Q ref c B pin t p,D (axis v) F.m (t,p)⟫ ∂F.μ) = 0 := by
  have hi := internal_pair L ht B pin (axis_mem hv) (hd.work B hv)
  have hj := (projected_pair ht.le (axis_mem hv) (Q.source (excess F ref (profile F t)))
    c (hd.work c hv)).1
  have heq : (fun p => ⟪remainder L Q ref c B pin t p,D (axis v) F.m (t,p)⟫) =ᵐ[F.μ]
      fun p => ⟪remainder L Q ref c B pin t p,along (profile F t) v p⟫ := by
    filter_upwards [ae_restrict_mem F.measurable] with p hp
    rw [along_eq ht.le hp]
  rw [integral_congr_ae heq]
  apply local_cancel hS (fun _ hp => profile_regular ht.le hp) he hn hv (along_tangent ht.le v)
  apply (hi.sub hj).congr
  filter_upwards [ae_restrict_mem F.measurable] with p hp
  rw [Pi.sub_apply,along_eq ht.le hp,remainder,inner_sub_left]

/-- The internal pairing vanishes for the actual Gilbert field, including
a possibly nondecaying reference contribution in the nonlocal variation. -/
theorem internal_test (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t)) (hQ : Q.Invariant hS)
    (hr : Q.Regular (excess F ref (profile F t)))
    (hn : CutoffRule F e (profile F t) (remainder L Q ref c B pin t))
    {v : Dynamics.Plane} (hv : v ∈ ({ex,ey} : Set Dynamics.Plane)) :
    L.test B pin t (axis v) = 0 := by
  have hm := hd.square ht.le
  have hx : excess F ref (profile F t) = hm.toLp _ := excess_eq hm
  have hi := internal_pair L ht B pin (axis_mem hv) (hd.work B hv)
  have hj := (projected_pair ht.le (axis_mem hv) (Q.source (hm.toLp _)) c (hd.work c hv)).1
  have h := remainder_test hS ht hd he hn hv
  rw [hx] at hr
  simp only [remainder,hx,inner_sub_left] at h
  rw [integral_sub hi hj,interaction_test Q hS hQ ht.le hm hr hv c
    (hd.excess.const_inner c) (hd.work c hv),sub_zero] at h
  exact h

/-- The translation principle for the sum of the local energy, a differentiable
translation-invariant L² interaction and a constant reference term. -/
theorem translation_of_cutoffs (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t)) (hQ : Q.Invariant hS)
    (hr : Q.Regular (excess F ref (profile F t)))
    (hn : CutoffRule F e (profile F t) (remainder L Q ref c B pin t)) :
    L.Translation (energy F e Q ref c) B pin t := by
  have inv := energy_shift hS hQ e c (hd.square ht.le)
  refine ⟨inv,fun v hv => ?_⟩
  have h : (∫ p, ⟪L.internalGradient B pin t p,
      deriv (fun r => shift F.m t v r p) 0⟫ ∂F.μ) = L.test B pin t (axis v) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem F.measurable] with p hp
    rw [(F.shift_derivative ht.le v (F.sub hp)).deriv]
  rw [h,internal_test hS ht hd he hQ hr hn hv]
  exact (hasDerivAt_const (0:ℝ) (energy F e Q ref c (profile F t))).congr_of_eventuallyEq
    (Eventually.of_forall (inv v))

/-- The translation principle for the sum of the local energy, a differentiable
translation-invariant L² interaction and a constant reference term. -/
theorem translation (hS : F.S = slab F.h) (ht : 0 < t) (hd : Decay F t ref)
    (he : LocalData F e (profile F t)) (hQ : Q.Invariant hS)
    (hr : Q.Regular (excess F ref (profile F t)))
    (hn : Natural F e (profile F t) (remainder L Q ref c B pin t)) :
    L.Translation (energy F e Q ref c) B pin t :=
  translation_of_cutoffs hS ht hd he hQ hr hn.cutoffs

end MicromagneticDynamicsLaw.Stress
