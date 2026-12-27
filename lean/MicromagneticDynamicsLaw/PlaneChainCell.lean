-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import MicromagneticDynamicsLaw.DynamicsBridge
public import MicromagneticDynamicsLaw.PlaneChainCompact

@[expose] public section
noncomputable section
namespace MicromagneticDynamicsLaw.PlaneChain

open MeasureTheory Filter Topology Set
open MicromagneticDynamicsLaw.Dynamics MicromagneticDynamicsLaw.Dynamics.Bridge
open scoped RealInnerProductSpace


open Stress

/-! # First spatial jets of smooth periodic films -/

variable {F : Film} {ref : Vec} {t : ℝ}

/-- The L² class of a spatial derivative on profiles where it exists in L². -/
def column (F : Film) (v : Space) (m : Space → Vec) := excess F 0 (D v m)

/-- The full first jet in the order value, x, y, z. -/
def jets (F : Film) (ref : Vec) :=
  (((values F ref).graph (column F (planeDir ex))).graph
    (column F (planeDir ey))).graph (column F normal)

theorem jets_represents {B : Vec} (h : Localization F B ref) : (jets F ref).Represents ref :=
  ((values_represents h).graph _).graph _ |>.graph _

namespace Compact

variable {J : (Space → Vec) → Field F.μ}

theorem excess_ae (hk : IsCompact F.S) {f : Space → Vec} (hc : Continuous f) (b : Vec) :
    ∀ᵐ p ∂F.μ, excess F b f p = f p - b := by
  have hm := square_compact hk (hc.sub (continuous_const (y := b))).continuousOn
  rw [excess_eq hm]
  exact hm.coeFn_toLp

theorem excess_congr {f g : Space → Vec} (he : EqOn f g F.S) (b : Vec) :
    excess F b f = excess F b g := by
  have h : (fun p => f p - b) =ᵐ[F.μ] (fun p => g p - b) :=
    ae_restrict_of_forall_mem F.measurable fun p hp => congrArg (· - b) (he hp)
  by_cases hf : MemLp (fun p => f p - b) 2 F.μ
  · have hg := hf.ae_eq h
    rw [excess_eq hf,excess_eq hg]
    exact Lp.ext (hf.coeFn_toLp.trans (h.trans hg.coeFn_toLp.symm))
  · have hg : ¬ MemLp (fun p => g p - b) 2 F.μ := fun hg => hf (hg.ae_eq h.symm)
    simp [excess,hf,hg]

theorem smooth_excess (hk : IsCompact F.S) {g : Event → Vec} (hg : ContDiff ℝ 1 g)
    (b : Vec) : ContDiff ℝ 1 (fun s => excess F b (fun p => g (s,p))) := by
  have hc : Continuous (D T g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply smooth_field hk (f := fun q => g q - b) (g := D T g)
    (w := fun s => excess F 0 (fun p => D T g (s,p))) hc
  · exact fun s => excess_ae hk (hg.continuous.comp (by fun_prop)) b
  · intro s
    simpa only [sub_zero] using excess_ae hk
      (show Continuous (fun p => D T g (s,p)) by fun_prop) 0
  · intro s p
    exact (((hg.differentiable one_ne_zero) (s,p)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s p))).sub_const b

/-- Local extensions identify each coordinate on a whole time window and on
every spatial translate of that window. The extension may depend on the window. -/
def Extension (F : Film) (J : (Space → Vec) → Field F.μ) : Prop :=
  ∀ r, 0 < r → ∃ (g : Event → Vec) (b : Vec), ContDiff ℝ 1 g ∧
    ∀ t ∈ Icc 0 r, ∀ v a, J (shift F.m t v a) = excess F b (shift g t v a)

theorem value_extension (F : Film) (ref : Vec) : Extension F (excess F ref) := by
  intro r hr
  obtain ⟨u,hu⟩ := (F.smooth r hr).extension
  refine ⟨u.m,ref,u.smooth.of_le (by norm_num),?_⟩
  intro t ht v a
  apply excess_congr
  intro p hp
  rw [move_shift,move_shift]
  exact (hu (show (t,move (a • v) p) ∈ cylinder F.h 0 r from
    ⟨ht,move_mem (F.sub hp) _⟩)).symm

theorem column_shift {m : Event → Vec} {p : Space} (hm : DifferentiableAt ℝ m (t,p))
    (d : Space) : D d (fun q => m (t,q)) p = D (0,d) m (t,p) :=
  DFunLike.congr_fun (hm.hasFDerivAt.comp p
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t p)).fderiv d

theorem column_extension (F : Film) (d : Space) : Extension F (column F d) := by
  intro r hr
  have H := F.smooth r hr
  obtain ⟨u,hu⟩ := H.extension
  refine ⟨D (0,d) u.m,0,smooth_D u.smooth _,?_⟩
  intro t ht v a
  apply excess_congr
  intro p hp
  have he : shift F.m t v a = fun q => F.m (t,q + planeDir (a • v)) := by
    funext q
    rw [move_shift]
    simp only [move_apply,planeDir]
    congr 2
    exact Prod.ext (add_zero _).symm rfl
  have hm : p + planeDir (a • v) ∈ slab F.h := by
    simpa [slab,planeDir] using F.sub hp
  rw [he,show D d (fun q => F.m (t,q + planeDir (a • v))) p =
      D d (fun q => F.m (t,q)) (p + planeDir (a • v)) by
        exact DFunLike.congr_fun (fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => F.m (t,q))
          (x := p) (planeDir (a • v))) d]
  rw [column_shift ((F.regular ht.1 hm).differentiableAt (by norm_num)),
    ← H.agree_D hu _ (show (t,p + planeDir (a • v)) ∈ cylinder F.h 0 r from ⟨ht,hm⟩)]
  rw [move_shift]
  have e : p + planeDir (a • v) = move (a • v) p := Prod.ext (add_zero _) rfl
  rw [e]

theorem Extension.orbit (h : Extension F J) (hk : IsCompact F.S)
    (ht : 0 ≤ t) (v : Dynamics.Plane) :
    ContDiff ℝ 1 (fun a => J (shift F.m t v a)) := by
  obtain ⟨g,b,hg,he⟩ := h (t+1) (by linarith)
  have h₁ : t ∈ Icc 0 (t+1) := ⟨ht,by linarith⟩
  simp_rw [he t h₁ v]
  exact smooth_excess hk (g := fun q => g ((t,q.2) + q.1 • axis v))
    (hg.comp (by fun_prop)) b

theorem Extension.time (h : Extension F J) (hk : IsCompact F.S) {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ 1 (fun s => J (profile F s)) (Icc 0 r) := by
  obtain ⟨g,b,hg,he⟩ := h r hr
  apply (smooth_excess hk hg b).contDiffOn.congr
  intro s hs
  have hz (k : Event → Vec) : shift k s ex 0 = fun p => k (s,p) := by funext p; simp [shift]
  change J (fun p => F.m (s,p)) = _
  simpa only [hz] using he s hs ex 0

theorem Extension.differentiable (h : Extension F J) (hk : IsCompact F.S) (ht : 0 < t) :
    DifferentiableAt ℝ (fun s => J (profile F s)) t :=
  ((h.time hk (show 0 < t+1 by linarith)).contDiffAt (Icc_mem_nhds ht (by linarith))).differentiableAt
    one_ne_zero

theorem Extension.ac (h : Extension F J) (hk : IsCompact F.S) {r : ℝ} (hr : 0 < r) :
    AbsolutelyContinuousOnInterval (fun s => J (profile F s)) 0 r := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le hr.le]
  exact h.time hk hr

theorem Extension.adjoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Chart F E} (h : Extension F J) (hk : IsCompact F.S) (hm : C.Motion) :
    (C.graph J).Motion :=
  hm.graph J (fun _ ht v _ => ((h.orbit hk ht.le v).differentiable one_ne_zero) 0)
    (.of_forall fun _ ht => h.differentiable hk ht) (fun _ hr => h.ac hk hr)

theorem values_motion (hk : IsCompact F.S) (ref : Vec) : (values F ref).Motion := by
  have h := value_extension F ref
  exact ⟨fun _ ht v _ => ((h.orbit hk ht.le v).differentiable one_ne_zero) 0,
    .of_forall fun _ ht => h.differentiable hk ht,fun _ hr => h.ac hk hr⟩

end Compact

/-- For the periodic cell the full first jet automatically has both strong
translation derivatives, time differentiability a.e. and absolute continuity.
No integrability or configuration regularity assumptions are added. -/
theorem jets_motion_cell {A : Box} (hs : F.S = A.cell F.h) (ref : Vec) : (jets F ref).Motion := by
  have hk : IsCompact F.S := hs ▸ A.compact F.h
  exact (Compact.column_extension F normal).adjoin hk
    ((Compact.column_extension F (planeDir ey)).adjoin hk
      ((Compact.column_extension F (planeDir ex)).adjoin hk (Compact.values_motion hk ref)))

theorem values_motion {B : Vec} (h : Localization F B ref) : (values F ref).Motion := by
  rcases F.domain with ⟨hs,_⟩|⟨A,hs,_⟩
  · exact values_motion_slab h hs
  · exact Compact.values_motion (hs ▸ A.compact F.h) ref

end MicromagneticDynamicsLaw.PlaneChain
