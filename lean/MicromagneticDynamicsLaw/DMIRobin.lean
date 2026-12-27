-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import MicromagneticDynamicsLaw.DMIDensity

@[expose] public section
noncomputable section

namespace MicromagneticDynamicsLaw.DMI

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

/-- Outward normal derivative, with the gradient indexed by direction. -/
def normalDeriv (g : Grad) (n : Vec) : Vec :=
  n 0 • g 0 + n 1 • g 1 + n 2 • g 2

def conormalI (m n : Vec) : Vec :=
  !₂[m 2 * n 0, m 2 * n 1, -(m 0 * n 0 + m 1 * n 1)]

theorem conormalI_eq (m n : Vec) :
    conormalI m n = m 2 • tangent z n - ⟪m,tangent z n⟫ • z := by
  ext i
  fin_cases i <;> simp [tangent, z, dot, conormalI]

/-- Natural boundary vector before projection to the tangent plane. -/
def traction (A Di Db : ℝ) (m : Vec) (g : Grad) (n : Vec) : Vec :=
  (2*A) • normalDeriv g n + Di • conormalI m n + Db • J m n

def Robin (A Di Db : ℝ) (m : Vec) (g : Grad) (n : Vec) : Prop :=
  tangent m (traction A Di Db m g n) = 0

def normalJet (g : Grad) (n v : Vec) (t : ℝ) : Grad :=
  fun i => g i + t • (n i • v)

theorem dmi_normal (Di Db : ℝ) (m : Vec) (g : Grad) (n v : Vec) :
    HasDerivAt (fun t => density Di Db m (normalJet g n v t))
      ⟪Di • conormalI m n + Db • J m n, v⟫ 0 := by
  have e (t : ℝ) :
      density Di Db m (normalJet g n v t) =
        density Di Db m g + t * ⟪Di • conormalI m n + Db • J m n, v⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, dot, dot, J_apply]
    simp [density, inter, bulk, normalJet, conormalI, cross_apply]
    ring
  simp_rw [e]
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
    ⟪Di • conormalI m n + Db • J m n, v⟫).const_add (density Di Db m g)


def exchange (A : ℝ) (g : Grad) := A * (‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 + ‖g 2‖ ^ 2)

/-- The coefficient of the normal derivative of a test field is the
pairing against the traction. In particular the bulk sign is m × n. -/
theorem normal_variation (A Di Db : ℝ) (m : Vec) (g : Grad) (n v : Vec) :
    HasDerivAt (fun t => exchange A (normalJet g n v t) + density Di Db m (normalJet g n v t))
      ⟪traction A Di Db m g n, v⟫ 0 := by
  have h (i : Fin 3) : HasDerivAt (fun t => normalJet g n v t i) (n i • v) 0 := by
    simpa [normalJet] using ((hasDerivAt_id' (0 : ℝ)).smul_const (n i • v)).const_add (g i)
  refine (((((h 0).norm_sq.add (h 1).norm_sq).add (h 2).norm_sq).const_mul A).add
    (dmi_normal Di Db m g n v)).congr_deriv ?_
  simp only [traction, normalDeriv, normalJet, zero_smul, add_zero, inner_add_right,
    real_inner_smul_right, real_inner_comm v]
  ring

theorem robin_iff_work (A Di Db : ℝ) (m : Vec) (g : Grad) (n : Vec) (hm : ‖m‖ = 1) :
    Robin A Di Db m g n ↔ ∀ v : Vec, ⟪m,v⟫ = 0 → ⟪traction A Di Db m g n,v⟫ = 0 := by
  let u := traction A Di Db m g n
  constructor
  · intro h v hv
    rw [← tangent_pair m _ v hv, show tangent m u = 0 from h, inner_zero_left]
  · intro h
    have ht : ⟪m, tangent m u⟫ = 0 := by
      rw [tangent, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hm]
      ring
    have he : ⟪tangent m u,tangent m u⟫ = 0 :=
      (tangent_pair m u _ ht).trans (h _ ht)
    exact inner_self_eq_zero.mp he

/-- The entire natural boundary vector changes sign between the two
horizontal faces. The interfacial DMI drops out on either one. -/
theorem face_traction (A Di Db σ : ℝ) (m : Vec) (g : Grad) :
    traction A Di Db m g (σ • z) = σ • ((2*A) • g 2 + Db • J m z) := by
  have hi : conormalI m (σ • z) = 0 := by
    ext i
    fin_cases i <;> simp [z, conormalI]
  have hn : normalDeriv g (σ • z) = σ • g 2 := by simp [normalDeriv, z]
  rw [traction, hn, hi, map_smul]
  module

theorem face_robin (A Di Db σ : ℝ) (hσ : σ ≠ 0) (m : Vec) (g : Grad)
    (ht : ⟪m,g 2⟫ = 0) :
    Robin A Di Db m g (σ • z) ↔ (2*A) • g 2 + Db • J m z = 0 := by
  rw [Robin, face_traction, tangent, real_inner_smul_right, inner_add_right,
    real_inner_smul_right, ht, real_inner_smul_right, real_inner_comm (J m z) m, J_orth_left]
  simp only [mul_zero, add_zero, zero_smul, sub_zero, smul_eq_zero, or_iff_right hσ]

theorem uniform_robin (A Di Db σ : ℝ) (hσ : σ ≠ 0) (m : Vec) (g : Grad)
    (hg : g 2 = 0) (hc : m 0 ≠ 0 ∨ m 1 ≠ 0) :
    Robin A Di Db m g (σ • z) ↔ Db = 0 := by
  have hne : J m z ≠ 0 := by
    intro he
    have e := congrArg WithLp.ofLp he
    rw [J_apply] at e
    have h₀ := congrFun e 0
    have h₁ := congrFun e 1
    simp [cross_apply, z] at h₀ h₁
    exact hc.elim (fun h => h h₁) (fun h => h h₀)
  rw [face_robin A Di Db σ hσ m g (by simp [hg]), hg]
  simp [hne]


/-- A constant axial end state does not satisfy lateral Robin on either
side of a strip if either DMI coefficient is nonzero. -/
theorem lateral_pole (A Di Db σ ε : ℝ) (hσ : σ ≠ 0) (hε : ε ≠ 0) :
    Robin A Di Db (ε • z) (fun _ => 0) (!₂[0,σ,0]) ↔ Di = 0 ∧ Db = 0 := by
  have he : tangent (ε • z) (traction A Di Db (ε • z) (fun _ => 0) (!₂[0,σ,0])) =
      !₂[-Db * ε * σ, Di * ε * σ, 0] := by
    have hj : J (ε • z) (!₂[0,σ,0]) = !₂[-ε*σ, 0, 0] := by
      apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
      change WithLp.ofLp (J _ _) = _
      rw [J_apply]
      ext i
      fin_cases i <;> simp [z, cross_apply]
    rw [traction, hj]
    ext i
    fin_cases i <;> simp [tangent, dot, z, normalDeriv, conormalI] <;> ring
  rw [Robin, he]
  constructor
  · intro h
    have h₀ := congrArg (fun v : Vec => v 0) h
    have h₁ := congrArg (fun v : Vec => v 1) h
    simp [hσ, hε] at h₀ h₁
    exact ⟨h₁,h₀⟩
  · rintro ⟨rfl,rfl⟩
    ext i
    fin_cases i <;> simp

end MicromagneticDynamicsLaw.DMI
