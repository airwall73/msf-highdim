module

public import Insertion.Accuracy
public import Mathlib.Data.ZMod.Basic

@[expose] public section


/-! A08, lines 884–887. Partition every nonzero modular grid into
signed-permutation classes, preserving the value of the symbol. -/
noncomputable section
namespace C710.BallCount.Grid

open Finset
open scoped Classical

abbrev Node (d P : ℕ) := Fin d → ZMod P

variable {d P R : ℕ}

def mode (x : Node d P) : Frequency d := fun i => 2*Real.pi * (x i).val / P

def Same (x y : Node d P) :=
  ∃ σ : Equiv.Perm (Fin d), ∀ i, y i = x (σ i) ∨ y i = -x (σ i)

def classes (d P : ℕ) : Setoid (Node d P) where
  r := Same
  iseqv := by
    constructor
    · exact fun x => ⟨Equiv.refl _,fun _ => Or.inl rfl⟩
    · rintro x y ⟨σ,h⟩
      refine ⟨σ.symm, fun i => ?_⟩
      have he := h (σ.symm i)
      rw [σ.apply_symm_apply] at he
      exact he.elim (fun ha => Or.inl ha.symm) (fun ha => Or.inr (by rw [ha,neg_neg]))
    · rintro x y z ⟨σ,h⟩ ⟨τ,g⟩
      refine ⟨τ.trans σ, fun i => ?_⟩
      rcases g i with hi | hi <;> rcases h (τ i) with hj | hj <;> simp [hi,hj]

def rep (x : Node d P) : Node d P := (Quotient.mk (classes d P) x).out

theorem rep_iff (x y : Node d P) : rep x = rep y ↔ Same x y := by
  refine ⟨fun h => ?_, fun h => congrArg Quotient.out (Quotient.sound (s := classes d P) h)⟩
  have he := congrArg (Quotient.mk (classes d P)) h
  simp only [rep,Quotient.out_eq] at he
  exact Quotient.exact he

theorem rep_same (x : Node d P) : Same x (rep x) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (classes d P) x)).symm

variable [NeZero P]

theorem symbol_same (hr : 0 < R) {x y : Node d P} (h : Same x y) :
    stepSymbol (ballSteps d R) (mode x) = stepSymbol (ballSteps d R) (mode y) := by
  obtain ⟨σ,hσ⟩ := h
  have he (i : Fin d) : angles (mode y) i = angles (mode x) (σ i) := by
    funext n
    simp only [angles,mode]
    rcases hσ i with hi|hi
    · rw [hi]
    rw [hi]
    by_cases hz : x (σ i) = 0
    · rw [hz,neg_zero]
    have : NeZero (x (σ i)) := ⟨hz⟩
    have hP : (P:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
    rw [ZMod.val_neg_of_ne_zero,Nat.cast_sub (ZMod.val_lt _).le,
      show 2 * Real.pi * ((P:ℝ) - (x (σ i)).val) / P * n =
        n * (2*Real.pi) - 2 * Real.pi * (x (σ i)).val / P * n by field_simp,
      Real.cos_nat_mul_two_pi_sub]
  rw [← symbol_formula hr, ← symbol_formula hr]
  unfold estimate numerator
  simp_rw [he, Equiv.prod_comp σ (fun i => polynomial R (angles (mode x) i))]

def nodes (d P : ℕ) [NeZero P] : Finset (Node d P) := univ.erase 0

def representatives (d P : ℕ) [NeZero P] := (nodes d P).image rep

def multiplicity (x : Node d P) := ((nodes d P).filter fun y => rep y = x).card

theorem total (d P : ℕ) [NeZero P] :
    ∑ x ∈ representatives d P, multiplicity x = P^d-1 := by
  have h : ∀ y ∈ nodes d P, rep y ∈ representatives d P :=
    fun _ hy => mem_image_of_mem _ hy
  have he := sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  simpa [sum_const, multiplicity, nodes, Fintype.card_fun, ZMod.card] using he

theorem weighted (hr : 0 < R) (d P : ℕ) [NeZero P] (f : ℝ → ℝ) :
    ∑ y ∈ nodes d P, f (stepSymbol (ballSteps d R) (mode y)) =
      ∑ x ∈ representatives d P, (multiplicity x : ℝ) *
        f (stepSymbol (ballSteps d R) (mode x)) := by
  have h : ∀ y ∈ nodes d P, rep y ∈ representatives d P :=
    fun _ hy => mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun x _ => ?_
  rw [multiplicity,← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  rw [symbol_same hr (rep_same y),(mem_filter.mp hy).2]

/-- A08. The exact totals at the three specified grid periods. -/
theorem counts :
    (∑ x ∈ representatives 7 48, multiplicity x) = 48^7-1 ∧
    (∑ x ∈ representatives 8 30, multiplicity x) = 30^8-1 ∧
    (∑ x ∈ representatives 9 18, multiplicity x) = 18^9-1 :=
  ⟨total _ _, total _ _, total _ _⟩

end C710.BallCount.Grid
