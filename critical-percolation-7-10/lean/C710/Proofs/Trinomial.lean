module

public import C710.Proofs.Cube
public import C710.Proofs.Symbol
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! The product kernel and the central trinomial recurrence in Appendix A.2. -/

noncomputable section
namespace C710.Cube

open Geometry Symbol Finset

theorem one_coordinate (t : ℝ) :
    ∑ z ∈ Icc (-1 : ℤ) 1, Complex.exp (((t * (z : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((1 + 2 * Real.cos t : ℝ) : ℂ) := by
  have he : Icc (-1 : ℤ) 1 = {-1, 0, 1} := by
    ext z
    simp only [mem_Icc, mem_insert, mem_singleton]
    omega
  rw [he]
  norm_num [Complex.exp_mul_I]
  ring

theorem cube_product {d : ℕ} (k : Frequency d) :
    ∑ x ∈ Icc (fun _ : Fin d => (-1 : ℤ)) (fun _ => 1), Real.cos (phase k x) =
      ∏ i, (1 + 2 * Real.cos (k i)) := by
  let s := fun _ : Fin d => Icc (-1 : ℤ) 1
  have he : Icc (fun _ : Fin d => (-1 : ℤ)) (fun _ => 1) = Fintype.piFinset s := by
    ext x
    simp only [mem_Icc, Fintype.mem_piFinset, s]
    exact forall_and.symm
  have h := prod_univ_sum s (fun i z => Complex.exp (((k i * (z : ℝ) : ℝ) : ℂ) * Complex.I))
  simp only [s, one_coordinate, ← Complex.ofReal_prod, ← Complex.exp_sum,
    ← Finset.sum_mul, ← Complex.ofReal_sum] at h
  rw [he]
  simpa only [s, Complex.ofReal_re, Complex.re_sum, Complex.exp_ofReal_mul_I_re, phase]
    using congrArg Complex.re h.symm

/-- A16, lines 906–909. Remove the zero step from the product of ternary kernels. -/
theorem symbol_cube (d : ℕ) (hd : 0 < d) (k : Frequency d) :
    stepSymbol (cubeSteps d) k =
      ((∏ i, ((1 + 2 * Real.cos (k i)) / 3)) - a d) / (1 - a d) := by
  let T : Finset (Site d) := Icc (fun _ => -1) (fun _ => 1)
  have ht : (cube_admissible d).finite.toFinset = T.erase 0 := by
    ext x
    rw [Set.Finite.mem_toFinset, cube_eq, mem_erase]
    simp [T, and_comm]
  have h0 : (0 : Site d) ∈ T := mem_Icc.mpr
    ⟨fun _ => by change (-1 : ℤ) ≤ 0; decide, fun _ => by change (0 : ℤ) ≤ 1; decide⟩
  have h3 : (1 : ℝ) < 3 ^ d := one_lt_pow₀ (by norm_num) hd.ne'
  have h3' : (1 : ℕ) ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  rw [step_eq (cube_admissible d).finite, ht, sum_erase_eq_sub h0, cube_product, degree_cube,
    Nat.cast_sub h3', Nat.cast_pow, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have hc : Real.cos (phase k 0) = 1 := by simp [phase]
  rw [hc, Nat.cast_one, Nat.cast_ofNat]
  unfold a
  have hne := (sub_pos.mpr h3).ne'
  have h' : 0 < 1 - ((3 : ℝ) ^ d)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h3)
  field_simp

/-! Count all words at displacement k, then use their first increment to derive
both an ordinary and a displacement-weighted recursion. -/

def words (n : ℕ) (k : ℤ) : ℝ :=
  ∑ w : Fin n → Fin 3, if (∑ i, (((w i).val : ℤ) - 1)) = k then 1 else 0

theorem return_eq (n : ℕ) : returnProb n = words n 0 / 3 ^ n := by
  rw [words, Finset.sum_boole]
  rfl

theorem words_zero (k : ℤ) : words 0 k = if k = 0 then 1 else 0 := by
  simp [words, eq_comm]

theorem words_step (n : ℕ) (k : ℤ) :
    words (n + 1) k = words n (k + 1) + words n k + words n (k - 1) := by
  let f := fun w : Fin (n + 1) → Fin 3 =>
    if (∑ i, (((w i).val : ℤ) - 1)) = k then (1 : ℝ) else 0
  have hc (j : Fin 3) : (∑ w : Fin n → Fin 3, f (Fin.cons j w)) =
      words n (k - ((j.val : ℤ) - 1)) := by
    apply sum_congr rfl
    intro w _
    simp only [f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [eq_sub_iff_add_eq, add_comm]
  change ∑ w, f w = _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)) f, Fintype.sum_prod_type]
  change (∑ j : Fin 3, ∑ w : Fin n → Fin 3, f (Fin.cons j w)) = _
  simp only [hc, Fin.sum_univ_three]
  norm_num

theorem words_diff (n : ℕ) (k : ℤ) :
    (k : ℝ) * words (n + 1) k =
      ((n : ℝ) + 1) * (words n (k - 1) - words n (k + 1)) := by
  induction n generalizing k with
  | zero =>
    rw [words_step]
    simp only [words_zero, Nat.cast_zero]
    by_cases hm : k = -1
    · subst k; norm_num
    by_cases hp : k = 1
    · subst k; norm_num
    by_cases hz : k = 0
    · subst k; norm_num
    simp [show k + 1 ≠ 0 by omega, show k - 1 ≠ 0 by omega, hz]
  | succ n ih =>
    rw [words_step (n + 1) k]
    have hm := ih (k - 1)
    have hp := ih (k + 1)
    have hz := words_step n (k - 1)
    have hz' := words_step n (k + 1)
    push_cast at hm hp ⊢
    simp only [sub_add_cancel, add_sub_cancel_right] at hm hp hz hz'
    linear_combination hm + hp + ih k + ((n : ℝ) + 1) * (hz' - hz)

theorem words_symm (n : ℕ) : words n (-1) = words n 1 := by
  have h := words_diff n 0
  norm_num at h
  exact sub_eq_zero.mp (h.resolve_left (by positivity))

theorem central (n : ℕ) :
    ((n : ℝ) + 2) * words (n + 2) 0 =
      (2 * n + 3) * words (n + 1) 0 + 3 * (n + 1 : ℝ) * words n 0 := by
  have h1 := words_step (n + 1) 0
  have h2 := words_step n 0
  have h3 := words_step n 1
  have h4 := words_diff n 1
  norm_num [words_symm] at h1 h2 h3 h4
  linear_combination ((n : ℝ) + 2) * h1 - ((n : ℝ) + 1) * h2 +
    (2 * ((n : ℝ) + 1)) * h3 + 2 * h4

/-- A18, lines 913–914. The return probabilities begin at 1 and 1/3. -/
theorem return_initial : returnProb 0 = 1 ∧ returnProb 1 = 1 / 3 := by
  rw [return_eq, return_eq, words_step 0]
  norm_num [words_zero]

/-- A18, lines 913–914. The three-term recurrence with the paper's n shifted by one. -/
theorem return_recurrence (n : ℕ) :
    3 * ((n : ℝ) + 2) * returnProb (n + 2) =
      (2 * (n : ℝ) + 3) * returnProb (n + 1) + (n + 1 : ℝ) * returnProb n := by
  rw [return_eq, return_eq, return_eq, pow_succ, pow_succ]
  field_simp
  linarith only [central n]

end C710.Cube
