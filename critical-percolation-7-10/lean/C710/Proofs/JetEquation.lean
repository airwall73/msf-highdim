module

public import C710.Proofs.HighOrders

@[expose] public section


/-! The triangular form of the differentiated equation V Q = P. -/
noncomputable section
namespace C710.Deconvolution.Jet

open Finset

variable {H : ℕ → ℝ} {n m : ℕ} {C B x y r : ℝ}

abbrev Values := ℕ → ℂ

def convolution (Q V : Values) (j : ℕ) :=
  ∑ l ∈ range (j+1), (j.choose l : ℂ) * Q l * V (j-l)

def Scale (H : ℕ → ℝ) (B : ℝ) (j : ℕ) (x : ℂ) : Prop :=
  (j < 3 → ‖x‖ ≤ B) ∧ (3 ≤ j → ‖x‖ ≤ B * H j)

def Pred (A B : ℝ) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (H : ℕ → ℝ) (P V Q : Values) (j : ℕ), j = n → (∀ l, 0 ≤ H l) →
    (∀ l ≤ j, Term H l A ‖P l‖) →
    (∀ l ≤ j, P l = convolution Q V l) →
    (∀ l ≤ j, 0 < l → Scale H B l (V l)) →
    1 ≤ B * ‖V 0‖ → Term H j C ‖Q j‖

/-- D06, lines 357–364. The bound is independent of the jet, the
frequency and the scale. Only the constants for P, V and 1/V₀ enter. -/
theorem quotient {A : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ Pred A B n C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    choose! D hD hP using ih
    let M (l) := (n.choose l : ℝ) * (B * D l)
    have hM (l) (hl : l ∈ range n) : 0 ≤ M l :=
      mul_nonneg (by positivity) (mul_nonneg hB (hD l (mem_range.mp hl)))
    have hS := sum_nonneg hM
    refine ⟨B * (A + ∑ l ∈ range n, M l), by positivity, ?_⟩
    intro H P V Q j hj hH hp he hv h₀
    subst j
    let T l := (n.choose l : ℂ) * Q l * V (n-l)
    have ht (l) (hl : l ∈ range n) : Term H n (M l) ‖T l‖ := by
      have hlt := mem_range.mp hl
      have hi := hP l hlt H P V Q l rfl hH (fun k hk => hp k (by omega))
        (fun k hk => he k (by omega)) (fun k hk => hv k (by omega)) h₀
      have h := hv (n-l) (by omega) (by omega)
      have hh := (hi.factor (norm_nonneg _) hB (hH _) h.1 h.2).scale
        (Nat.cast_nonneg (α := ℝ) (n.choose l))
      rw [Nat.add_sub_of_le hlt.le] at hh
      refine hh.mono ?_
      unfold T
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact le_of_eq (by ring)
    have ht' := (sum _ hM ht).mono (norm_sum_le (range n) T)
    have hu := (((hp _ le_rfl).add ht' hA hS).scale hB)
    refine hu.mono ?_
    have hx : P n - ∑ l ∈ range n, T l = Q n * V 0 := by
      rw [he n le_rfl,convolution,sum_range_succ]
      simp [T]
    have hb := mul_le_mul_of_nonneg_left (norm_sub_le (P n) (∑ l ∈ range n, T l)) hB
    rw [hx,norm_mul] at hb
    refine le_trans ?_ hb
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) h₀

/-- D06 and D08, lines 357–364 and 383–385. A uniformly bounded
scaled cutoff and a numerator satisfying the derivative bounds. -/
theorem product (hB : 0 ≤ B) (hH : ∀ j, 0 ≤ H j) {a b : Values}
    (ha : ∀ j ≤ n, ‖a j‖ ≤ B) (hb : ∀ j ≤ n, Scale H B j (b j)) :
    Term H n (∑ j ∈ range (n+1), (n.choose j : ℝ) * (B*B)) ‖convolution a b n‖ := by
  refine (sum _ (fun _ _ => by positivity) ?_).mono (norm_sum_le _ _)
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hv := hb (n-j) (by omega)
  have h := ((empty (H := H) (n := j) (ha j hj')).factor (norm_nonneg _) hB
    (hH _) hv.1 hv.2).scale (Nat.cast_nonneg (α := ℝ) (n.choose j))
  rw [Nat.add_sub_of_le hj'] at h
  apply h.mono
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact le_of_eq (by ring)

end C710.Deconvolution.Jet
