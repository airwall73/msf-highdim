module

public import C710.Proofs.Numeric
public import Mathlib.Data.Sym.Card

@[expose] public section


/-! The two allocations of extra length in Appendix C. -/

noncomputable section
namespace C710.Splits

open Finset

variable {k n : ℕ}

/-- C09, lines 1090–1097. Extra lengths on the k ordered legs. -/
abbrev Extras (k n : ℕ) := {r : Fin k → ℕ // ∑ i, r i = n}

theorem multiplicity (r : Fin k → ℕ) (j : Fin k) :
    Multiset.count j (∑ i, Multiset.replicate (r i) i) = r j := by
  have he (s : Finset (Fin k)) :
      Multiset.count j (∑ i ∈ s, Multiset.replicate (r i) i) =
        ∑ i ∈ s, if i = j then r i else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi, Multiset.count_add, Multiset.count_replicate, ih]
  simpa using he univ

/-- C09, lines 1090–1097. Extra lengths correspond to a multiset of leg indices. -/
def extraEquiv (k n : ℕ) : Extras k n ≃ Sym (Fin k) n where
  toFun r := Sym.mk (∑ i, Multiset.replicate (r.val i) i) (by
    rw [Multiset.card_sum]
    simpa using r.property)
  invFun t := ⟨fun i => Multiset.count i (t : Multiset (Fin k)), by
    rw [Multiset.sum_count_eq_card (fun _ _ => mem_univ _), Sym.card_coe]⟩
  left_inv r := Subtype.ext (funext (multiplicity r.val))
  right_inv t := Sym.ext (Multiset.ext.mpr (multiplicity _))

/-- C09, lines 1090–1097. Splits have prescribed lower bounds and exact total n. -/
abbrev Lengths (m : Fin k → ℕ) (n : ℕ) :=
  {r : Fin k → ℕ // (∀ i, m i ≤ r i) ∧ ∑ i, r i = n}

def removeMinima (m : Fin k → ℕ) (h : ∑ i, m i ≤ n) :
    Lengths m n ≃ Extras k (n - ∑ i, m i) where
  toFun r := ⟨fun i => r.val i - m i, by
    rw [Finset.sum_tsub_distrib univ (fun i _ => r.property.1 i), r.property.2]⟩
  invFun r := ⟨fun i => r.val i + m i, fun _ => Nat.le_add_left _ _, by
    rw [sum_add_distrib, r.property, Nat.sub_add_cancel h]⟩
  left_inv r := Subtype.ext (funext fun i => Nat.sub_add_cancel (r.property.1 i))
  right_inv r := Subtype.ext (funext fun i => Nat.add_sub_cancel _ _)

/-- C09, lines 1090–1097. Each concatenated trail admits exactly the
displayed number of choices of k cuts subject to the leg minima. -/
theorem count_lengths (hk : 1 ≤ k) (m : Fin k → ℕ) (h : ∑ i, m i ≤ n) :
    Nat.card (Lengths m n) = (n - (∑ i, m i) + k - 1).choose (k - 1) := by
  rw [Nat.card_congr ((removeMinima m h).trans (extraEquiv _ _)), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin, ← Nat.choose_symm (show
      n - ∑ i, m i ≤ k + (n - ∑ i, m i) - 1 by omega)]
  congr 1 <;> omega

/-- C10, lines 1100–1104. Append the unspent extras less one as a slack slot. -/
def slack (k : ℕ) (hn : 0 < n) :
    {r : Fin k → ℕ // ∑ i, r i < n} ≃ Extras (k + 1) (n - 1) where
  toFun r := ⟨Fin.cons (n - 1 - ∑ i, r.val i) r.val, by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact Nat.sub_add_cancel (by have := r.property; omega)⟩
  invFun t := ⟨Fin.tail t.val, by
    have h := t.property
    rw [Fin.sum_univ_succ] at h
    change ∑ i : Fin k, t.val i.succ < n
    omega⟩
  left_inv r := Subtype.ext (funext fun i => by simp [Fin.tail])
  right_inv t := by
    apply Subtype.ext
    ext i
    cases i using Fin.cases with
    | zero =>
      have h := t.property
      rw [Fin.sum_univ_succ] at h
      change n - 1 - (∑ i : Fin k, t.val i.succ) = t.val 0
      omega
    | succ i => simp [Fin.tail]

/-- C10, lines 1096 and 1100–1104. With a connections left, exactly
binom(N−m+k−a−1,k−a) lists of previously exposed extras are possible. -/
theorem count_prefixes (N m k a : ℕ) (h : m < N) :
    Nat.card {r : Fin (k - a) → ℕ // ∑ i, r i < N - m} =
      (N - m + (k - a) - 1).choose (k - a) := by
  rw [Nat.card_congr ((slack _ (Nat.sub_pos_of_lt h)).trans (extraEquiv _ _)),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
    ← Nat.choose_symm (show N - m - 1 ≤ k - a + 1 + (N - m - 1) - 1 by omega)]
  congr 1 <;> omega

end C710.Splits
