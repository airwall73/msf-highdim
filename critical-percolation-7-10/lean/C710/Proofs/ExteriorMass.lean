module

public import C710.Proofs.CutChain

@[expose] public section


/-! One-ended summation of the two exterior pieces in §2.2. -/

noncomputable section
namespace C710.Isolation

open Blocks
open scoped ENNReal

variable {A B C : Type} {c r M : ℝ≥0∞}

/-- L10, lines 214–218. Outgoing mass bound, uniform in the exposed pair. -/
def Cost (P : Matrix A B) (c : ℝ≥0∞) := ∀ x, ∑' y, P x y ≤ c

/-- L10, lines 214–218. We can enlarge a uniform bound. -/
theorem Cost.mono {P : Matrix A B} {b : ℝ≥0∞} (hp : Cost P c) (h : c ≤ b) :
    Cost P b := fun x => (hp x).trans h

/-- L10, lines 214–218. Summing a nonnegative product from its root
multiplies the two outgoing costs. -/
theorem Cost.join {P : Matrix A B} {Q : Matrix B C} {b : ℝ≥0∞}
    (hp : Cost P c) (hq : Cost Q b) : Cost (P ◇ Q) (c*b) := by
  intro x
  unfold Isolation.join
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (hq y)).trans
    (by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' (hp x) le_rfl)

namespace Chain

variable (K : Chain A B)

/-- L10, lines 214–218. Charge r for each ordinary pair on the left. -/
theorem front_clean (n : ℕ) (ha : Cost K.left M)
    (hp : ∀ i < n, Cost (K.P i ◇ K.Q i) r) : Cost (K.front n) (M*r^n) := by
  induction n with
  | zero => simpa [front] using ha
  | succ n ih =>
    rw [front,pow_succ,← mul_assoc]
    exact (ih (fun i hi => hp i (by omega))).join (hp n (by omega))

/-- L10, lines 214–218. Start at the right root with the reversed
pairs. The outgoing order is Pᵀ then Qᵀ. -/
theorem back_clean (i n : ℕ) (ha : Cost K.right M)
    (hp : ∀ j, i ≤ j → j < i+n → Cost (rev (K.P (j+1)) ◇ rev (K.Q j)) r) :
    Cost (K.back i n) (M*r^n) := by
  induction n generalizing i with
  | zero => simpa [back] using ha
  | succ n ih =>
    rw [back,pow_succ,← mul_assoc]
    exact (ih (i+1) (fun j hj hk => hp j (by omega) (by omega))).join
      (hp i le_rfl (by omega))

/-- L10, lines 215–218. At most one exceptional pair on the left.
A mark in the initial triangle needs no exception in the pair list.
The estimate is valid also for zero rate and empty exteriors. -/
theorem front_marked (n m : ℕ) (hM : 1 ≤ M) (hr : r ≤ 1) (ha : Cost K.left M)
    (hp : ∀ i < n, Cost (K.P i ◇ K.Q i) (if i = m then M else r)) :
    Cost (K.front n) (M*M*r^(n-1)) := by
  induction n with
  | zero =>
    simp only [front,Nat.zero_sub,pow_zero,mul_one]
    exact ha.mono (le_mul_of_one_le_right' hM)
  | succ n ih =>
    rw [front,Nat.succ_sub_one]
    by_cases h : n = m
    · have hh := K.front_clean n ha (r := r) fun i hi => by
        simpa only [ite_eq_right (by omega : i ≠ m)] using hp i (by omega)
      have he := hp n (by omega)
      rw [ite_eq_left h] at he
      simpa only [mul_right_comm M (r^n) M] using hh.join he
    have he := hp n (by omega)
    rw [ite_eq_right h] at he
    apply ((ih fun i hi => hp i (by omega)).join he).mono
    rw [mul_assoc,← pow_succ]
    exact mul_le_mul' le_rfl (by cases n <;> simp [hr])

/-- L10, lines 215–218. The same single loss on the right, with the
exceptional index in the original left-to-right numbering. -/
theorem back_marked (i n m : ℕ) (hM : 1 ≤ M) (hr : r ≤ 1) (ha : Cost K.right M)
    (hp : ∀ j, i ≤ j → j < i+n →
      Cost (rev (K.P (j+1)) ◇ rev (K.Q j)) (if j = m then M else r)) :
    Cost (K.back i n) (M*M*r^(n-1)) := by
  induction n generalizing i with
  | zero =>
    simp only [back,Nat.zero_sub,pow_zero,mul_one]
    exact ha.mono (le_mul_of_one_le_right' hM)
  | succ n ih =>
    rw [back,Nat.succ_sub_one]
    by_cases h : i = m
    · have hh := K.back_clean (i+1) n ha (r := r) fun j hj hk => by
        simpa only [ite_eq_right (by omega : j ≠ m)] using hp j (by omega) (by omega)
      have he := hp i le_rfl (by omega)
      rw [ite_eq_left h] at he
      simpa only [mul_right_comm M (r^n) M] using hh.join he
    have he := hp i le_rfl (by omega)
    rw [ite_eq_right h] at he
    apply ((ih (i+1) fun j hj hk => hp j (by omega) (by omega)).join he).mono
    rw [mul_assoc,← pow_succ]
    exact mul_le_mul' le_rfl (by cases n <;> simp [hr])

end Chain

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- L03 and L10, lines 191–195 and 214–218. Reversing an actual pair
is equivalent to swapping the two ports in both exposed pairs. -/
theorem reversed_pair (h : Admissible S) (p : unitInterval) (a b : Pair d) :
    (rev (first (positiveTau S p) (smeared S p)) ◇ rev (second (positiveTau S p))) a b =
    pair (positiveTau S p) (smeared S p) (positiveTau S p) a.swap b.swap := by
  obtain ⟨ht,hx⟩ := even_lines h p
  unfold join rev pair
  rw [← (Equiv.prodComm (Site d) (Site d)).tsum_eq
    (fun y => first (smeared S p) (positiveTau S p) a.swap y * second (positiveTau S p) y b.swap)]
  apply tsum_congr
  intro y
  simpa only [Equiv.prodComm_apply,Prod.swap_swap,reverse_second ht] using
    congrArg (fun z => z * second (positiveTau S p) b y)
      (reverse_first ht hx a.swap y.swap)

/-- L03 and L10, lines 191–195 and 214–218. No new assumption on the
costs of ordinary pairs in either direction, including at the ends. -/
theorem ordinary (h : Admissible S) (hb : blockBound S p r) :
    Cost (triangle (positiveTau S p)) (tDiagram S p) ∧
    Cost (first (positiveTau S p) (smeared S p) ◇ second (positiveTau S p)) r ∧
    Cost (rev (first (positiveTau S p) (smeared S p)) ◇ rev (second (positiveTau S p))) r := by
  obtain ⟨hl,hr,ha⟩ := intact h hb
  refine ⟨ha,hl,fun a => ?_⟩
  simp_rw [reversed_pair h p]
  exact ((Equiv.prodComm (Site d) (Site d)).tsum_eq
    (pair (positiveTau S p) (smeared S p) (positiveTau S p) a.swap)).le.trans (hr _)

end C710.Isolation
