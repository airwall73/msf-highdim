module

public import Insertion.ExactMatrix

@[expose] public section


/-! M17–M19, lines 1571–1575. Sum the five exact diagram prices over each parity through order 49. -/
namespace C710.NoBLE.Finite

noncomputable section
open scoped NNReal
open Finset

theorem values_add (a b : Five) : values (add a b) = values a + values b := by
  funext i
  fin_cases i <;> simp [values,add,units_add]

theorem values_zero : values zero = 0 := by
  funext i
  fin_cases i <;> simp [values,zero,units]

def atOrder (m : Inputs) (n : ℕ) := exactTerm m (n+2) (exactState m (n+1))

def evenSum (m : Inputs) (n : ℕ) : Amount :=
  ∑ j ∈ range n, if j%2 = 0 then atOrder m j else 0

def oddSum (m : Inputs) (n : ℕ) : Amount :=
  ∑ j ∈ range n, if j%2 = 0 then 0 else atOrder m j

theorem parity (m : Inputs) (n : ℕ) :
    evenSum m n ≤ values (run m n).even ∧ oddSum m n ≤ values (run m n).odd := by
  induction n with
  | zero => simp [evenSum,oddSum,run,values_zero]
  | succ n ih =>
    have ht : atOrder m n ≤ values (term m (n+2) (advance m n (run m n).state)) :=
      bounds_term (bounds_step (bounds_state m n) m n) m (n+2)
    rw [evenSum,oddSum,sum_range_succ,sum_range_succ,run]
    by_cases hn : n%2 = 0
    · simp only [hn,ite_true,values_add,add_zero]
      exact ⟨add_le_add ih.1 ht,ih.2⟩
    simp only [ite_eq_right hn,values_add,add_zero]
    exact ⟨ih.1,add_le_add ih.2 ht⟩

def Enclosed (m : Inputs) (t : Five × Five) : Prop :=
  evenSum m 48 ≤ values t.1 ∧ oddSum m 48 ≤ values t.2

theorem enclosed {m : Inputs} {t : Five × Five} (h : Verified m t) : Enclosed m t := by
  rw [← h.price]
  exact parity m 48

theorem all_boxes :
    Enclosed m0 t0 ∧ Enclosed m1 t1 ∧ Enclosed m2 t2 ∧ Enclosed m3 t3 ∧
      Enclosed m4 t4 ∧ Enclosed m5 t5 :=
  ⟨enclosed matrix0,enclosed matrix1,enclosed matrix2,enclosed matrix3,
   enclosed matrix4,enclosed matrix5⟩

end
end C710.NoBLE.Finite
