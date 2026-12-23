module

public import Insertion.ExactMatrix

@[expose] public section


/-! M17–M19, lines 1571–1575. The explicit alternating word sum, with and without index zero. -/
namespace C710.NoBLE.Finite

noncomputable section
open scoped NNReal
open Finset
def repeatRow (A : Mat) (v : V) : ℕ → V
  | 0 => v
  | n+1 => vm (repeatRow A v n) A

theorem repeat_power (A : Mat) (v : V) (n : ℕ) (i : Fin 3) :
    (repeatRow A v n i : ℝ) = ∑ j, (v j:ℝ) * (realMat A ^ n) j i := by
  induction n generalizing i with
  | zero => simp [repeatRow,Matrix.one_apply]
  | succ n ih =>
    rw [repeatRow,vm_entry]
    simp only [ih,pow_succ,Matrix.mul_apply,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring

theorem vm_sum (A : Mat) (x : V) (f : ℕ → V) (n : ℕ) :
    vm (x + ∑ i ∈ range n, f i) A = vm x A + ∑ i ∈ range n, vm (f i) A := by
  funext j
  simp only [vm,mv,dot,Pi.add_apply,Finset.sum_apply,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_comm

def insertAt (m : Inputs) (v : V) (skip : Bool) (j : ℕ) :=
  if skip ∧ j = 0 then (0:V)
  else vm (repeatRow m.B v j) (if j%2 = 0 then m.C1 else m.C2)

/-- At n=N−1 the last exponent is N−2−j. -/
def unfolded (m : Inputs) (u v : V) (skip : Bool) (n : ℕ) :=
  repeatRow m.D u n +
    ∑ j ∈ range n, repeatRow m.D (insertAt m v skip j) (n-1-j)

theorem unfold_succ (m : Inputs) (u v : V) (skip : Bool) (n : ℕ) :
    unfolded m u v skip (n+1) =
      vm (unfolded m u v skip n) m.D + insertAt m v skip n := by
  rw [unfolded,unfolded,vm_sum,repeatRow,sum_range_succ,← add_assoc,
    Nat.add_sub_cancel,Nat.sub_self,repeatRow]
  congr 2
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show n-j = (n-1-j)+1 by omega,repeatRow]

theorem unroll_state (m : Inputs) (n : ℕ) :
    exactState m n =
      ⟨repeatRow m.B (vector m.P) n,repeatRow m.B (vector m.I) n,
       unfolded m (mv m.A (vector m.hS)) (vector m.P) false n,
       unfolded m (vector m.hI) (vector m.I) true n,
       unfolded m (vector m.hI) (vector m.I) false n⟩ := by
  induction n with
  | zero => simp [exactState,start,unfolded,repeatRow]
  | succ n ih =>
    rw [exactState,ih]
    by_cases hn : n = 0 <;>
      simp [step,unfold_succ,insertAt,repeatRow,hn]

end
end C710.NoBLE.Finite
