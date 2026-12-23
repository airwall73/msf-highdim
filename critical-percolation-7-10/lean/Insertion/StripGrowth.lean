module

public import Insertion.StripRatio

@[expose] public section


/-! M17–M19, lines 1571–1575. The weighted state dominates a
fixed multiple of the mass state from its second update onwards. -/
noncomputable section
namespace C710.NoBLE.Finite.Extra
open Finset
open scoped NNReal
variable {m : Inputs} {n : ℕ}

def entry (A : Mat) (i k : Fin 3) := vector (A.atFin i) k

theorem vm_apply (A : Mat) (v : V) (k : Fin 3) :
    vm v A k = ∑ i, entry A i k * v i := by
  unfold vm mv dot
  refine sum_congr rfl fun i _ => ?_
  fin_cases i <;> fin_cases k <;> rfl

def growth (m : Inputs) (c : ℝ≥0) (C : Mat) := ∀ i k,
  60 * entry m.B i k ≤ c * entry m.D i k + 100 * entry C i k

theorem increase {c : ℝ≥0} {C : Mat} (h : growth m c C)
    {v : Exact} (hv : multiple c v.p ≤ multiple 100 v.w) :
    multiple 60 (vm v.p m.B) ≤ multiple 100 (vm v.w m.D + vm v.p C) := by
  intro k
  simp only [multiple,Pi.add_apply,vm_apply,mul_add,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := mul_le_mul_of_nonneg_left (hv i) (show 0 ≤ entry m.D i k from zero_le)
  simp only [multiple] at ht
  apply (show 60*(entry m.B i k*v.p i) ≤
    (c*entry m.D i k+100*entry C i k)*v.p i by
      rw [← mul_assoc]; exact mul_le_mul' (h i k) le_rfl).trans
  rw [add_mul,mul_assoc 100 (entry C i k)]
  exact add_le_add (by simpa only [mul_assoc,mul_left_comm,mul_comm] using ht) le_rfl

def improves (m : Inputs) := growth m 29 m.C2 ∧ growth m 60 m.C1

theorem wide {m : Inputs} (h : improves m)
    (hu : multiple 29 (exactState m 1).p ≤ multiple 100 (exactState m 1).w)
    (n : ℕ) : multiple 60 (exactState m (n+2)).p ≤ multiple 100 (exactState m (n+2)).w := by
  induction n with
  | zero => exact increase (v:=exactState m 1) h.1 hu
  | succ n ih =>
    have he : growth m 60 m.C2 := by
      intro i k
      exact (h.1 i k).trans (add_le_add (mul_le_mul' (by norm_num : (29:ℝ≥0) ≤ 60) le_rfl) le_rfl)
    rw [exactState]
    exact increase (v:=exactState m (n+2)) (C:=if (n+2)%2 = 0 then m.C1 else m.C2)
      (by split; exact h.2; exact he) ih

theorem dot_vm (v w : V) (A : Mat) : dot (vm v A) w = dot v (mv A w) := by
  simp only [dot,vm_apply,sum_mul,mv,mul_sum,entry]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem dot_add (v w z : V) : dot (v+w) z = dot v z + dot w z := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

def pays (m : Inputs) (C H : Mat) := ∀ i,
  15 * mv m.B (Y m) i ≤ 3/5 * mv m.D (vector m.E) i +
    mv C (vector m.E) i + mv m.B (W m H) i

theorem covers {C H : Mat} (h : pays m C H) {v : Exact}
    (hv : multiple 60 v.p ≤ multiple 100 v.w) :
    15 * dot (vm v.p m.B) (Y m) ≤
      dot (vm v.w m.D + vm v.p C) (vector m.E) + dot (vm v.p m.B) (W m H) := by
  simp only [dot_add,dot_vm]
  simp only [dot,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht : 3/5 * v.p i ≤ v.w i := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ≥0) < 100)
    rw [← mul_assoc,show (100:ℝ≥0)*(3/5) = 60 by norm_num]
    exact hv i
  rw [mul_left_comm]
  apply (mul_le_mul' le_rfl (h i)).trans
  rw [mul_add,mul_add,← mul_assoc (v.p i) (3/5),mul_comm (v.p i) (3/5)]
  exact add_le_add (add_le_add (mul_le_mul' ht le_rfl) le_rfl) le_rfl
end C710.NoBLE.Finite.Extra
