module

public import Insertion.CutTable

@[expose] public section


/-! M19 and M24, lines 1571–1575, 1586–1592. Apply the two certified
matrix sums separately to the positive and negative spatial measures. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

variable {i : Fin 5} {f : ℕ → K} {w : Point → ℝ} {m : ℝ}

def parity (b : Bool) (n : ℕ) (x : ℝ) : ℝ := if n%2 = 0 then (if b then x else 0)
  else if b then 0 else x

theorem parity_nn {x : ℝ} (h : 0 ≤ x) (b : Bool) (n : ℕ) : 0 ≤ parity b n x ∧ parity b n x ≤ x := by
  unfold parity; split_ifs <;> simp [h]

theorem parity_le {x y : ℝ} (h : x ≤ y) (b : Bool) (n : ℕ) : parity b n x ≤ parity b n y := by
  unfold parity; split_ifs <;> simp [h]

open C710.NoBLE.Finite in
def partialCap (j : Fin 6) (i : Fin 5) (b : Bool) :=
  (if b then lowZero j i else lowOne j i) +
    ((values (if b then (totals j).1 else (totals j).2) i:ℝ) + 2*envelope 50)

open C710.NoBLE.Finite in
theorem cap_price (j : Fin 6) (i : Fin 5) (b : Bool) :
    Allowance (fun n => parity b n (matrixRate (inputs j) i n))
      ((values (if b then (totals j).1 else (totals j).2) i:ℝ) + 2*envelope 50) := by
  have ht : test (inputs j) := by
    obtain ⟨a,c,d,e,f,g⟩ := test_all
    fin_cases j
    · exact a
    · exact c
    · exact d
    · exact e
    · exact f
    exact g
  have he : Enclosed (inputs j) (totals j) := by
    obtain ⟨a,c,d,e,f,g⟩ := all_boxes
    fin_cases j
    · exact a
    · exact c
    · exact d
    · exact e
    · exact f
    exact g
  let g := fun n => parity b n (matrixRate (inputs j) i n)
  have hn (n) : 0 ≤ matrixRate (inputs j) i n := by unfold matrixRate; split <;> positivity
  have h (n) : 0 ≤ g n := (parity_nn (hn n) b n).1
  have hh (n) (hn' : 50 ≤ n) : g n ≤ envelope n := by
    apply (parity_nn (hn n) b n).2.trans
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    rw [matrixRate,ite_eq_right (by omega : ¬n+2 < 2),Nat.add_sub_cancel]
    exact order_price ht n i
  obtain ⟨hs,ha⟩ := omitted h hh
  have hs' := (summable_nat_add_iff 50).mp hs
  refine ⟨hs',?_⟩
  rw [← hs'.sum_add_tsum_nat_add 50,show 50 = 2+48 from rfl,sum_range_add]
  apply add_le_add _ ha
  have hz : ∑ n ∈ range 2, g n = 0 := by simp [sum_range_succ,g,parity,matrixRate]
  rw [hz,zero_add]
  have hm (n : ℕ) : g (2+n) = parity b n (atOrder (inputs j) n i) := by
    simp only [g,matrixRate,ite_eq_right (by omega : ¬ 2+n < 2),Nat.add_sub_cancel_left,
      parity,show (2+n)%2 = n%2 by omega]
  simp_rw [hm]
  cases b
  · simpa only [oddSum,Finset.sum_apply,NNReal.coe_sum,ite_apply,Pi.zero_apply,
      parity,Bool.false_eq_true,ite_false,ite_true,NNReal.coe_zero,apply_ite NNReal.toReal]
      using NNReal.coe_le_coe.mpr (he.2 i)
  simpa only [evenSum,Finset.sum_apply,NNReal.coe_sum,ite_apply,Pi.zero_apply,
    parity,ite_true,NNReal.coe_zero,apply_ite NNReal.toReal] using NNReal.coe_le_coe.mpr (he.1 i)

def component (b : Bool) (f : ℕ → K) (x : Point) := ∑' n, parity b n |(f n).fn x|

theorem component_nn (b : Bool) (f : ℕ → K) (x : Point) : 0 ≤ component b f x :=
  tsum_nonneg fun _ => (parity_nn (abs_nonneg _) _ _).1

theorem part_sum (h : Bound f m) (x) (b : Bool) :
    Summable (fun n => parity b n |(f n).fn x|) :=
  (h.joint.abs.prod_symm.prod_factor x).of_nonneg_of_le
    (fun _ => (parity_nn (abs_nonneg _) _ _).1) (fun _ => (parity_nn (abs_nonneg _) _ _).2)

theorem component_add (h : Bound f m) (x) :
    component true f x + component false f x = (positiveSum f h).fn x := by
  rw [component,component,← (part_sum h x true).tsum_add (part_sum h x false)]
  exact tsum_congr fun n => by simp [parity]; split <;> simp

theorem component_le (s : Column j i f w) (h : Bound f m) (b : Bool) (t : Finset Point) :
    ∑ x ∈ t, component b f x * w x ≤ partialCap j i b := by
  have ha := cap_price j i b
  have hg := hasSum_sum (s:=t) fun x _ => ((part_sum h x b).hasSum.mul_right (w x))
  let d := fun n : ℕ => if n = 0 then Finite.lowZero j i else if n = 1 then Finite.lowOne j i else 0
  have hd : HasSum (fun n => parity b n (d n)) (if b then Finite.lowZero j i else Finite.lowOne j i) := by
    convert hasSum_sum_of_ne_finset_zero (s:=range 2) (f:=fun n => parity b n (d n)) (by
      intro n hn
      simp only [mem_range] at hn
      simp [d,parity,show n ≠ 0 by omega,show n ≠ 1 by omega]) using 1
    · cases b <;> simp [sum_range_succ,d,parity]
    infer_instance
  apply le_trans _ (add_le_add le_rfl ha.bound)
  refine hasSum_le ?_ hg (hd.add ha.sum.hasSum)
  intro n
  have he : ∑ x ∈ t, |(f n).fn x| * w x ≤ d n + Finite.matrixRate (Finite.inputs j) i n := by
    match n with
    | 0 => simpa [d,Finite.matrixRate] using s.zero t
    | 1 => simpa [d,Finite.matrixRate] using s.one t
    | n+2 => simpa [d,Finite.matrixRate] using s.later n t
  unfold parity
  split_ifs <;> simp [he]

end C710.NoBLE.Directed.Spatial.Cut
