module

public import Insertion.StripRoll

@[expose] public section


/-! PEEL, M13 (1091–1108, 1556). Charge the three types of
terminations to closed walks with zero, one or two legs left. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams

theorem pair_real (hp : p < pc nnSteps) :
    convPow (positiveTau nnSteps p) 2 = fun x => ENNReal.ofReal (pair p x) := by
  rw [Spread.pow_two]
  exact conv_ofReal (Bootstrap.nn_sum hp) (Bootstrap.nn_sum hp) (T_nn p) (T_nn p)

theorem even_T (p : unitInterval) (x : Point) : T p (-x) = T p x := by
  have he := congrFun (tau_move nn p (Equiv.refl _) (fun _ => true)) x
  have hn : move (Equiv.refl _) (fun _ => true) x = -x := rfl
  rw [Function.comp_apply,hn] at he
  exact he

theorem fold_pair (hp : p < pc nnSteps) (s : Finset Point) (y : Point) :
    ∑ x ∈ s, T p x * T p (x+y) ≤ pair p y := by
  rw [← ENNReal.ofReal_le_ofReal_iff (pair_pos _ _),← show
    convPow (positiveTau nnSteps p) 2 y = ENNReal.ofReal (pair p y) from congrFun (pair_real hp) y,
    Spread.pow_two,conv,ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (T_nn _ _) (T_nn _ _))]
  apply le_trans _ (ENNReal.sum_le_tsum (s.map (Equiv.neg Point).toEmbedding))
  rw [sum_map]
  refine sum_le_sum fun x _ => ?_
  change _ ≤ ENNReal.ofReal (T p (-x)) * ENNReal.ofReal (T p (y - -x))
  rw [even_T,sub_neg_eq_add,add_comm y,ENNReal.ofReal_mul (T_nn _ _)]

theorem fold_atom {g : Test} (hg : 0 ≤ g) (s : Finset Point) (y : Point) :
    ∑ x ∈ s, atom x*g (x+y) ≤ g y := by
  by_cases h : 0 ∈ s
  · rw [sum_eq_single_of_mem 0 h (fun x _ hx => by simp [atom,hx])]
    simp [atom]
  rw [sum_eq_zero fun x hx => by simp [atom,show x ≠ 0 from fun e => h (e ▸ hx)]]
  exact hg y

theorem price_pair {f g F : Test} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : ∀ s : Finset Point, ∀ y, ∑ x ∈ s, f x * g (x+y) ≤ F y)
    (p : unitInterval) (s : Finset Point) (n m : ℕ) :
    bill s (fun x i k => piece p n i f x * piece p m k g x) ≤
      (p:ℝ)^(n+m+4) * nb (n+m+4) F 0 := by
  have he : n+m+4 = n+1+(m+1)+2 := by omega
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (∑ x ∈ s, cross (n+1) (m+1) f g x) ≤ nb (n+m+4) F 0 by
      rw [he]; exact joined hf hg h s _ _) (pow_nonneg p.property.1 _))
  unfold bill cross
  have hh (i : Dir) (x : Point) : run (m+1+1) (rev i) g x = ∑ k ∈ univ.erase i, col (m+1) k g x := by
    rw [run,twice]; rfl
  simp only [hh,mul_sum]
  refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun i _ =>
    sum_congr rfl fun k _ => ?_)
  rw [piece,piece,show n+m+4 = n+2+(m+2) by omega,pow_add]
  unfold col
  ring

theorem bill_add (s : Finset Point) (f g : Row) :
    bill s (fun x i k => f x i k + g x i k) = bill s f + bill s g := by
  simp only [bill,sum_add_distrib]

theorem bill_sum (s : Finset Point) (r : ℕ) (f : ℕ → Row) :
    bill s (fun x i k => ∑ a ∈ range r, f a x i k) = ∑ a ∈ range r, bill s (f a) := by
  induction r with
  | zero => simp [bill]
  | succ n ih =>
    simp only [sum_range_succ]
    rw [bill_add,ih]

def charge (p : unitInterval) (n : ℕ) :=
  (∑ a ∈ range n, ((∑ b ∈ range (n-a), (p:ℝ)^(a+b+4) * nb (a+b+4) atom 0) +
    (p:ℝ)^(n+4) * nb (n+4) (T p) 0)) + (p:ℝ)^(n+4) * nb (n+4) (pair p) 0

theorem bill_le (hp : p < pc nnSteps) (s : Finset Point) (n : ℕ) :
    bill s (ticket p n) ≤ charge p n := by
  unfold ticket charge
  rw [bill_add,bill_sum]
  refine add_le_add (sum_le_sum fun a ha => ?_) (price_pair (T_nn p) (T_nn p) (fold_pair hp) p s n 0)
  simp only [roll,mul_add,mul_sum]
  rw [bill_add,bill_sum]
  refine add_le_add (sum_le_sum fun b _ => price_pair atom_nn atom_nn (fold_atom atom_nn) p s a b) ?_
  have h := price_pair atom_nn (T_nn p) (fold_atom (T_nn p)) p s a (n-a)
  rwa [Nat.add_sub_of_le (mem_range.mp ha).le] at h

end C710.NoBLE.Directed.Spatial.Cut.Strip
