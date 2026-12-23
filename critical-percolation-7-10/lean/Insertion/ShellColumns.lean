module

public import Insertion.PrefixBridge

@[expose] public section


/-! Q07, N14–N15. Convert the checked integer prices into upper
bounds on the actual coefficients and the weighted columns. -/
noncomputable section
namespace C710.Shell

open Orbit Triangle WalkBridge Finset Diagrams StartingPoint
open scoped ENNReal

variable {d : Sheet} {N m k l b : ℕ} {x : Point}

theorem base_price (l t : ℕ) (x : Point) :
    6*part l t x ≤ (top 1 (l1 x) t : ℝ)*P t x := by
  apply (mul_le_mul_of_nonneg_left (part_le l t x) (by norm_num : (0:ℝ) ≤ 6)).trans
  unfold bridge
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (P_pos _ _)
  simp only [top,flat,Cubic.val]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (square x) (by positivity : 0 ≤ (t:ℝ)+1)]

theorem early_price (l t : ℕ) (x : Point) :
    6*part l t x ≤ (charge 1 (l1 x) l t : ℝ)/divisor 1 t*P t x := by
  by_cases ht : t ≤ l
  · rw [empty _ _ _ ht,mul_zero]
    exact mul_nonneg (by positivity) (P_pos _ _)
  by_cases hs : 2 ≤ t
  · have hn : 1 ≤ t-l := by omega
    have hc := formula l (t-l) hn x
    rw [Nat.sub_add_cancel (by omega : l ≤ t)] at hc
    dsimp only at hc
    have he : ((t-l:ℕ):ℝ)+l = t := by
      rw [← Nat.cast_add,Nat.sub_add_cancel (by omega)]
    rw [he] at hc
    have hp : (0:ℝ) < t*((t:ℝ)-1) := mul_pos (by positivity)
      (sub_pos.mpr (by exact_mod_cast (show 1 < t by omega)))
    simp only [charge,ite_true,hs,divisor,true_and]
    rw [Nat.cast_mul (α := ℝ) t (t-1),Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,
      div_mul_eq_mul_div,le_div_iff₀ hp]
    rw [show 6*part l t x*((t:ℝ)*(t-1)) = 6*t*((t:ℝ)-1)*part l t x by ring,hc]
    apply mul_le_mul_of_nonneg_right _ (P_pos _ _)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,
      Nat.cast_add,Nat.cast_mul t (t-1),Nat.cast_sub (by omega : 1 ≤ t),
      Nat.cast_mul _ (l1 x ^ 2),Nat.cast_mul 2 (t-l-1),Nat.cast_sub hn]
    push_cast
    have hn' : 0 ≤ ((t-l:ℕ):ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (square x) (mul_nonneg (by norm_num) hn')
  have hl : l = 0 := by omega
  simpa [charge,divisor,hl,hs] using base_price l t x

theorem Sheet.weighted_one (h : d.test N 1 k l b = true) (hx : l1 x = k) (hk : k ≤ 10)
    (h0 : k = 0 → l = 6) : walkPrefix l x ≤ (b:ℝ)/10^12 := by
  subst k
  refine Sheet.verify h rfl hk (fun hz => ⟨rfl,h0 hz⟩) (part_eq l x) (fun n => part_pos _ _ _) ?_
  intro n
  unfold fee
  split
  · exact early_price _ _ _
  exact base_price _ _ _

theorem Sheet.weighted_zero (h : d.test N 0 k 0 b = true) (hx : l1 x = k) (hk : k ≤ 10)
    (h0 : k ≠ 0) : euclidean x^2 * coeff 1 0 x ≤ (b:ℝ)/10^12 := by
  have hw : ENNReal.ofReal (euclidean x^2 * coeff 1 0 x) = series weighted x := by
    rw [← zero_exact,walkDiagram,show convPow (positiveStep nnSteps) 0 = Spread.atom 10 from rfl,
      Spread.conv_atom_right,show convPow walkGreen 0 = Spread.atom 10 from rfl,
      Spread.conv_atom_right,green]
    simp only [series,weighted,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.tsum_mul_left]
  refine Sheet.verify h hx hk (fun hz => (h0 hz).elim) hw
    (fun n => mul_nonneg (sq_nonneg _) (P_pos _ _)) (fun n => ?_)
  rw [weighted,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (P_pos _ _)
  simp [fee,charge,top,flat,Cubic.val,divisor,← hx]
  exact square x

def fourth (n : ℕ) (x : Point) := ((n:ℝ)+1)*(n+2)*(n+3)/6 * P n x

theorem fourth_pos (n : ℕ) (x : Point) : 0 ≤ fourth n x :=
  mul_nonneg (by positivity) (P_pos n x)

theorem fourth_eq : convPow walkGreen 4 = series fourth := by
  rw [convPow,conv_comm,thrice_eq]
  apply green_sum thrice_pos fourth_pos
  · funext x; norm_num [thrice,fourth]
  intro t x
  simp only [fourth,thrice,Nat.cast_succ,P,Lace.average_sum nn.finite,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

theorem Sheet.power_bound (h : d.test N m k 0 b = true) (hx : l1 x = k)
    (hk : k ≤ 10) (h0 : k ≠ 0) (hm : 2 ≤ m) (hm' : m ≤ 4) :
    coeff m 0 x ≤ (b:ℝ)/10^12 := by
  have he : ENNReal.ofReal (coeff m 0 x) = convPow walkGreen m x := by
    rw [exact_power (by omega : 2*m < 10)]; rfl
  have hz : k = 0 → m = 1 ∧ 0 = 6 := fun hh => (h0 hh).elim
  interval_cases m
  · rw [twice_eq] at he
    refine Sheet.verify h hx hk hz he (fun n => twice_pos n x) (fun n => ?_)
    simp [fee,divisor,charge,top,flat,Cubic.val,twice]
    exact le_of_eq (by ring)
  · rw [thrice_eq] at he
    refine Sheet.verify h hx hk hz he (fun n => thrice_pos n x) (fun n => ?_)
    simp [fee,divisor,charge,top,flat,Cubic.val,thrice]
    exact le_of_eq (by ring)
  · rw [fourth_eq] at he
    refine Sheet.verify h hx hk hz he (fun n => fourth_pos n x) (fun n => ?_)
    simp [fee,divisor,charge,top,flat,Cubic.val,fourth]
    exact le_of_eq (by ring)

end C710.Shell
