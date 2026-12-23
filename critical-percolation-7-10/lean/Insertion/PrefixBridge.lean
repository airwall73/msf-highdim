module

public import Insertion.ShellBound

@[expose] public section


/-! Q07 and N15, lines 558–574. The exact price for a walk of total
length s preceded by a prescribed number of unmarked steps. No
division by an endpoint probability is used. -/
noncomputable section
namespace C710.Shell

open Orbit Finset WalkBridge Triangle Diagrams StartingPoint
open scoped ENNReal

def part : ℕ → ℕ → Point → ℝ
  | 0, t => bridge t
  | _+1, 0 => fun _ => 0
  | l+1, t+1 => Lace.average nnSteps (part l t)

theorem part_pos (l t : ℕ) (x : Point) : 0 ≤ part l t x := by
  induction l generalizing t x with
  | zero => exact mul_nonneg (by positivity : 0 ≤ ((t:ℝ)+1)*(t+2*euclidean x^2)/6) (P_pos _ _)
  | succ l ih =>
    cases t with
    | zero => exact le_rfl
    | succ t =>
      rw [part,Lace.average_sum nn.finite]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ih _ _)

theorem empty (l t : ℕ) (x : Point) (ht : t ≤ l) : part l t x = 0 := by
  induction l generalizing t x with
  | zero =>
    have : t = 0 := by omega
    subst t
    by_cases h : x = 0 <;> simp [part,bridge,P,euclidean,h]
  | succ l ih =>
    cases t with
    | zero => rfl
    | succ t => simp [part,Lace.average_sum nn.finite,fun x => ih t x (by omega)]

theorem part_le (l t : ℕ) (x : Point) : part l t x ≤ bridge t x := by
  induction l generalizing t x with
  | zero => exact le_rfl
  | succ l ih =>
    cases t with
    | zero => exact (part_pos 0 0 x)
    | succ t =>
      rw [part,bridge_step,Lace.average_sum nn.finite,Lace.average_sum nn.finite]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        (sum_le_sum fun _ _ => ih _ _) (by positivity))
        (mul_nonneg (sq_nonneg _) (P_pos _ _))

theorem part_eq (l : ℕ) (x : Point) :
    ENNReal.ofReal (walkPrefix l x) = series (part l) x := by
  rw [← (prefix_exact l x).2]
  induction l generalizing x with
  | zero => exact congrFun weighted_sum x
  | succ l ih =>
    have he : walkDiagram 1 (l+1) = conv J (walkDiagram 1 l) := by
      unfold walkDiagram
      conv_lhs => rhs; rw [convPow]
      rw [← conv_assoc,conv_comm _ J]
    rw [he,funext ih,series,tsum_eq_zero_add' ENNReal.summable]
    simp only [part,ENNReal.ofReal_zero,zero_add,series,conv,← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun t => ?_
    exact average_real (part_pos l t) x

theorem push (u : Point → ℝ) {s : ℕ} {c a b : ℝ}
    (h : ∀ y, c*u y = (a+b*euclidean y^2)*P s y) (x : Point) :
    (s+1:ℝ)*c*Lace.average nnSteps u x =
      (((s+1:ℝ)*a + b*((s+1:ℝ)+((s:ℝ)-1)*euclidean x^2)) * P (s+1) x) := by
  have ha : c*Lace.average nnSteps u x = a*P (s+1) x +
      b*Lace.average nnSteps (fun y => euclidean y^2 * P s y) x := by
    simp only [Lace.average_sum nn.finite,P,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    linear_combination (degree nnSteps : ℝ)⁻¹ * h (x-y)
  linear_combination ((s:ℝ)+1)*ha + b*mean_square s x

/-- Conditional second moment multiplied through by s(s−1). Here
s=n+l and n counts steps after the unmarked prefix. -/
theorem formula (l n : ℕ) (hn : 1 ≤ n) (x : Point) :
    let s : ℝ := n+l
    6*s*(s-1)*part l (n+l) x =
      ((n:ℝ)+1)*n*(s*(s-1)+2*(l:ℝ)*s+2*((n:ℝ)-1)*euclidean x^2)*P (n+l) x := by
  induction l generalizing x with
  | zero =>
    dsimp
    rw [part,bridge]
    by_cases h : n = 1
    · subst n; norm_num
    ring
  | succ l ih =>
    let s : ℝ := n+l
    let a := ((n:ℝ)+1)*n*(s*(s-1)+2*(l:ℝ)*s)
    let b := ((n:ℝ)+1)*n*(2*((n:ℝ)-1))
    by_cases h : n+l = 1
    · obtain ⟨rfl,rfl⟩ : n = 1 ∧ l = 0 := by omega
      have he := mean_square 1 x
      have ha : Lace.average nnSteps (part 0 1) x =
          (P 2 x + 2*Lace.average nnSteps (fun y => euclidean y^2*P 1 y) x)/3 := by
        rw [show P 2 = Lace.average nnSteps (P 1) from rfl]
        simp only [part,bridge,Lace.average_sum nn.finite,mul_sum,← sum_add_distrib,sum_div]
        exact sum_congr rfl fun _ _ => by push_cast; ring
      dsimp
      rw [part,ha]
      norm_num at he ⊢
      linarith
    have step := push (part l (n+l)) (s := n+l) (c := 6*s*(s-1)) (a := a) (b := b)
      (fun y => (ih y).trans (by unfold a b s; ring)) x
    have hp : 0 < s-1 := sub_pos.mpr (by
      unfold s; exact_mod_cast (show 1 < n+l by omega))
    dsimp only
    rw [show part (l+1) (n+(l+1)) = Lace.average nnSteps (part l (n+l)) from rfl,
      Nat.cast_succ, Nat.add_succ n l]
    apply mul_left_cancel₀ hp.ne'
    dsimp only [a,b,s] at step ⊢
    push_cast at step
    linear_combination step

end C710.Shell
