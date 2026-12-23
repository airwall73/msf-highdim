module

public import Insertion.RationalGrid
public import Insertion.Census

@[expose] public section


/-! A08–A11, lines 886–896. Passage from the rational sum on the
entire grid to the weighted sum over the half-alphabet. -/

noncomputable section
namespace C710.BallCount.Grid
open Finset Polynomial

variable {P : ℕ} [NeZero P]

def signs (t i : ℕ) := if i = 0 ∨ i = t then 1 else 2

theorem fold_neg (k j : ℕ) (hk : k ≤ P) :
    fold P ((P-k)*j) = fold P (k*j) := by
  let z : ZMod P := ↑(k*j)
  have he : (((P-k)*j:ℕ) : ZMod P) = -z := by
    simp [z,Nat.cast_sub hk]
  unfold fold
  rw [← ZMod.val_natCast, he, ← ZMod.val_natCast]
  change min (-z).val (P-(-z).val) = min z.val (P-z.val)
  by_cases hz : z = 0
  · rw [hz, neg_zero]
  have : NeZero z := ⟨hz⟩
  rw [ZMod.val_neg_of_ne_zero, Nat.sub_sub_self (ZMod.val_lt z).le, min_comm]

theorem factor_neg (R : ℕ) (w : ℕ → ℕ) (k : ℕ) (hk : k ≤ P) :
    factor R P w (P-k) = factor R P w k := by
  unfold factor entry
  simp_rw [fun j => fold_neg k j hk]

omit [NeZero P] in
theorem mirrored {t : ℕ} (f : ℕ → ℕ) (he : P = 2*(t+1))
    (hf : ∀ k ≤ P, f (P-k) = f k) :
    ∑ k ∈ range P, f k = ∑ k ∈ range (t+1+1), signs (t+1) k * f k := by
  have hP : P = t+1+1 + t := by omega
  rw [hP, sum_range_add, sum_range_succ, sum_range_succ' f t,
    sum_range_succ (fun k => signs (t+1) k * f k),
    sum_range_succ' (fun k => signs (t+1) k * f k) t]
  have h₁ : ∑ k ∈ range t, f (t+1+1+k) = ∑ k ∈ range t, f (k+1) := by
    rw [← sum_range_reflect (fun k => f (k+1)) t]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [show t+1+1+k = P-(t-1-k+1) by omega,hf _ (by omega)]
  have h₂ : ∑ k ∈ range t, signs (t+1) (k+1) * f (k+1) =
      2 * ∑ k ∈ range t, f (k+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    rw [signs,ite_eq_right (by omega)]
  rw [h₁,h₂, show signs (t+1) 0 = 1 by simp [signs],
    show signs (t+1) (t+1) = 1 by simp [signs]]
  ring

theorem sum_factor (f : ℚ[X] → ℕ) (R : ℕ) (w : ℕ → ℕ) {t : ℕ} (he : P = 2*(t+1)) :
    ∑ z : ZMod P, f (factor R P w z.val) =
      ∑ k ∈ range (t+1+1), signs (t+1) k * f (factor R P w k) := by
  refine Eq.trans ?_ (mirrored (fun k => f (factor R P w k)) he
    (fun k hk => congrArg f (factor_neg R w k hk)))
  apply sum_bij (fun z _ => z.val)
  · exact fun z _ => mem_range.mpr (ZMod.val_lt z)
  · exact fun _ _ _ _ h => ZMod.val_injective P h
  · exact fun k hk => ⟨k,mem_univ _, by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hk)]⟩
  · exact fun _ _ => rfl

theorem all_words (R : ℕ) (w : ℕ → ℕ) (f : ℚ[X] → ℕ) {t : ℕ} (he : P = 2*(t+1))
    (d : ℕ) (p : ℚ[X]) :
    ∑ x : Node d P, f (p * product R w x) =
      Census.words (factor R P w) (signs (t+1)) f (t+1) d p := by
  induction d generalizing p with
  | zero => simp [product,Census.words]
  | succ d ih =>
    let g := fun x : Node (d+1) P => f (p * product R w x)
    have hc (z : ZMod P) (x : Node d P) :
        g (Fin.cons z x) = f (p * factor R P w z.val * product R w x) := by
      simp [g,product,Fin.prod_univ_succ,mul_assoc]
    change ∑ x, g x = _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => ZMod P)) g, Fintype.sum_prod_type]
    change (∑ z : ZMod P, ∑ x : Node d P, g (Fin.cons z x)) = _
    simp_rw [hc, ih]
    exact sum_factor (fun u => Census.words (factor R P w) (signs (t+1)) f (t+1) d (p*u)) R w he

/-- Sum over counts of the folded frequencies, removing the single
constant word. Its summand is subtracted even when rounding is totalized
at a zero or negative lower gap. -/
def compressed (d R P m h : ℕ) (w : ℕ → ℕ) :=
  Census.count (factor R P w) (signs (P/2)) (rounded m R h) (P/2) d 1 -
    rounded m R h ((factor R P w 0)^d)

theorem compressed_eq {t : ℕ} (he : P = 2*(t+1)) (d R m h : ℕ) (w : ℕ → ℕ) :
    compressed d R P m h w = totalCost d R P m h w := by
  classical
  have h₀ : product R w (0 : Node d P) = (factor R P w 0)^d := by simp [product]
  rw [compressed,show P/2 = t+1 by omega,Census.count_eq, ← all_words R w _ he d 1]
  simp only [one_mul]
  rw [← sum_erase_add _ _ (mem_univ (0 : Node d P)),h₀,Nat.add_sub_cancel]
  rfl

end C710.BallCount.Grid
