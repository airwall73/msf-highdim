module

public import Insertion.FoldedSum
public import Insertion.IntegerPrice

@[expose] public section


/-! A11, lines 886–896. A natural-number recurrence for checking one
column of the finite orbit certificate. -/

namespace C710.BallCount.Grid.Fast
open Finset Polynomial

def many (w : ℕ → ℕ) (P k n : ℕ) (s : State) :=
  Nat.rec (motive := fun _ => State) s (fun _ t => advance w P k t) n

def addRows (n : ℕ) (f : ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i z => z + f (i+1)) n

def binom (d i : ℕ) := d.factorial / (i.factorial * (d-i).factorial)

def worker (w : ℕ → ℕ) (P : ℕ) (f : State → ℕ) (t : ℕ) : ℕ → State → ℕ :=
  Nat.rec (motive := fun _ => ℕ → State → ℕ)
    (fun d s => f (many w P 0 d s))
    (fun k prev d s => if d = 0 then f s else
      addRows d fun i => binom d i * (signs (P/2) (k+1)^i *
        prev (d-i) (many w P (k+1) i s))) t

theorem worker_step (w : ℕ → ℕ) (P : ℕ) (f : State → ℕ) (k d : ℕ) (s : State)
    (hd : d ≠ 0) :
    worker w P f (k+1) d s = addRows d (fun i =>
      binom d i * (signs (P/2) (k+1)^i *
        worker w P f k (d-i) (many w P (k+1) i s))) := by
  exact ite_eq_right hd

def tally (d R P m h : ℕ) (w : ℕ → ℕ) :=
  worker w P (charge m R h) (P/2) d start

theorem many_fits {R : ℕ} (hr : R = 3 ∨ R = 4) {p : ℚ[X]} {x : State}
    (hx : Fits R x p) (w : ℕ → ℕ) (P k i : ℕ) :
    Fits R (many w P k i x) (p * factor R P w k ^ i) := by
  induction i with
  | zero => simpa [many] using hx
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    exact fits_advance hr ih P k w

theorem addRows_eq (d : ℕ) (f : ℕ → ℕ) :
    addRows d f = ∑ i ∈ range (d+1), f i := by
  induction d with
  | zero => simp [addRows]
  | succ d ih =>
    rw [sum_range_succ,← ih]
    rfl

/-- Join already checked groups. Evaluating the right-hand side uses
only the small table of child sums. -/
theorem merge (w : ℕ → ℕ) (P : ℕ) (f : State → ℕ) (t d : ℕ) (s : State)
    (v : ℕ → ℕ) (z : ℕ) (hd : d ≠ 0)
    (hn : addRows d (fun i => binom d i * (signs (P/2) (t+1)^i * v i)) = z)
    (hc : ∀ i ≤ d, worker w P f t (d-i) (many w P (t+1) i s) = v i) :
    worker w P f (t+1) d s = z := by
  rw [worker_step w P f t d s hd]
  apply Eq.trans _ hn
  rw [addRows_eq,addRows_eq]
  refine sum_congr rfl fun i hi => ?_
  rw [hc i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem worker_le {m R : ℕ} (hm : 0 < m) (hr : R = 3 ∨ R = 4)
    (P h : ℕ) (w : ℕ → ℕ) (t d : ℕ) {p : ℚ[X]} {x : State} (hx : Fits R x p) :
    Census.count (factor R P w) (signs (P/2)) (rounded m R h) t d p ≤
      worker w P (charge m R h) t d x := by
  induction t generalizing d x p with
  | zero =>
    rw [Census.count,show signs (P/2) 0 = 1 by simp [signs],one_pow,one_mul]
    exact charge_le hm hr (many_fits hr hx w P 0 d) h
  | succ t ih =>
    change _ ≤ if d = 0 then charge m R h x else addRows d (fun i =>
      binom d i * (signs (P/2) (t+1)^i *
        worker w P (charge m R h) t (d-i) (many w P (t+1) i x)))
    split
    next hd =>
      subst d
      rw [Census.count_eq,Census.words]
      exact charge_le hm hr hx h
    next =>
      rw [Census.count,addRows_eq]
      refine sum_le_sum fun i hi => ?_
      rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt_succ (mem_range.mp hi))]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (ih _ (many_fits hr hx w P (t+1) i)))

theorem total_le {P m R : ℕ} [NeZero P] {t : ℕ} (he : P = 2*(t+1))
    (hm : 0 < m) (hr : R = 3 ∨ R = 4) (d h : ℕ) (w : ℕ → ℕ) :
    totalCost d R P m h w ≤ tally d R P m h w := by
  rw [← compressed_eq he, compressed]
  exact (Nat.sub_le _ _).trans (worker_le hm hr P h w _ d (fits_start R))

end C710.BallCount.Grid.Fast
