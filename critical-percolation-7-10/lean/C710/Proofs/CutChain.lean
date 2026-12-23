module

public import C710.Proofs.Chains

@[expose] public section


/-! Isolation of the first marked edge, including arbitrary variations of
any one other factor. All products are nonnegative kernel compositions. -/

noncomputable section
namespace C710.Isolation

open Blocks
open scoped ENNReal

abbrev Matrix (A B : Type) := A → B → ℝ≥0∞

variable {A B C D : Type}

/-- L10, lines 179–183, 211–218. Sum the common pair of exposed sites. -/
def join (P : Matrix A B) (Q : Matrix B C) : Matrix A C :=
  fun x z => ∑' y, P x y * Q y z

scoped infixl:68 " ◇ " => C710.Isolation.join

def rev (P : Matrix A B) : Matrix B A := fun x y => P y x

/-- L10, lines 211–218. Associativity by Tonelli, even for infinite sums. -/
theorem assoc (P : Matrix A B) (Q : Matrix B C) (R : Matrix C D) :
    (P ◇ Q) ◇ R = P ◇ (Q ◇ R) := by
  funext x y
  simp only [join,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,mul_assoc]
  rw [ENNReal.tsum_comm]

/-- L10, lines 211–218. Reversal gives the correct orientation of the
smeared line in each right exterior pair. -/
theorem rev_join (P : Matrix A B) (Q : Matrix B C) :
    rev (P ◇ Q) = rev Q ◇ rev P := by
  funext x y
  simp only [rev,join,mul_comm]

/-- L10, lines 211–218. The two end triangles and every occurrence
of B₁ and B₂ can be varied separately. P i is followed by Q i unless
it is the final P. Both end matrices face away from their roots. -/
structure Chain (A B : Type) where
  left : Matrix A B
  right : Matrix A B
  P : ℕ → Matrix B B
  Q : ℕ → Matrix B B

namespace Chain

variable (K : Chain A B)

def front : ℕ → Matrix A B
  | 0 => K.left
  | i+1 => front i ◇ (K.P i ◇ K.Q i)

def back (i : ℕ) : ℕ → Matrix A B
  | 0 => K.right
  | j+1 => back (i+1) j ◇ (rev (K.P (i+1)) ◇ rev (K.Q i))

def full (n : ℕ) : Matrix A A := K.front n ◇ K.P n ◇ rev K.right

/-- L10, lines 211–218. Cut at the i-th B₁, counting from zero.
The two exteriors contain respectively i and j complete pairs. -/
theorem at_first (i j : ℕ) :
    K.full (i+j) = K.front i ◇ K.P i ◇ rev (K.back i j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i + j.succ = (i+1)+j by omega,ih,front,back,rev_join,rev_join]
    simp only [show ∀ P : Matrix B B, rev (rev P) = P from fun _ => rfl,assoc]

/-- L10, lines 211–218. Isolate B₁ B₂ B₁ at Q i. This consumes exactly
one more complete pair and works for either Q or H in that B₂. -/
theorem at_second (i j : ℕ) :
    K.full (i+j+1) = K.front i ◇ (K.P i ◇ K.Q i ◇ K.P (i+1)) ◇ rev (K.back (i+1) j) := by
  rw [show i+j+1 = (i+1)+j by omega,at_first,front]
  simp only [assoc]

/-- L10, lines 211–218. A first mark on an end triangle consumes that
triangle and its adjacent B₁, even at order one. -/
theorem at_left (n : ℕ) :
    K.full n = (K.left ◇ K.P 0) ◇ rev (K.back 0 n) := by
  simpa [front] using K.at_first 0 n

/-- L10, lines 211–218. Right end with all factors reversed. -/
theorem at_right (n : ℕ) :
    K.full n = K.front n ◇ rev (K.right ◇ rev (K.P n)) := by
  rw [full,rev_join,assoc]
  rfl

end Chain

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- L10, lines 176–190. The unmarked instance uses the original BCHSS
kernels of L02. -/
def original (S : Set (Site d)) (p : unitInterval) : Chain (Site d) (Pair d) :=
  let T := positiveTau S p
  ⟨triangle T,triangle T,fun _ => first T (smeared S p),fun _ => second T⟩

/-- L10, lines 179–190. Right-to-left summation gives exactly the
recursion in Blocks.chain. -/
theorem right_chain (S : Set (Site d)) (p : unitInterval) (i n : ℕ) :
    (original S p).P i ◇ rev ((original S p).back i n) =
      chain (positiveTau S p) (smeared S p) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Chain.back,rev_join,rev_join,← assoc,← assoc]
    change _ ◇ (original S p).P (i+1) ◇ _ = _
    rw [assoc,ih]
    rfl

/-- L10, lines 179–190 and 211–218. Identification with the actual
order n+1 majorant, including the case n = 0. -/
theorem full_eq (S : Set (Site d)) (p : unitInterval) (n : ℕ) (x : Site d) :
    (original S p).full n 0 x = majorant S p n x := by
  rw [Chain.at_left,assoc,right_chain]
  rfl

end C710.Isolation
