module

public import C710.Proofs.CutChain
public import C710.Proofs.Routes

@[expose] public section


/-! A common indexing set for terms before and after the route marks. -/

noncomputable section
namespace C710.Isolation

open Blocks Finset
open scoped ENNReal

variable {A B : Type}

/-- LADDER, lines 179–183. Append one entering and one exiting pair per B₁. -/
def Rows (B : Type) : ℕ → Type
  | 0 => B × B
  | n+1 => Rows B n × B × B

def last (B : Type) : (n : ℕ) → Rows B n → B
  | 0, r => (show B × B from r).2
  | _+1, r => (show _ × B × B from r).2.2

namespace Chain
variable (K : Chain A B)

def weight (o : A) : (n : ℕ) → Rows B n → ℝ≥0∞
  | 0, r => let t : B × B := r
            K.left o t.1 * K.P 0 t.1 t.2
  | n+1, r => let t : Rows B n × B × B := r
              weight o n t.1 * K.Q n (last B n t.1) t.2.1 * K.P (n+1) t.2.1 t.2.2

def term (o x : A) (n : ℕ) (r : Rows B n) := K.weight o n r * K.right x (last B n r)

/-- LADDER, lines 179–183. A common sum over rows, tested against
any nonnegative continuation on the last pair. -/
theorem sum_weight (o : A) (n : ℕ) (g : B → ℝ≥0∞) :
    ∑' r, K.weight o n r * g (last B n r) =
      ∑' b, (K.front n ◇ K.P n) o b * g b := by
  induction n generalizing g with
  | zero =>
    change (∑' r : B × B, K.left o r.1 * K.P 0 r.1 r.2 * g r.2) = _
    rw [ENNReal.tsum_prod']
    simp only [front,join,← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
  | succ n ih =>
    change (∑' r : Rows B n × B × B, K.weight o n r.1 * K.Q n (last B n r.1) r.2.1 *
      K.P (n+1) r.2.1 r.2.2 * g r.2.2) = _
    let f (a : B) := ∑' y, K.Q n a y * ∑' z, K.P (n+1) y z * g z
    rw [ENNReal.tsum_prod',front,← assoc]
    calc
      _ = ∑' r, K.weight o n r * f (last B n r) := by
        apply tsum_congr
        intro r
        rw [ENNReal.tsum_prod']
        simp only [f,← ENNReal.tsum_mul_left,mul_assoc]
      _ = _ := by
        rw [ih]
        let R := K.front n ◇ K.P n
        have step (P : Matrix A B) (Q : Matrix B B) (v : B → ℝ≥0∞) :
            ∑' y, (P ◇ Q) o y * v y = ∑' b, P o b * ∑' y, Q b y * v y := by
          simp only [join,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right,mul_assoc]
          rw [ENNReal.tsum_comm]
        rw [step (R ◇ K.Q n) (K.P (n+1)) g,step R (K.Q n)]

/-- LADDER, lines 179–183. The series of complete terms is the full chain. -/
theorem sum_term (o x : A) (n : ℕ) :
    ∑' r, K.term o x n r = K.full n o x := K.sum_weight o n (K.right x)

end Chain

variable {d : ℕ}

def aligned (o : B) (v : ℕ → B) : (n : ℕ) → Rows B n → Prop
  | 0, r => let t : B × B := r
            v 0 = o ∧ v 1 = t.1 ∧ v 2 = t.2
  | n+1, r => let t : Rows B n × B × B := r
              aligned o v n t.1 ∧ v (2*n+3) = t.2.1 ∧ v (2*n+4) = t.2.2

/-- L08 and LADDER, lines 201–209. A row sequence with the supplied
entries gives the exit pair at the correct layer. -/
theorem aligned_last {o : B} {v : ℕ → B} {n : ℕ} {r : Rows B n} (hm : aligned o v n r) :
    v (2*n+2) = last B n r := by
  cases n with
  | zero => exact hm.2.2
  | succ n => rw [show 2*n.succ+2 = 2*n+4 by omega]; exact hm.2.2

/-- LADDER, lines 201–209. Matching depends only on the finite prefix. -/
theorem aligned_congr {o : B} {v w : ℕ → B} {n : ℕ} {r : Rows B n}
    (hm : aligned o v n r) (he : ∀ i ≤ 2*n+2, w i = v i) : aligned o w n r := by
  induction n with
  | zero =>
    exact ⟨(he 0 (by decide)).trans hm.1,(he 1 (by decide)).trans hm.2.1,
      (he 2 (by decide)).trans hm.2.2⟩
  | succ n ih =>
    exact ⟨ih hm.1 (fun i hi => he i (by omega)),(he _ (by omega)).trans hm.2.1,
      (he _ (by omega)).trans hm.2.2⟩

/-- LADDER, lines 201–209. Every summand can be marked by the two
rails. Before separating Q and H, the two cross displacements are
available as differences of sites. A zero difference is never selected. -/
theorem diagram (n : ℕ) (x : Site d) (r : Rows (Pair d) n) :
    ∃ D : Routes.Diagram n x, aligned (0,0) D.row n r := by
  have aux (m : ℕ) (t : Rows (Pair d) m) :
      ∃ v, aligned (0,0) v m t ∧ v 0 = (0,0) := by
    induction m with
    | zero =>
      let b : Pair d × Pair d := t
      exact ⟨fun i => if i = 1 then b.1 else if i = 2 then b.2 else (0,0),
        ⟨rfl,rfl,rfl⟩,rfl⟩
    | succ m ih =>
      let b : Rows (Pair d) m × Pair d × Pair d := t
      obtain ⟨v,hv,h₀⟩ := ih b.1
      let w (i : ℕ) := if i = 2*m+3 then b.2.1 else if i = 2*m+4 then b.2.2 else v i
      have h (i) (hi : i ≤ 2*m+2) : w i = v i :=
        by simp [w,show i ≠ 2*m+3 by omega,show i ≠ 2*m+4 by omega]
      exact ⟨w,⟨aligned_congr hv h,by simp [w,b],by simp [w,b]⟩,(h _ (by omega)).trans h₀⟩
  obtain ⟨v,hv,h₀⟩ := aux n r
  let w (i : ℕ) := if i = 2*n+3 then (x,x) else v i
  have h (i) (hi : i ≤ 2*n+2) : w i = v i := ite_eq_right (by omega)
  exact ⟨⟨w,(h _ (by omega)).trans h₀,by simp [w],fun _ => false,by simp⟩,
    aligned_congr hv h⟩

end C710.Isolation
