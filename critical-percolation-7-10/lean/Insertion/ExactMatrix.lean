module

public import Insertion.MatrixRounding

@[expose] public section


/-! M17–M19, lines 1571–1575. Domination of the exact positive recurrence at every order. -/
namespace C710.NoBLE.Finite

noncomputable section
open scoped NNReal
open Finset
structure Exact where
  p : V
  i : V
  w : V
  e : V
  o : V

structure Bounds (v : Exact) (s : State) : Prop where
  p : v.p ≤ vector s.p
  i : v.i ≤ vector s.i
  w : v.w ≤ vector s.w
  e : v.e ≤ vector s.e
  o : v.o ≤ vector s.o

def start (m : Inputs) : Exact :=
  ⟨vector m.P,vector m.I,mv m.A (vector m.hS),vector m.hI,vector m.hI⟩

def step (m : Inputs) (n : ℕ) (v : Exact) : Exact :=
  let C := if n%2 = 0 then m.C1 else m.C2
  ⟨vm v.p m.B,vm v.i m.B,vm v.w m.D + vm v.p C,
    if n = 0 then vm v.e m.D else vm v.e m.D + vm v.i C,
    vm v.o m.D + vm v.i C⟩

theorem bounds_step {v : Exact} {s : State} (h : Bounds v s) (m : Inputs) (n : ℕ) :
    Bounds (step m n v) (advance m n s) := by
  let C := if n%2 = 0 then m.C1 else m.C2
  refine ⟨vm_le m.B h.p,vm_le m.B h.i,plus_le (vm_le m.D h.w) (vm_le C h.p),
    ?_,plus_le (vm_le m.D h.o) (vm_le C h.i)⟩
  by_cases he : n = 0
  · simp only [step,advance,he,ite_true]
    exact vm_le m.D h.e
  simp only [step,advance,ite_eq_right he]
  exact plus_le (vm_le m.D h.e) (vm_le C h.i)

def exactState (m : Inputs) : ℕ → Exact
  | 0 => start m
  | n+1 => step m n (exactState m n)

theorem bounds_state (m : Inputs) (n : ℕ) : Bounds (exactState m n) (run m n).state := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,mv_le m.A le_rfl,le_rfl,le_rfl⟩
  | succ n ih =>
    rw [run]
    split <;> exact bounds_step ih m n

theorem units_mul (n t : ℕ) : units (n*t) = n * units t := by
  simp only [units,Nat.cast_mul,mul_div_assoc]

abbrev Amount := Fin 5 → ℝ≥0
def values (u : Five) : Amount :=
  ![units u.mass,units u.directed,units u.moment,units u.shifted,units u.origin]

def exactTerm (m : Inputs) (N : ℕ) (v : Exact) : Amount :=
  let H := if N%2 = 0 then m.H3 else m.H2
  let W := mv H (vector m.E) + mv m.A (vector m.hE)
  let Y := mv m.Ab (vector m.E)
  let mi := dot v.i Y
  let wi := dot v.i W
  let O := if N%2 = 0 then v.e else v.o
  ![dot v.p Y,mi,((N+2:ℕ):ℝ≥0)*(dot v.w (vector m.E)+dot v.p W),
    ((N+1:ℕ):ℝ≥0)*(dot v.e (vector m.E)+wi),
    ((N+2:ℕ):ℝ≥0)*(dot O (vector m.E)+wi+mi)]

theorem five_le {a b c d e : ℝ≥0} {x y z u v : ℕ}
    (ha : a ≤ units x) (hb : b ≤ units y) (hc : c ≤ units z) (hd : d ≤ units u)
    (he : e ≤ units v) : (![a,b,c,d,e] : Amount) ≤ values ⟨x,y,z,u,v⟩ := by
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

theorem add_cost {a b : ℝ≥0} {x y : ℕ} (ha : a ≤ units x) (hb : b ≤ units y) :
    a+b ≤ units (x+y) := (add_le_add ha hb).trans_eq (units_add x y).symm

theorem scale_cost {a : ℝ≥0} {x : ℕ} (n : ℕ) (ha : a ≤ units x) :
    n * a ≤ units (n*x) :=
  (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)).trans_eq (units_mul n x).symm

theorem bounds_term {v : Exact} {s : State} (h : Bounds v s) (m : Inputs) (N : ℕ) :
    exactTerm m N v ≤ values (term m N s) := by
  let H := if N%2 = 0 then m.H3 else m.H2
  have e := le_refl (vector m.E)
  have hw := plus_le (mv_le H e) (mv_le m.A (le_refl (vector m.hE)))
  have hy := mv_le m.Ab e
  have ho : (if N%2 = 0 then v.e else v.o) ≤ vector (if N%2 = 0 then s.e else s.o) := by
    split <;> first | exact h.e | exact h.o
  exact five_le (dot_le h.p hy) (dot_le h.i hy)
    (scale_cost (N+2) (add_cost (dot_le h.w e) (dot_le h.p hw)))
    (scale_cost (N+1) (add_cost (dot_le h.e e) (dot_le h.i hw)))
    (scale_cost (N+2) (add_cost (add_cost (dot_le ho e) (dot_le h.i hw)) (dot_le h.i hy)))

end
end C710.NoBLE.Finite
