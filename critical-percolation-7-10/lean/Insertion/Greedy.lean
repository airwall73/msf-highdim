module

public import Insertion.Insertion

@[expose] public section


/-! N06. A left inverse that reads the actual vertex list. -/
noncomputable section
namespace C710.Squares

open C710.Directed
variable {x y w : V} {h l : List V} {D : Cuts} {t : Tile} {s : List Tile} {c : Code}

/-- The three comparisons test the only possible false returns starting
before the current site. Missing past or future vertices impose no test. -/
structure Clear (h l : List V) : Prop where
  one : ∀ u, h[0]? = some u → l[2]? ≠ some u
  two : ∀ u, h[1]? = some u → l[1]? ≠ some u
  three : ∀ u, h[2]? = some u → l[0]? ≠ some u

/-- N06, line 553. One genuine edge would require b = A, two require
a = A or b = A, and three require a = B. -/
theorem clear_square (p : Past h x) (hg : Guard h x (t::s)) (l : List V) :
    Clear h (around x t l) := by
  obtain ⟨ha,hb,h3⟩ := hg
  constructor
  · intro u hu he
    exact hb (hu.trans he.symm)
  · intro u hu he
    rcases h with _ | ⟨v,_ | ⟨z,h⟩⟩ <;> simp at hu
    subst z
    rcases p.diagonal (step t.1) (step t.2) (Option.some.inj he) with e | e
    · exact ha (congrArg some e.symm)
    exact hb (congrArg some e.symm)
  intro u hu he
  exact h3 (hu.trans he.symm)

/-- N06, line 553. In a genuine stretch, move the comparisons back
one index and use simplicity for the fourth genuine edge. -/
theorem clear_step (hw : w ∉ h) (hl : Clear (x::h) l) : Clear h (w::l) := by
  refine ⟨hl.two,hl.three,?_⟩
  intro u hu he
  exact hw ((Option.some.inj he).symm ▸ List.mem_of_getElem? hu)

theorem Valid.clear (hc : Valid D h x y c) (p : Past h x) :
    Clear h (encode x c) := by
  induction c generalizing h x with
  | nil => constructor <;> simp [encode]
  | cons a c ih =>
    rcases a with ⟨s,w⟩
    obtain ⟨hw,hf,_,hg,hc⟩ := hc
    cases s with
    | nil => exact clear_step hf (ih hc (p.push (mem_near.mp hw).1 hf))
    | cons t s => exact clear_square p hg _

def prepend (t : Tile) : Code → Code
  | [] => []
  | (s,w)::c => (t::s,w)::c

/-- N06, line 553. Read a four-step return as a square at x, and
otherwise emit a genuine step. This function has no access to the input
path, its length, the deletion set or the positions of the insertions. -/
def greedy (x : V) : List V → Code
  | [] => []
  | [w] => [([],w)]
  | [w,u] => [([],w),([],u)]
  | [w,u,v] => [([],w),([],u),([],v)]
  | w::u::v::z::tail =>
    if z = x then prepend (dir (w-x),dir (v-x)) (greedy x tail)
    else ([],w)::greedy w (u::v::z::tail)

theorem read_square (x : V) (t : Tile) (l : List V) :
    greedy x (around x t l) = prepend t (greedy x l) := by
  rw [around,greedy]
  simp

theorem read_step (hn : l[2]? ≠ some x) :
    greedy x (w::l) = ([],w)::greedy w l := by
  rcases l with _ | ⟨u,_ | ⟨v,_ | ⟨z,l⟩⟩⟩ <;>
    simp at hn <;> simp [greedy,hn]

theorem read_stack (s : List Tile) (hn : l[2]? ≠ some x) :
    greedy x (put x s (w::l)) = (s,w)::greedy w l := by
  induction s with
  | nil => exact read_step hn
  | cons t s ih =>
    change greedy x (around x t (put x s (w::l))) = _
    rw [read_square,ih,prepend]

theorem decode (hc : Valid D h x y c) (p : Past h x) :
    greedy x (encode x c) = c := by
  induction c generalizing h x with
  | nil => simp [encode,greedy]
  | cons a c ih =>
    rcases a with ⟨s,w⟩
    obtain ⟨hw,hf,_,_,hc⟩ := hc
    have hp := p.push (mem_near.mp hw).1 hf
    rw [encode,read_stack s ((hc.clear hp).one x rfl),ih hc hp]

/-- N06, lines 553 and 615. Equality of output walks recovers every
genuine site and the ordered list of signed square pairs at each site. -/
theorem injective (D : Cuts) (x y : V) :
    Set.InjOn (encode x) {c | Valid D [] x y c} := by
  intro a ha b hb e
  exact (decode ha (empty x)).symm.trans ((congrArg (greedy x) e).trans (decode hb (empty x)))

end C710.Squares
