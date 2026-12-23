module

public import Insertion.Corners

@[expose] public section


/-! N05. Encoding simple paths with variable stacks of oriented squares. -/
noncomputable section
namespace C710.Squares

open Finset C710.Directed

variable {x y w z : V} {h l : List V} {D : Cuts} {t : Tile} {s : List Tile}

abbrev Code := List (List Tile × V)

/-- The pair consists of signed directions a,b. The inserted vertices
realize a,b,−a,−b and end back at x. -/
def around (x : V) (t : Tile) (l : List V) : List V :=
  (x+vector t.1) :: (x+vector t.1+vector t.2) :: (x+vector t.2) :: x :: l

def put (x : V) (s : List Tile) (l : List V) := s.foldr (around x) l

def encode : V → Code → List V
  | _, [] => []
  | x, (s,w)::c => put x s (w :: encode w c)

def nextSite (x w : V) : List Tile → V
  | [] => w
  | t::_ => x + vector t.1

theorem head_put (x w : V) (s : List Tile) (l : List V) :
    (put x s (w::l)).head? = some (nextSite x w s) := by cases s <;> rfl

/-- R09, lines 610–615. In the full lattice D is empty. -/
def Avoid (D : Cuts) (x : V) (t : Tile) : Prop :=
  s(x,x+vector t.1) ∉ D ∧ s(x+vector t.1,x+vector t.1+vector t.2) ∉ D ∧
  s(x+vector t.1+vector t.2,x+vector t.2) ∉ D ∧ s(x+vector t.2,x) ∉ D

/-- N05, line 553. Every square is perpendicular and its last edge
cannot be reversed by the next step, genuine or inserted. -/
def Stack (D : Cuts) (x w : V) : List Tile → Prop
  | [] => True
  | t::s => t.2.1 ≠ t.1.1 ∧ x+vector t.2 ≠ nextSite x w s ∧ Avoid D x t ∧ Stack D x w s

/-- At the first square exclude both directions pointing back to the
predecessor and the first direction pointing three genuine steps back.
At the root this permits any of the fixed initial exclusions of line 553. -/
def Guard (h : List V) (x : V) : List Tile → Prop
  | [] => True
  | t::_ => h[0]? ≠ some (x+vector t.1) ∧ h[0]? ≠ some (x+vector t.2) ∧
      h[2]? ≠ some (x+vector t.1)

/-- A genuine step cannot revisit an earlier genuine site. -/
def Valid (D : Cuts) : List V → V → V → Code → Prop
  | _, x, y, [] => x = y
  | h, x, y, (s,w)::c => w ∈ near D x ∧ w ∉ h ∧ Stack D x w s ∧ Guard h x s ∧
      Valid D (x::h) w y c

def Route (D : Cuts) (x y : V) (l : List V) :=
  l ∈ routes D l.length none x y

theorem route_step (hw : w ∈ near D x) (hn : l.head? ≠ some x) (hl : Route D w y l) :
    Route D x y (w::l) := by
  unfold Route at *
  rw [List.length_cons,route_cons,free]
  refine ⟨hw,?_⟩
  cases l with
  | nil => simpa only [List.length_nil,routes] using hl
  | cons z l =>
    rw [List.length_cons,route_cons,free] at hl
    rw [List.length_cons,route_cons,restricted,mem_erase]
    exact ⟨⟨fun e => hn (congrArg some e),hl.1⟩,hl.2⟩

theorem around_route (hp : t.2.1 ≠ t.1.1) (ha : Avoid D x t)
    (hn : l.head? ≠ some (x+vector t.2)) (hl : Route D x y l) :
    Route D x y (around x t l) := by
  obtain ⟨h1,h2,h3,h4⟩ := ha
  obtain ⟨hne,hop⟩ := distinct hp
  have hx : x+vector t.1+vector t.2 ≠ x := fun e =>
    hop (eq_neg_of_add_eq_zero_left (add_left_cancel
      (show x+(vector t.1+vector t.2) = x+0 by rw [← add_assoc,e,add_zero])))
  unfold around
  refine route_step (mem_near.mpr ⟨by rw [add_sub_cancel_left]; exact step _,h1⟩)
    (by simpa only [List.head?_cons,ne_eq,Option.some.injEq] using hx) ?_
  refine route_step (mem_near.mpr ⟨by rw [add_sub_cancel_left]; exact step _,h2⟩)
    (by simpa using Ne.symm hne) ?_
  refine route_step (mem_near.mpr ⟨by
    rw [show x+vector t.2-(x+vector t.1+vector t.2) = -vector t.1 by abel]
    exact Orbit.nn.symmetric _ (step _),h3⟩) (by simpa only
      [List.head?_cons,ne_eq,Option.some.injEq] using Ne.symm hx) ?_
  exact route_step (mem_near.mpr ⟨by simp; exact Orbit.nn.symmetric _ (step _),h4⟩) hn hl

theorem stack_route (hs : Stack D x w s) (hl : Route D x y (w::l)) :
    Route D x y (put x s (w::l)) := by
  induction s with
  | nil => exact hl
  | cons t s ih =>
    obtain ⟨hp,hn,ha,hs⟩ := hs
    apply around_route hp ha _ (ih hs)
    rw [head_put]
    exact fun e => hn (Option.some.inj e).symm

variable {c : Code}

theorem Valid.head (hc : Valid D (z::h) x y c) : (encode x c).head? ≠ some z := by
  match c with
  | [] => simp [encode]
  | (s,w)::c =>
    obtain ⟨_,hw,_,hg,_⟩ := hc
    rw [encode,head_put]
    cases s with
    | nil => exact fun e => hw (List.mem_cons.mpr (Or.inl (Option.some.inj e)))
    | cons t s => exact fun e => hg.1 e.symm

/-- N05, line 553. Every join is nonbacktracking, the endpoints are
unchanged and all output edges avoid D. No limit on stack sizes. -/
theorem admissible (hc : Valid D h x y c) : Route D x y (encode x c) := by
  induction c generalizing x h with
  | nil =>
    change x = y at hc
    simp [Route,encode,routes,hc]
  | cons a c ih =>
    rcases a with ⟨s,w⟩
    obtain ⟨hw,_,hs,_,hc⟩ := hc
    exact stack_route hs (route_step hw hc.head (ih hc))

end C710.Squares
