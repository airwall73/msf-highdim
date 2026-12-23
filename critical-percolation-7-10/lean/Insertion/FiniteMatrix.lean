module

public import Insertion.ExpansionPrices

@[expose] public section


/-! M17–M19, lines 1571–1575. Positive matrix evaluation in units of 10⁻¹⁸.
All dot products round upwards. State n uses the powers Bⁿ and Dⁿ,
where D denotes the barred matrix. -/
namespace C710.NoBLE.Finite

def scale : ℕ := 10^18

structure Vec where
  x : ℕ
  y : ℕ
  z : ℕ
deriving DecidableEq

structure Mat where
  x : Vec
  y : Vec
  z : Vec
deriving DecidableEq

structure Inputs where
  B : Mat
  D : Mat
  A : Mat
  Ab : Mat
  C1 : Mat
  C2 : Mat
  H2 : Mat
  H3 : Mat
  P : Vec
  E : Vec
  I : Vec
  hS : Vec
  hE : Vec
  hI : Vec

def dots (u v : Vec) : ℕ := (u.x*v.x+u.y*v.y+u.z*v.z+scale-1)/scale
def plus (u v : Vec) : Vec := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def tr (M : Mat) : Mat :=
  ⟨⟨M.x.x,M.y.x,M.z.x⟩,⟨M.x.y,M.y.y,M.z.y⟩,⟨M.x.z,M.y.z,M.z.z⟩⟩
def col (M : Mat) (v : Vec) : Vec := ⟨dots M.x v,dots M.y v,dots M.z v⟩
def row (v : Vec) (M : Mat) := col (tr M) v

structure State where
  p : Vec
  i : Vec
  w : Vec
  e : Vec
  o : Vec
deriving DecidableEq

def initial (m : Inputs) : State := ⟨m.P,m.I,col m.A m.hS,m.hI,m.hI⟩

/-- For the next order, propagate the earlier insertions by D and insert a
new C with index j=n. The shifted sum e skips j=0, the sum o includes it. -/
def advance (m : Inputs) (n : ℕ) (v : State) : State :=
  let C := if n%2 = 0 then m.C1 else m.C2
  ⟨row v.p m.B,row v.i m.B,plus (row v.w m.D) (row v.p C),
    if n = 0 then row v.e m.D else plus (row v.e m.D) (row v.i C),
    plus (row v.o m.D) (row v.i C)⟩

structure Five where
  mass : ℕ
  directed : ℕ
  moment : ℕ
  shifted : ℕ
  origin : ℕ
deriving DecidableEq

def add (x y : Five) : Five :=
  ⟨x.mass+y.mass,x.directed+y.directed,x.moment+y.moment,x.shifted+y.shifted,x.origin+y.origin⟩

/-- Inputs at state n=N−1. The j=0 term of the last sum occurs at odd N. -/
def term (m : Inputs) (N : ℕ) (v : State) : Five :=
  let H := if N%2 = 0 then m.H3 else m.H2
  let W := plus (col H m.E) (col m.A m.hE)
  let Y := col m.Ab m.E
  let mi := dots v.i Y
  let wi := dots v.i W
  let O := if N%2 = 0 then v.e else v.o
  ⟨dots v.p Y,mi,(N+2)*(dots v.w m.E + dots v.p W),
    (N+1)*(dots v.e m.E+wi),(N+2)*(dots O m.E+wi+mi)⟩

structure Acc where
  state : State
  even : Five
  odd : Five
deriving DecidableEq

def zero : Five := ⟨0,0,0,0,0⟩
def run (m : Inputs) : ℕ → Acc
  | 0 => ⟨initial m,zero,zero⟩
  | n+1 =>
    let a := run m n
    let v := advance m n a.state
    let t := term m (n+2) v
    if n%2 = 0 then ⟨v,add a.even t,a.odd⟩ else ⟨v,a.even,add a.odd t⟩

def sums (m : Inputs) := ((run m 48).even,(run m 48).odd)

end C710.NoBLE.Finite
