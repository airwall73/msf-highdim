module

public import C710.Proofs.Partitions

@[expose] public section


/-! Graphs, marks and crossing capacities for the seven local lace pieces. -/

namespace C710.Packing

open Finset

/-- L13, lines 211–218 and 254–265. The last three pieces have one root. -/
inductive Piece
  | b | ab | bqb | bhb | a | bq | bh
  deriving DecidableEq

namespace Piece

/-- L13, lines 264–275. Vertex numbers are consecutive from 0.
For the one-ended pieces the two input vertices collapse to 0. -/
def vertices : Piece → ℕ
  | b => 2
  | ab => 4
  | bqb | bhb => 6
  | a => 3
  | bq | bh => 5

/-- L13, lines 186–189 and 264–275. The two B₁ occurrences in b are
parallel. H identifies v with s and has a new vertex for w. -/
def edges : Piece → List (ℕ × ℕ)
  | b   => [(0,1),(0,1)]
  | ab  => [(0,2),(0,3),(2,3),(2,1),(3,1)]
  | bqb => [(0,2),(0,3),(2,3),(2,5),(3,4),(4,5),(4,1),(5,1)]
  | bhb => [(0,2),(0,3),(3,4),(4,2),(4,5),(2,5),(3,1),(5,1)]
  | a   => [(0,1),(0,2),(1,2)]
  | bq  => [(0,1),(0,2),(1,2),(1,4),(2,3),(3,4)]
  | bh  => [(0,1),(0,2),(2,3),(3,1),(3,4),(1,4)]

/-- L13, lines 201–204, 245–253 and 271–272. Eligible occurrence
indices for the a-mark. No such mark occurs on one-ended pieces. -/
def first : Piece → List ℕ
  | b | ab => [0,1]
  | bqb => [3,4]
  | bhb => [5]
  | a | bq | bh => []

def edge (p : Piece) (i : ℕ) := p.edges[i]?.getD (0,0)

/-- L13, lines 267–272, 303–305. The only permitted central marks
are ut,vs in Q and ut in H. -/
theorem central :
    bqb.first.map bqb.edge = [(2,5),(3,4)] ∧
    bhb.first.map bhb.edge = [(2,5)] := by decide

/-- L13, lines 245–253. Mark and test capacities in the two estimates. -/
def capA (dual : Bool) : ℕ := if dual then 0 else 39
def capB (dual : Bool) : ℕ := if dual then 64 else 67
def capTest (dual : Bool) : ℕ := if dual then 40 else 0

/-- L13, lines 245–250. The index edges.length represents absence.
The second mark can be on any other occurrence. -/
def Allowed (p : Piece) (i j : ℕ) : Prop :=
  (if p.first = [] then i = p.edges.length else i ∈ p.first) ∧
  j ≤ p.edges.length ∧ (j < p.edges.length → i ≠ j)

instance (p : Piece) (i j : ℕ) : Decidable (p.Allowed i j) := by
  unfold Allowed
  infer_instance

/-- L13, lines 245–253. The capacity assigned to an ordinary or marked line. -/
def cap (dual : Bool) (i j e : ℕ) : ℕ :=
  if e = i then capA dual else if e = j then capB dual else 71

def crosses (p : Piece) (c : Colours) (e : ℕ) : Bool :=
  c (p.edge e).1 != c (p.edge e).2

def extra (p : Piece) (dual : Bool) (c : Colours) : ℕ :=
  if !p.first.isEmpty && c 0 != c 1 then capTest dual else 0

/-- L14, lines 250–265. Total crossing capacity, counting the test edge
only for a two-ended piece with the dual test. -/
def total (p : Piece) (dual : Bool) (i j : ℕ) (c : Colours) : ℕ :=
  (∑ e ∈ range p.edges.length, if p.crosses c e then cap dual i j e else 0) + p.extra dual c

/-- L14, lines 254–262. The entries of the two rows, in column order. -/
def margin (dual : Bool) : Piece → ℕ
  | b | ab | bqb => if dual then 4 else 6
  | bhb => if dual then 30 else 32
  | a | bq | bh => if dual then 6 else 9

/-- L14, lines 250–275. Count all crossing occurrences before marking. -/
def ordinary (p : Piece) (c : Colours) : ℕ :=
  ((List.range p.edges.length).map fun i => if p.crosses c i then 71 else 0).sum

/-- L14, lines 249–253. Charge at most one loss for each weight.
The first loss occurs only if some eligible occurrence crosses. -/
def loss (p : Piece) (dual : Bool) (c : Colours) : ℕ :=
  (if p.first.any (p.crosses c) then 71 - capA dual else 0) + (71 - capB dual)

/-- L14, lines 250–275. The numeric check uses the largest possible
loss even when the second mark is absent. -/
def test (p : Piece) (dual : Bool) (c : Colours) (h : ℕ) : Bool :=
  decide (h ≤ 1) || decide (100 * (h-1) + p.margin dual + p.loss dual c ≤
    p.ordinary c + p.extra dual c)

end Piece
end C710.Packing
