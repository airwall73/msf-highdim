module

public import C710.Proofs.PlacementData

@[expose] public section


/-! Coordinate bookkeeping for the marks in §2.2. A tag is a layer and
a port, never a pair of lattice sites. -/

noncomputable section
namespace C710.Isolation

open Marks Routes Blocks Packing
open scoped ENNReal

structure Deco (d : ℕ) where
  S : Set (Site d)
  p : unitInterval
  a : ℝ
  b : ℝ
  e : Tag
  f : Tag

namespace Deco

variable {d : ℕ} (D : Deco d)

def chain (n : ℕ) := placed D.S D.p n D.a D.b D.e D.f

def hit (t : Tag) (x : Site d) :=
  (if t = D.e then mark D.a x else 1) * (if t = D.f then mark D.b x else 1)

def T := positiveTau D.S D.p

def edge (t : Tag) (sm : Bool) (x : Site d) := D.hit t x * Marks.ordinary D.S D.p sm x

/-- L09, lines 205–209. The zero convention and the weight are even. -/
theorem mark_flip (a : ℝ) (x y : Site d) : mark a (x-y) = mark a (y-x) := by
  rw [← neg_sub y x]
  simp only [mark, bracket, neg_eq_zero, norm_neg]

theorem hit_flip (t : Tag) (x y : Site d) : D.hit t (x-y) = D.hit t (y-x) := by
  simp only [hit,mark_flip D.a x y,mark_flip D.b x y]

/-- L16, lines 186–189. Each decorated edge is invariant under reversal. -/
theorem edge_flip (h : Admissible D.S) (t : Tag) (sm : Bool) (x y : Site d) :
    D.edge t sm (x-y) = D.edge t sm (y-x) := by
  rw [edge,edge,hit_flip]
  obtain ⟨h₁,h₂⟩ := even_lines h D.p
  cases sm <;> simp only [Marks.ordinary, Bool.false_eq_true, ↓reduceIte,
    flip h₁ x y,flip h₂ x y]

/-- L16, lines 201–204. Split one mark according to its input port. -/
theorem port_factor (a : ℝ) (t : Tag) (n k : ℕ) (u v : Pair d) :
    singleMark n a t k u v =
      (if (k,false) = t then mark a (u.1 - site v (exitPort n k false)) else 1) *
      (if (k,true) = t then mark a (u.2 - site v (exitPort n k true)) else 1) := by
  rcases t with ⟨i,_|_⟩ <;> simp [singleMark,site,mark_flip a (if exitPort n k false then v.2 else v.1),
    mark_flip a (if exitPort n k true then v.2 else v.1)]

/-- L16, lines 201–209. The two marks factor even in a common layer. -/
theorem hits (n k : ℕ) (u v : Pair d) :
    both n D.a D.b D.e D.f k u v =
      D.hit (k,false) (u.1 - site v (exitPort n k false)) *
      D.hit (k,true) (u.2 - site v (exitPort n k true)) := by
  rw [both,port_factor,port_factor,hit,hit]
  ac_rfl

def tri (k : ℕ) (o : Site d) (u : Pair d) :=
  D.edge (k,false) false (o-u.1) * D.edge (k,true) false (o-u.2) * D.T (u.1-u.2)

def rail (k : ℕ) (rev : Bool) (u v : Pair d) :=
  D.edge (k,rev) rev (u.1-v.1) * D.edge (k,!rev) (!rev) (u.2-v.2)

/-- L16, lines 186 and 203–204. The first and last triangles have the
same form, with both incident displacements reversed at the last one. -/
theorem triangles (n : ℕ) (x : Site d) (u : Pair d) :
    (D.chain n).left x u = D.tri 0 x u ∧
    (D.chain n).right x u = D.tri (2*n+2) x u := by
  simp only [chain,placed,insertions,hits,original,tri,triangle,edge,T]
  simp [site,exitPort,Routes.crosses,Marks.ordinary,hit_flip D (2*n+2,false) u.1 x,
    hit_flip D (2*n+2,true) u.2 x]
  constructor <;> ac_rfl

/-- L16, lines 187 and 201–204. The first block is straight. -/
theorem straight (n i : ℕ) (u v : Pair d) :
    (D.chain n).P i u v = D.rail (2*i+1) false u v := by
  have h : ¬ Routes.crosses n (2*i+1) := by unfold Routes.crosses; omega
  simp [chain,placed,insertions,hits,original,rail,edge,first,site,exitPort,h,Marks.ordinary]
  ac_rfl

/-- L16, lines 193–195 and 215–218. Reading the first block backwards
exchanges the marked ports along with the two kernels. -/
theorem reverse_rail (h : Admissible D.S) (n i : ℕ) (u v : Pair d) :
    (D.chain n).P i v.swap u.swap = D.rail (2*i+1) true u v := by
  simp only [straight,rail,Prod.fst_swap,Prod.snd_swap,Bool.not_true,Bool.not_false,
    edge_flip D h _ _ v.2 u.2,edge_flip D h _ _ v.1 u.1,mul_comm]

end Deco
end C710.Isolation
