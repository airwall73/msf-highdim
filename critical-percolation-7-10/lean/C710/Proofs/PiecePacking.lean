module

public import C710.Proofs.Margins

@[expose] public section


/-! From the numerical partition certificates to actual spanning-tree packings. -/

namespace C710.Packing.Piece

open Finset

abbrev Vertex (p : Piece) := Fin p.vertices
abbrev Occurrence (p : Piece) := Fin (p.edges.length + 1)

/-- L13, lines 254–275. Each piece has at least two vertices. -/
theorem roots (p : Piece) : 1 < p.vertices := by cases p <;> decide

/-- L13, lines 245–265. Reserve the final occurrence for the test edge
01. Its capacity is zero on one-ended pieces. -/
def left (p : Piece) (e : p.Occurrence) : p.Vertex :=
  if e.val < p.edges.length then ⟨(p.edge e).1,(p.valid e).1⟩
  else ⟨0,by have := p.roots; omega⟩

def right (p : Piece) (e : p.Occurrence) : p.Vertex :=
  if e.val < p.edges.length then ⟨(p.edge e).2,(p.valid e).2⟩ else ⟨1,p.roots⟩

def capacity (p : Piece) (dual : Bool) (i j : ℕ) (e : p.Occurrence) : ℕ :=
  if e.val < p.edges.length then cap dual i j e
  else if p.first.isEmpty then 0 else capTest dual

/-- L13, lines 230–231, 245–249. All capacities are between 0 and 100. -/
theorem capacity_le (p : Piece) (dual : Bool) (i j : ℕ) (e : p.Occurrence) :
    p.capacity dual i j e ≤ 100 := by
  unfold capacity cap capA capB capTest
  split_ifs <;> decide

/-- L14, lines 250–275. Relate the weighted cut on the finite multigraph
to the tested sum, including the extra test edge. -/
theorem graph_sum (p : Piece) (dual : Bool) (i j : ℕ) {h : ℕ}
    (f : p.Vertex → Fin h) (c : Colours) (hc : ∀ v : p.Vertex, c v = f v) :
    (∑ e : p.Occurrence, if f (p.left e) ≠ f (p.right e) then p.capacity dual i j e else 0) =
      p.total dual i j c := by
  have he (u v : p.Vertex) : (f u ≠ f v) ↔ c u ≠ c v := by simp [hc,Fin.ext_iff]
  simp_rw [he]
  rw [Fin.sum_univ_castSucc,total,← Fin.sum_univ_eq_sum_range
    (fun e => if p.crosses c e then cap dual i j e else 0)]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    simp [left,right,capacity,e.isLt,crosses,bne_iff_ne]
  simp [left,right,capacity,extra,bne_iff_ne]
  split_ifs <;> simp_all

/-- L12 and L14, lines 232–243 and 250–275. Conditional only on LNW,
each of the fourteen certificates gives 100 edge-disjoint trees after
expansion into copies, for every allowed pair of marks. -/
theorem packing (nw : NashWilliams) (p : Piece) (dual : Bool) (i j : ℕ)
    (ha : p.Allowed i j) :
    Packed (fun e : Σ t, Fin (p.capacity dual i j t) => p.left e.1)
      (fun e => p.right e.1) 100 := by
  let _ : Nonempty p.Vertex := ⟨⟨0,by have := p.roots; omega⟩⟩
  apply hundred_trees nw
  intro h f hf
  let c : Colours := fun v => if hv : v < p.vertices then (f ⟨v,hv⟩).val else 0
  have hc : ∀ v : p.Vertex, c v = f v := by intro v; simp [c,v.isLt]
  rw [p.graph_sum dual i j f c hc]
  by_cases hh : 1 < h
  · have hs := classes_surjective c f hf hc
    have hb := p.lower dual i j c ha (hs.symm ▸ hh)
    rw [hs] at hb
    exact (Nat.le_add_right _ _).trans hb
  simp [Nat.sub_eq_zero_of_le (le_of_not_gt hh)]

end C710.Packing.Piece
