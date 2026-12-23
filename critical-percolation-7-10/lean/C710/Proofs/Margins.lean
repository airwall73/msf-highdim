module

public import C710.Proofs.Pieces

@[expose] public section


/-! The numerical certificate and its interpretation for arbitrary partitions. -/

namespace C710.Packing.Piece

open Finset

set_option maxHeartbeats 4000000 in
/-- L14, lines 250–275. Both capacity checks hold on every canonical
partition, including all 203 partitions of the six-vertex pieces. -/
theorem certificate (p : Piece) (dual : Bool) :
    enumerate p.vertices (p.test dual) = true := by
  cases p <;> cases dual <;> decide +kernel

/-- L14, lines 250–275. Every edge has endpoints in the vertex set. -/
theorem valid (p : Piece) (i : ℕ) :
    (p.edge i).1 < p.vertices ∧ (p.edge i).2 < p.vertices := by
  by_cases hi : i < p.edges.length
  · have hall : ∀ j : Fin p.edges.length,
        (p.edge j).1 < p.vertices ∧ (p.edge j).2 < p.vertices := by
      cases p <;> decide
    exact hall ⟨i,hi⟩
  simp only [edge,List.getElem?_eq_none (le_of_not_gt hi),Option.getD_none]
  cases p <;> decide

/-- L14, lines 250–275. Relabelling the classes changes no test result. -/
theorem universal (p : Piece) (dual : Bool) (c : Colours)
    (hc : 1 < (classes p.vertices c).card) :
    100 * ((classes p.vertices c).card-1) + p.margin dual + p.loss dual c ≤
      p.ordinary c + p.extra dual c := by
  obtain ⟨q,ht,_,he⟩ := exhaustive _ _ (certificate p dual) c
  have hcross : p.crosses q = p.crosses c := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [crosses,bne_iff_ne,he _ (p.valid i).1 _ (p.valid i).2]
  have hv : 1 < p.vertices := by cases p <;> decide
  have hx : p.extra dual q = p.extra dual c := by
    simp [extra,bne_iff_ne,he 0 (by omega) 1 hv]
  have hl : p.loss dual q = p.loss dual c := by rw [loss,loss,hcross]
  have ho : p.ordinary q = p.ordinary c := by rw [ordinary,ordinary,hcross]
  simpa [test,not_le.mpr hc,hx,hl,ho] using ht

theorem sum_list (g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ i ∈ range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, sum_range_succ, ih]

/-- L14, lines 245–253. Each marked occurrence can reduce the crossing
sum only once. An absent mark contributes zero. -/
theorem loss_bound (p : Piece) (dual : Bool) (i j : ℕ) (c : Colours)
    (ha : p.Allowed i j) :
    p.ordinary c + p.extra dual c ≤ p.total dual i j c + p.loss dual c := by
  let A := if p.first.any (p.crosses c) then 71 - capA dual else 0
  let B := 71 - capB dual
  let g := fun e => if p.crosses c e then cap dual i j e else 0
  have h : ∀ e ∈ range p.edges.length,
      (if p.crosses c e then 71 else 0) ≤
        g e + (if e = i then A else 0) + (if e = j then B else 0) := by
    intro e he
    by_cases hx : p.crosses c e = true
    · by_cases hi : e = i
      · subst e
        have hf : i ∈ p.first := by
          have hi := ha.1
          split at hi
          · exact False.elim ((mem_range.mp he).ne hi)
          exact hi
        have hx' := List.any_eq_true.mpr ⟨i,hf,hx⟩
        simp only [g,A,hx,hx',cap,↓reduceIte]
        omega
      by_cases hj : e = j
      · subst e
        simp only [g,B,hx,cap,hi,↓reduceIte]
        omega
      simp [g,hx,cap,hi,hj]
    simp [hx]
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq'] at hs
  rw [ordinary,sum_list,total,loss]
  change _ ≤ (∑ e ∈ range p.edges.length, g e) + p.extra dual c + (A+B)
  split_ifs at hs <;> omega

/-- L14, lines 250–275. Lower bound for the true crossing capacity
of every allowed marked graph and every nontrivial partition. -/
theorem lower (p : Piece) (dual : Bool) (i j : ℕ) (c : Colours)
    (ha : p.Allowed i j) (hc : 1 < (classes p.vertices c).card) :
    100 * ((classes p.vertices c).card-1) + p.margin dual ≤ p.total dual i j c := by
  exact Nat.le_of_add_le_add_right ((p.universal dual c hc).trans (p.loss_bound dual i j c ha))

/-- L14, lines 254–265. One explicit partition and pair of indices per
column attains both rows. Index 3 or 6 means no first mark at a one-ended piece. -/
def witness : Piece → List ℕ × ℕ × ℕ
  | b => ([0,1],0,1)
  | ab => ([0,1,1,1],0,1)
  | bqb => ([0,1,0,0,1,1],3,4)
  | bhb => ([0,1,2,3,4,5],5,0)
  | a => ([0,1,2],3,0)
  | bq => ([0,0,0,1,2],6,3)
  | bh => ([0,1,2,1,1],6,0)

def attaining (p : Piece) (i : ℕ) : ℕ := p.witness.1[i]?.getD 0

/-- L14, lines 250–275. Equality for the displayed witness proves
sharpness of each universal lower bound. -/
theorem sharp (p : Piece) (dual : Bool) :
    ∃ (i j : ℕ) (c : Colours), p.Allowed i j ∧ 1 < (classes p.vertices c).card ∧
      p.total dual i j c = 100 * ((classes p.vertices c).card-1) + p.margin dual := by
  refine ⟨p.witness.2.1,p.witness.2.2,p.attaining,?_⟩
  cases p <;> cases dual <;> decide +kernel

end C710.Packing.Piece
