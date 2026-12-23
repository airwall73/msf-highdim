module

public import C710.Proofs.ChainTerms
public import C710.Proofs.LocalPieces

@[expose] public section


/-! Termwise insertion of two marks into the full positive diagram. -/

noncomputable section
namespace C710.Marks

open Isolation Routes Blocks Finset
open scoped ENNReal

variable {d n : ℕ} {x : Site d} {r : Rows (Pair d) n}

abbrev Layer (d : ℕ) := ℕ → Matrix (Pair d) (Pair d)

def insertions (K : Chain (Site d) (Pair d)) (n : ℕ) (g : Layer d) :
    Chain (Site d) (Pair d) where
  left o a := g 0 (o,o) a * K.left o a
  right y b := g (2*n+2) b (y,y) * K.right y b
  P i a b := g (2*i+1) a b * K.P i a b
  Q i a b := g (2*i+2) a b * K.Q i a b

/-- LADDER, lines 201–209. Inserting a multiplicative weight at each
layer multiplies a prefix by the product over its own layers. -/
theorem prefix_weight (K : Chain (Site d) (Pair d)) (N : ℕ) (g : Layer d)
    {v : ℕ → Pair d} (hv : aligned (0,0) v n r) :
    (insertions K N g).weight 0 n r =
    (∏ i ∈ range (2*n+2), g i (v i) (v (i+1))) * K.weight 0 n r := by
  induction n with
  | zero =>
    let t : Pair d × Pair d := r
    change v 0 = (0,0) ∧ v 1 = t.1 ∧ v 2 = t.2 at hv
    rw [show 2*0+2 = 1+1 from rfl,prod_range_succ,prod_range_one]
    simp only [Chain.weight,insertions,hv.1,hv.2.1,hv.2.2,zero_add]
    ac_rfl
  | succ n ih =>
    let t : Rows (Pair d) n × Pair d × Pair d := r
    change aligned (0,0) v n t.1 ∧ v (2*n+3) = t.2.1 ∧ v (2*n+4) = t.2.2 at hv
    rw [show 2*n.succ+2 = 2*n+3+1 by omega,prod_range_succ,prod_range_succ]
    rw [Chain.weight, Chain.weight, ih hv.1, aligned_last hv.1, hv.2.1, hv.2.2]
    simp only [insertions,show 2*n.succ+1 = 2*n+3 by omega]
    ac_rfl

/-- LADDER, lines 201–209. The last triangle completes the product
at exactly 2n+3 layers. -/
theorem term_weight (K : Chain (Site d) (Pair d)) (g : Layer d)
    (D : Diagram n x) (hv : aligned (0,0) D.row n r) :
    (insertions K n g).term 0 x n r =
      (∏ i ∈ range (2*n+3), g i (D.row i) (D.row (i+1))) * K.term 0 x n r := by
  rw [Chain.term,Chain.term,prod_range_succ,prefix_weight K n g hv,aligned_last hv,D.finish]
  simp only [insertions]
  ac_rfl

/-- LADDER, lines 201–209. A single tag weighs the displacement
between the two ports as specified by L08. -/
def singleMark (n : ℕ) (a : ℝ) (e : Tag) : Layer d := fun i u v =>
  if i = e.1 then mark a (site v (exitPort n i e.2) - site u e.2) else 1

def both (n : ℕ) (a b : ℝ) (e f : Tag) : Layer d := fun i u v =>
  singleMark n a e i u v * singleMark n b f i u v

/-- LADDER, lines 201–209. Exactly one layer contributes per tag. -/
theorem single_product (D : Diagram n x) (a : ℝ) {e : Tag} (he : e.1 < 2*n+3) :
    (∏ i ∈ range (2*n+3), singleMark n a e i (D.row i) (D.row (i+1))) =
      mark a (Routes.step D e) := by
  simp only [singleMark,prod_ite_eq',mem_range,ite_eq_left he]
  rfl

/-- LADDER, lines 201–209. Both selected marks may be in one layer,
where they occupy distinct ports. -/
theorem both_product (K : Chain (Site d) (Pair d)) (D : Diagram n x)
    (hv : aligned (0,0) D.row n r) (a b : ℝ) {e f : Tag}
    (he : e.1 < 2*n+3) (hf : f.1 < 2*n+3) :
    (insertions K n (both n a b e f)).term 0 x n r =
      mark a (Routes.step D e) * mark b (Routes.step D f) * K.term 0 x n r := by
  rw [term_weight K _ D hv]
  unfold both
  rw [prod_mul_distrib,single_product D a he,single_product D b hf]

end C710.Marks
