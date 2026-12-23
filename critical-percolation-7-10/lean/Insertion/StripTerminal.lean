module

public import Insertion.StripFork
public import Insertion.StripMarks

@[expose] public section


/-! M14–M19 (1159–1173, 1558–1575). Sum over the last through
set, charging common visits and distinct visits separately. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped Classical

theorem remainder_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (q : Node) (y : Point) {A : Finset Point} (ha : q.via = (A:Vert)) :
    (law p).real (remainder q y) ≤ (∑ a ∈ A, forkSum p q y a)/2 := by
  have h := (marked_twice hp q y ha).trans (sum_le_sum fun a _ => mark_le hp hb q y a)
  linarith only [h]

def lastCost (p : unitInterval) (q : Node) (y a : Point) :=
  restricted p q.block q.origin a * X p root (y-a) + forkSum p q y a/2

theorem node_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (q : Node) (y : Point) {A : Finset Point} (ha : q.via = (A:Vert)) :
    X p q y ≤ ∑ a ∈ A, lastCost p q y a := by
  rw [show (∑ a ∈ A, lastCost p q y a) =
    (∑ a ∈ A, restricted p q.block q.origin a * X p root (y-a)) +
    (∑ a ∈ A, forkSum p q y a)/2 by simp only [lastCost,sum_add_distrib,sum_div]]
  exact (split_stop _ _ _).trans (add_le_add (common_bound hb q ha y)
    (remainder_le hp hb q y ha))

theorem finite_after {q : Node} (h : q.old.Finite) (k : Index) :
    (after q k).old.Finite ∧ (after q k).via.Finite :=
  ⟨Set.finite_singleton _,k.2.2.finite_toSet.union h⟩

theorem finite_tree (hp : p < pc nnSteps) (d : Option Dir) (n : ℕ) :
    ∀ t, ((tree hp d n).state t).old.Finite ∧ ((tree hp d n).state t).via.Finite := by
  induction n with
  | zero =>
    cases d <;> exact fun _ => ⟨Set.finite_empty,Set.finite_singleton _⟩
  | succ n ih =>
    have h : ∀ t, (((tree hp d n).grow hp).state t).old.Finite ∧
        (((tree hp d n).grow hp).state t).via.Finite :=
      fun t => finite_after (ih t.1).1 t.2
    cases d with
    | none => exact h
    | some i =>
      cases n with
      | zero =>
        change ∀ t : ((tree hp (some i) 0).grow hp).path ⊕ Cluster, _
        rintro (t|C)
        · exact h t
        exact finite_after (q:=root) Set.finite_empty (rev i,0,C)
      | succ => exact h

def invoice (hp : p < pc nnSteps) (d : Option Dir) (n : ℕ)
    (y : Point) (t : (tree hp d n).path) :=
  min 1 (∑ a ∈ (finite_tree hp d n t).2.toFinset, lastCost p ((tree hp d n).state t) y a)

theorem invoice_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (d : Option Dir) (n : ℕ) (y : Point) (t : (tree hp d n).path) :
    X p ((tree hp d n).state t) y ≤ invoice hp d n y t :=
  le_min ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    (node_le hp hb _ _ (finite_tree hp d n t).2.coe_toFinset.symm)

def diagrams (hp : p < pc nnSteps) (d : Option Dir) (n : ℕ) (y : Point) :=
  ∑' t, (tree hp d n).w t * invoice hp d n y t

theorem history_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (d : Option Dir) (n : ℕ) (y : Point) :
    (tree hp d n).stopAt y ≤ diagrams hp d n y := by
  have hl := invoice_le hp hb d n y
  exact ((tree hp d n).stop_sum y).tsum_le_tsum
    (fun t => mul_le_mul_of_nonneg_left (hl t) ((tree hp d n).pos t))
    ((tree hp d n).bounded (f:=invoice hp d n y)
      (fun t => measureReal_nonneg.trans (hl t)) (fun _ => min_le_left _ _))

theorem absolute_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (n : ℕ) (y : Point) (i : Dir) :
    |(actual hp (n+1)).xi.fn y| ≤ diagrams hp none (n+1) y ∧
    |((actual hp (n+1)).directed i).fn y| ≤ diagrams hp (some i) (n+1) y := by
  rw [abs_xi,abs_directed,show (unitAt (n+1)).fn y = 0 by simp [unitAt,K.delta,C710.NoBLE.atom],sub_zero]
  exact ⟨history_le hp hb _ _ _,history_le hp hb _ _ _⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
