module

public import Insertion.MissingSquares

@[expose] public section


/-! The square injection for the punctured graph, §4.2. -/
noncomputable section
namespace C710.Punctured

open Orbit Numeric C710.Directed Triangle Finset
open NoSquare (steps)
open scoped ENNReal

def cut : Cuts := {missing}

/-- R10, lines 615–616. Link the finite route count to the original
previous-site recursion of the deleted triple. -/
theorem route_eq (n : ℕ) (p : Option Point) (x y : Point) :
    ((routes cut n p x y).card : ℝ≥0∞) = paths n p x y := by
  induction n generalizing p x with
  | zero =>
    rw [paths,routes]
    split <;> simp
  | succ n ih =>
    have he : exits cut p x = (steps.image (fun z => z+x)).filter
        (fun w => ¬ (some w = p ∨ s(x,w) = missing)) := by
      ext w
      simp only [exits,near,cut,mem_filter,mem_singleton]
      rw [show PathCount.neighbors nn x = steps.image (fun z => z+x) from rfl]
      tauto
    rw [paths,route_card,Nat.cast_sum,he,Finset.sum_filter,Finset.sum_image
      (add_left_injective x).injOn]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [add_comm z,ih,ite_not]

theorem walk_eq (x y : Point) : mass cut q x y = walk x y := by
  simp only [mass,walk,route_eq]

/-- R10, lines 604–616. The entire deleted entry comparison at p₂. -/
theorem decoration : Decoration := by
  let a : Squares.Axis := (0,true)
  have ha : Squares.vector a = neighbour := rfl
  have hn (x) : (Squares.throughEdge a x).card ≤ 36 := by
    rw [Squares.loss_counts]; split_ifs <;> decide
  have hr (x) (h : x ∉ Squares.affected a) : (Squares.throughEdge a x).card = 0 := by
    simp [Squares.affected] at h
    simp [Squares.loss_counts,h]
  have hb (x) : Squares.Blocked cut x (Squares.throughEdge a x).card := by
    simpa only [cut,missing,ha] using Squares.removed a x
  intro x y
  have H := Squares.comparison cut _ (Squares.affected a) hb hn hr x y
  rw [Squares.loss_bill,walk_eq] at H
  simpa only [cut,Finset.coe_singleton,kernel] using H

end C710.Punctured
