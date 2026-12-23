module

public import Insertion.StripLinear

@[expose] public section


/-! C12–C15 (1110–1128). Derive the required polynomials from
the walk recurrence before applying the return certificates. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem adj_nb (n : ℕ) (f : Test) : adj (nb n f) = nb n (adj f) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₁ h₂ =>
    rw [nb_recur,nb_recur]
    change adj (adj (nb (n+1) f) - (fun x => (if n = 0 then 20 else 19) * nb n f x)) = _
    rw [adj_sub,adj_mul,h₁,h₂]
    rfl

theorem nb0 (f : Test) (x : Point) :
    nb 0 f x = walk 0 f x := rfl

theorem nb1 (f : Test) (x : Point) :
    nb 1 f x = walk 1 f x := rfl

theorem nb2 (f : Test) (x : Point) :
    nb 2 f x = walk 2 f x - 20*walk 0 f x := by
  rw [nb_recur 0,adj_nb]
  simp only [Nat.reduceAdd,nb1,nb0,adj_walk,ite_true]

theorem nb3 (f : Test) (x : Point) :
    nb 3 f x = walk 3 f x - 39*walk 1 f x := by
  rw [nb_recur 1,adj_nb]
  simp only [Nat.reduceAdd,nb2,nb1,adj_walk,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  all_goals ring

theorem nb4 (f : Test) (x : Point) :
    nb 4 f x = walk 4 f x - 58*walk 2 f x + 380*walk 0 f x := by
  rw [nb_recur 2,adj_nb]
  simp only [Nat.reduceAdd,nb3,nb2,adj_walk,ite_eq_right (by decide : (2:ℕ) ≠ 0)]
  all_goals ring

theorem nb5 (f : Test) (x : Point) :
    nb 5 f x = walk 5 f x - 77*walk 3 f x + 1121*walk 1 f x := by
  rw [nb_recur 3,adj_nb]
  simp only [Nat.reduceAdd,nb4,nb3,adj_walk,ite_eq_right (by decide : (3:ℕ) ≠ 0)]
  all_goals ring

theorem nb6 (f : Test) (x : Point) :
    nb 6 f x = walk 6 f x - 96*walk 4 f x + 2223*walk 2 f x - 7220*walk 0 f x := by
  rw [nb_recur 4,adj_nb]
  simp only [Nat.reduceAdd,nb5,nb4,adj_walk,ite_eq_right (by decide : (4:ℕ) ≠ 0)]
  all_goals ring

theorem nb7 (f : Test) (x : Point) :
    nb 7 f x = walk 7 f x - 115*walk 5 f x + 3686*walk 3 f x - 28519*walk 1 f x := by
  rw [nb_recur 5,adj_nb]
  simp only [Nat.reduceAdd,nb6,nb5,adj_walk,ite_eq_right (by decide : (5:ℕ) ≠ 0)]
  all_goals ring

theorem nb8 (f : Test) (x : Point) :
    nb 8 f x = walk 8 f x - 134*walk 6 f x + 5510*walk 4 f x - 70756*walk 2 f x + 137180*walk 0 f x := by
  rw [nb_recur 6,adj_nb]
  simp only [Nat.reduceAdd,nb7,nb6,adj_walk,ite_eq_right (by decide : (6:ℕ) ≠ 0)]
  all_goals ring

theorem nb9 (f : Test) (x : Point) :
    nb 9 f x = walk 9 f x - 153*walk 7 f x + 7695*walk 5 f x - 140790*walk 3 f x + 679041*walk 1 f x := by
  rw [nb_recur 7,adj_nb]
  simp only [Nat.reduceAdd,nb8,nb7,adj_walk,ite_eq_right (by decide : (7:ℕ) ≠ 0)]
  all_goals ring

theorem nb10 (f : Test) (x : Point) :
    nb 10 f x = walk 10 f x - 172*walk 8 f x + 10241*walk 6 f x - 245480*walk 4 f x + 2023405*walk 2 f x - 2606420*walk 0 f x := by
  rw [nb_recur 8,adj_nb]
  simp only [Nat.reduceAdd,nb9,nb8,adj_walk,ite_eq_right (by decide : (8:ℕ) ≠ 0)]
  all_goals ring

end C710.NoBLE.Directed.Spatial.Cut.Strip
