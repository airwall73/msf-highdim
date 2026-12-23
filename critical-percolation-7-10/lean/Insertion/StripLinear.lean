module

public import Insertion.StripWalk

@[expose] public section


/-! C09–C15 (1091–1128). Positive sums and linearity of the walk operators. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem adj_add (f g : Test) : adj (f+g) = adj f + adj g := by
  ext; simp [adj,sum_add_distrib]

theorem adj_sub (f g : Test) : adj (f-g) = adj f - adj g := by
  ext; simp [adj,sum_sub_distrib]

theorem adj_mul (r : ℝ) (f : Test) : adj (fun x => r*f x) = fun x => r*adj f x := by
  ext; simp [adj,mul_sum]

theorem run_add (f g : Test) (n : ℕ) (i : Dir) :
    run n i (f+g) = run n i f + run n i g := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => ext; simp [run,ih,sum_add_distrib]

theorem run_mul (r : ℝ) (f : Test) (n : ℕ) (i : Dir) :
    run n i (fun x => r*f x) = fun x => r*run n i f x := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => ext; simp only [run,ih,mul_sum]

theorem nb_add (f g : Test) (n : ℕ) : nb n (f+g) = nb n f + nb n g := by
  cases n with
  | zero => rfl
  | succ n => ext; simp [nb,col,run_add,sum_add_distrib]

theorem nb_mul (r : ℝ) (f : Test) (n : ℕ) :
    nb n (fun x => r*f x) = fun x => r*nb n f x := by
  cases n with
  | zero => rfl
  | succ n => ext; simp [nb,col,run_mul,mul_sum]

theorem walk_add (f g : Test) (n : ℕ) : walk n (f+g) = walk n f + walk n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,adj_add]; rfl

theorem walk_mul (r : ℝ) (f : Test) (n : ℕ) :
    walk n (fun x => r*f x) = fun x => r*walk n f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,adj_mul]; rfl

theorem adj_walk (n : ℕ) (f : Test) : walk n (adj f) = walk (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih]; rfl

theorem walk_mono {f g : Test} (h : f ≤ g) (n : ℕ) : walk n f ≤ walk n g := by
  induction n with
  | zero => exact h
  | succ n ih => exact adj_mono ih

variable {f g F : Test} {s : Finset Point}

theorem run_pair (h : ∀ y, ∑ x ∈ s, f x * g (x+y) ≤ F y) (n : ℕ) (i : Dir) (y : Point) :
    ∑ x ∈ s, f x * run n i g (x+y) ≤ run n i F y := by
  induction n generalizing i y with
  | zero => exact h y
  | succ n ih =>
    simp only [run,mul_sum,add_sub_assoc]
    rw [sum_comm]
    exact sum_le_sum fun k _ => ih k _

theorem nb_pair (h : ∀ y, ∑ x ∈ s, f x * g (x+y) ≤ F y) (n : ℕ) (y : Point) :
    ∑ x ∈ s, f x * nb n g (x+y) ≤ nb n F y := by
  cases n with
  | zero => exact h y
  | succ n =>
    simp only [nb_succ,col,mul_sum,add_sub_assoc]
    rw [sum_comm]
    exact sum_le_sum fun k _ => run_pair h n k _

theorem walk_pair (h : ∀ y, ∑ x ∈ s, f x * g (x+y) ≤ F y) (n : ℕ) (y : Point) :
    ∑ x ∈ s, f x * walk n g (x+y) ≤ walk n F y := by
  induction n generalizing y with
  | zero => exact h y
  | succ n ih =>
    simp only [walk,adj,mul_sum,add_sub_assoc]
    rw [sum_comm]
    exact sum_le_sum fun _ _ => ih _

end C710.NoBLE.Directed.Spatial.Cut.Strip
