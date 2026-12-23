module

public import Insertion.StripGeometry
public import Insertion.StripTail

@[expose] public section


/-! M13 (1556). The constant and squared-distance tests for the
unrestricted and nonbacktracking walk on twenty directions. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def unit : Test := fun _ => 1

theorem adj_R : adj R = fun x => 20*(R+unit) x := by
  funext x
  have hv : ∑ i, (R (x-edge i)+R (x-edge (rev i))) = 20 * (2*(R x + 1)) := by
    have ht (i : Dir) : R (x-edge i)+R (x-edge (rev i)) = 2*(R x + 1) := by
      rw [opposite,sub_neg_eq_add,add_comm (R _) (R _)]
      simpa only [R,Plaquette.unit_sq,add_comm (edge i),add_comm (-edge i),
        ← sub_eq_add_neg,add_comm (1:ℝ)] using parallelogram (edge i) x
    simp only [ht]
    norm_num [Dir]
  rw [sum_add_distrib,show (∑ i, R (x-edge (rev i))) = ∑ i, R (x-edge i) from
    Equiv.sum_comp flip (fun i => R (x-edge i))] at hv
  simp only [adj,Pi.add_apply,unit]
  linarith

theorem walk_unit (n : ℕ) (x : Point) : walk n unit x = 20^n := by
  induction n generalizing x with
  | zero => simp [walk,unit]
  | succ n ih => simp [walk,adj,ih,pow_succ',Dir]

theorem walk_sub (f g : Test) (n : ℕ) : walk n (f-g) = walk n f - walk n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,adj_sub]; rfl

theorem walk_R (n : ℕ) : walk n R 0 = n * (20:ℝ)^n := by
  induction n with
  | zero => simp [walk,R_zero]
  | succ n ih =>
    rw [← adj_walk,adj_R,walk_mul,walk_add]
    simp only [Pi.add_apply,walk_unit,ih,pow_succ]
    push_cast
    ring

theorem nb_R : nb 2 R 0 = 800 ∧ nb 3 R 0 = 23220 ∧
    nb 4 R 0 = 593600 ∧ nb 5 R 0 = 14174420 := by
  norm_num [nb2,nb3,nb4,nb5,walk_R]

def level (k : ℕ) (x : Point) : ℝ := if l1 x = k then 1 else 0
def layer (k : ℕ) (x : Point) : ℝ := if l1 x = k then R x else 0

theorem adj_atom : adj atom = level 1 := by
  funext x
  by_cases h : l1 x = 1
  · obtain ⟨i,rfl⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    rw [adj,sum_eq_single_of_mem i (mem_univ _) (fun k _ hk =>
      by simp [atom,sub_eq_zero,edge_inj.eq_iff,Ne.symm hk])]
    simp [atom,level,h]
  have hn (i : Dir) : x ≠ edge i := by
    rintro rfl
    have hh := edge_mem i
    exact h (Nat.le_antisymm hh.2 hh.1)
  simp [adj,atom,sub_eq_zero,hn,level,h]

theorem unit_returns : walk 3 (level 1) 0 = 1140 := by
  rw [← adj_atom,adj_walk]
  exact returns.1

theorem walk_equal {f g : Test} (n : ℕ)
    (h : ∀ y, l1 y ≤ n → l1 y%2 = n%2 → f y = g y) : walk n f 0 = walk n g 0 := by
  have hh (y) (hy : Reach 0 n y) : f y = g y := by
    rw [Reach,l1_zero,zero_add] at hy
    exact h _ hy.1 hy.2
  exact le_antisymm (local_walk _ _ fun y hy => (hh y hy).le)
    (local_walk _ _ fun y hy => (hh y hy).ge)
end C710.NoBLE.Directed.Spatial.Cut.Strip
