module

public import Insertion.CutRemainder

@[expose] public section


/-! C09–C15, M13 (1091–1128, 1556). A real test function on
displacements after a non-backtracking walk. The incoming direction
is retained in run and summed over in nb. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

abbrev Test := Point → ℝ
def adj (f : Test) (x : Point) := ∑ i, f (x-edge i)
def walk : ℕ → Test → Test
  | 0, f => f
  | n+1, f => adj (walk n f)

def run : ℕ → Dir → Test → Test
  | 0, _, f => f
  | n+1, i, f => fun x => ∑ k ∈ univ.erase (rev i), run n k f (x-edge k)

def col (n : ℕ) (i : Dir) (f : Test) (x : Point) := run n i f (x-edge i)
def nb : ℕ → Test → Test
  | 0, f => f
  | n+1, f => fun x => ∑ i, col n i f x

def flip : Equiv.Perm Dir := ⟨rev,rev,twice,twice⟩

variable {f g : Test}

theorem adj_mono (h : f ≤ g) : adj f ≤ adj g :=
  fun _ => sum_le_sum fun _ _ => h _

theorem run_mono (h : f ≤ g) (n : ℕ) (i : Dir) : run n i f ≤ run n i g := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih => exact fun _ => sum_le_sum fun k _ => ih k _

theorem run_nn (h : 0 ≤ f) (n : ℕ) (i : Dir) : 0 ≤ run n i f := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih => exact fun _ => sum_nonneg fun k _ => ih k _

theorem run_walk (h : 0 ≤ f) (n : ℕ) (i : Dir) : run n i f ≤ walk n f := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    intro x
    rw [run,walk,adj]
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun k _ _ => run_nn h n k (x-edge k))).trans (sum_le_sum fun k _ => ih k (x-edge k))

theorem nb_nn (h : 0 ≤ f) (n : ℕ) : 0 ≤ nb n f := by
  cases n with
  | zero => exact h
  | succ n => exact fun _ => sum_nonneg fun k _ => run_nn h n k _

theorem nb_mono (h : f ≤ g) (n : ℕ) : nb n f ≤ nb n g := by
  cases n with
  | zero => exact h
  | succ n => exact fun _ => sum_le_sum fun k _ => run_mono h n k _

theorem nb_walk (h : 0 ≤ f) (n : ℕ) : nb n f ≤ walk n f := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact fun x => sum_le_sum fun k _ => run_walk h n k (x-edge k)

theorem nb_succ (n : ℕ) (f : Test) (x : Point) :
    nb (n+1) f x = ∑ i, col n i f x := rfl

theorem cut_back (n : ℕ) (i : Dir) (f : Test) (x : Point) :
    run (n+1) i f x + col n (rev i) f x = nb (n+1) f x := by
  rw [nb_succ,run]
  exact sum_erase_add _ _ (mem_univ _)

theorem sum_run (n : ℕ) (f : Test) (x : Point) :
    ∑ i, run n i f x = (if n = 0 then 20 else 19) * nb n f x := by
  cases n with
  | zero => norm_num [run,nb,Dir]
  | succ n =>
    have h := sum_congr (s₁:=univ) rfl fun i _ => cut_back n i f x
    have he := Equiv.sum_comp flip (fun i => col n i f x)
    change (∑ i, col n (rev i) f x) = nb (n+1) f x at he
    rw [sum_add_distrib,he,sum_const,card_univ,show Fintype.card Dir = 20 by decide,
      nsmul_eq_mul] at h
    push_cast at h
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    linarith only [h]

theorem nb_recur (n : ℕ) (f : Test) :
    nb (n+2) f = fun x => adj (nb (n+1) f) x - (if n = 0 then 20 else 19) * nb n f x := by
  funext x
  have h := sum_congr (s₁:=univ) rfl fun i _ => cut_back n i f (x-edge i)
  simp only [sum_add_distrib,col,opposite,sub_neg_eq_add,sub_add_cancel] at h
  have he := Equiv.sum_comp flip (fun i => run n i f x)
  change (∑ i, run n (rev i) f x) = _ at he
  rw [he,sum_run] at h
  exact eq_sub_of_add_eq h

theorem nb_one (f : Test) : nb 1 f = adj f := rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
