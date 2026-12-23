module

public import Insertion.StripSix
public import Insertion.StripRates

@[expose] public section


/-! M13 (1556). Integer geometry of the first five steps. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem change_one (x : Point) (i : Dir) {A : Type} [AddCommMonoid A] (f : ℤ → A) :
    (∑ j, f ((x-edge i) j)) + f (x i.2) = (∑ j, f (x j)) + f (x i.2-edge i i.2) := by
  rw [← sum_erase_add _ _ (mem_univ i.2),
    ← sum_erase_add univ (fun j => f (x j)) (mem_univ i.2),Pi.sub_apply]
  rw [add_right_comm]
  congr 2
  exact sum_congr rfl fun j hj => by
    rw [Pi.sub_apply,show edge i j = 0 from Pi.single_eq_of_ne (mem_erase.mp hj).1 _,sub_zero]

theorem shift_l1 (x : Point) (i : Dir) :
    l1 (x-edge i) + (x i.2).natAbs = l1 x + (x i.2-edge i i.2).natAbs :=
  change_one x i Int.natAbs

theorem unit_change (x : Point) (i : Dir) :
    l1 (x-edge i) = l1 x + 1 ∨ l1 (x-edge i)+1 = l1 x := by
  have h := shift_l1 x i
  have he : edge i i.2 = -1 ∨ edge i i.2 = 1 := by simp [edge]
  rcases he with he|he <;> rw [he] at h <;> omega

theorem shift_R (x : Point) (i : Dir) :
    R (x-edge i) + (x i.2:ℝ)^2 = R x + ((x i.2:ℝ)-edge i i.2)^2 := by
  simp only [R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simpa using change_one x i (fun z => (z:ℝ)^2)

theorem descend (x : Point) (i : Dir) (h : l1 (x-edge i)+1 = l1 x) :
    R (x-edge i) ≤ R x - 1 ∧ (x i.2 ≠ 0) := by
  have hc := shift_l1 x i
  have hs := shift_R x i
  have he : edge i i.2 = -1 ∨ edge i i.2 = 1 := by simp [edge]
  rcases he with he|he <;> rw [he] at hc hs
  · have ha : (x i.2:ℝ) ≤ -1 := by exact_mod_cast (show x i.2 ≤ -1 by omega)
    push_cast at hs
    exact ⟨by linarith,by omega⟩
  have ha : (1:ℝ) ≤ x i.2 := by exact_mod_cast (show 1 ≤ x i.2 by omega)
  push_cast at hs
  exact ⟨by linarith,by omega⟩

theorem l1_zero : l1 (0:Point) = 0 := l1_eq_zero.mpr rfl
theorem R_zero : R 0 = 0 := by simp [R,euclidean]

theorem R_one {x : Point} (hx : l1 x = 1) : R x = 1 := by
  obtain ⟨i,rfl⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
  exact Plaquette.unit_sq _

def Reach (x : Point) (n : ℕ) (y : Point) : Prop :=
  l1 y ≤ l1 x + n ∧ l1 y % 2 = (l1 x+n)%2

theorem closer {x y : Point} {n : ℕ} {i : Dir} (h : Reach (x-edge i) n y) :
    Reach x (n+1) y := by
  unfold Reach at *
  rcases unit_change x i with h|h <;> omega

theorem local_walk {f g : Test} (n : ℕ) (x : Point)
    (h : ∀ y, Reach x n y → f y ≤ g y) : walk n f x ≤ walk n g x := by
  induction n generalizing x with
  | zero => exact h x ⟨le_rfl,rfl⟩
  | succ n ih =>
    rw [walk,walk,adj,adj]
    exact sum_le_sum fun i _ => ih _ fun y hy => h y (closer hy)

theorem local_run {f g : Test} (n : ℕ) (i : Dir) (x : Point)
    (h : ∀ y, Reach x n y → f y ≤ g y) : run n i f x ≤ run n i g x := by
  induction n generalizing x i with
  | zero => exact h x ⟨le_rfl,rfl⟩
  | succ n ih =>
    rw [run,run]
    exact sum_le_sum fun i _ => ih i _ fun y hy => h y (closer hy)

theorem local_nb {f g : Test} (n : ℕ) (h : ∀ y, l1 y ≤ n → l1 y%2 = n%2 → f y ≤ g y) :
    nb n f 0 ≤ nb n g 0 := by
  cases n with
  | zero => exact h 0 (by rw [l1_zero]) (by rw [l1_zero])
  | succ n =>
    rw [nb_succ,nb_succ]
    refine sum_le_sum fun i _ => local_run n i (0-edge i) fun y hy => ?_
    have hh := closer hy
    rw [Reach,l1_zero,zero_add] at hh
    exact h y hh.1 hh.2
end C710.NoBLE.Directed.Spatial.Cut.Strip
