module

public import Insertion.ChainReturn

@[expose] public section


/-! M17–M19 (1529–1533 and 1571–1575). Shift the initial
shell tables one unit at a time. At radius k at most k of
the twenty moves go inwards. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

def delayed (n : ℕ) : ℕ → ℕ → ℝ
  | 0,k => shellCap n k
  | l+1,k => if k = 0 then high n (l+1) else if k = 1 then high n (l+2) else
    delayed n l (k+1) + (k:ℝ)/20 * max 0 (delayed n l (k-1) - delayed n l (k+1))

theorem delayed_le {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 4) (l : ℕ) (x : Point)
    (hx : l1 x + l ≤ 9) : coeff n l x ≤ delayed n l (l1 x) := by
  induction l generalizing x with
  | zero => exact shell_loss hn hu (by omega : l1 x ≤ 10) le_rfl
  | succ l ih =>
    rw [delayed]
    split
    · rename_i he
      rw [l1_eq_zero.mp he]
      exact (interval _ _ hu (by omega)).2
    split
    · rename_i he
      rw [edge_green hu _ (show x ∈ nnSteps from ⟨by omega,by omega⟩)]
      exact (interval _ _ hu (by omega)).2
    let k := l1 x - 1
    let b := delayed n l (l1 x+1)
    let w := max 0 (delayed n l k - b)
    have hk : l1 x = k+1 := by unfold k; omega
    have ht (i : Dir) : coeff n l (x-edge i) ≤ b + w * level k (x-edge i) := by
      have hs := unit_change x i
      apply (ih _ (by omega)).trans
      by_cases he : l1 (x-edge i) = k
      · rw [he,level,ite_eq_left he,mul_one]
        exact sub_le_iff_le_add'.mp (le_max_right _ _)
      rw [level,ite_eq_right he,mul_zero,add_zero,show l1 (x-edge i) = l1 x+1 by omega]
    have hh := sum_le_sum (s:=univ) fun i _ => ht i
    rw [← adj,adj_eq,← ReturnCertificate.advance hu,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,dir_count] at hh
    have hl := down_level hk
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,← hk] at hl
    unfold adj at hl
    have hw := mul_le_mul_of_nonneg_left hl (show 0 ≤ w from le_max_left _ _)
    change _ ≤ b + (l1 x:ℝ)/20 * w
    push_cast at hh
    linarith only [hh,hw]

theorem green_loose {x : Point} {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 4)
    (l : ℕ) (hx : 4 ≤ l1 x) : coeff n l x ≤ shellCap n 4 := by
  induction l with
  | zero => exact shell_loss hn hu (by decide) hx
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Orbit.recursion hu]
      exact (sub_le_self _ (ReturnCertificate.green_pos (by omega) _ _)).trans ih

set_option maxHeartbeats 3200000 in
theorem shell_three {x : Point} (hx : 2 ≤ l1 x) : coeff 3 3 x ≤ 43007/10^6 := by
  by_cases he : 4 ≤ l1 x
  · exact (green_loose (by decide) (by decide) 3 he).trans
      (by norm_num [shellCap,Shell.bound,Shell.row])
  apply (delayed_le (by decide) (by decide) 3 x (by omega)).trans
  rcases show l1 x = 2 ∨ l1 x = 3 by omega with ht|ht <;>
    norm_num [ht,delayed,shellCap,Shell.bound,Shell.row,high,max_def]

def tripleOff (j : Fin 6) :=
  alpha^3*(43007/10^6) + 3*(1064/1000)^2*(d j*(L^4 * (174238/10^6)))

theorem cube_tight (h : Zone p j) {x : Point} (hx : x ≠ 0) :
    reduced p 3 x ≤ tripleOff j := by
  have ha := reduced_increase h (n:=2) (by decide) x
  have hb := off_cost h (n:=4) (l:=3) (x:=x) (by decide)
    (by norm_num : (0:ℝ) ≤ 174238/10^6) ((c431 hx).trans (by norm_num [Finite.val]))
  have he : coeff 3 3 x ≤ 43007/10^6 := by
    by_cases hs : 2 ≤ l1 x
    · exact shell_three hs
    have hn : l1 x ≠ 0 := mt l1_eq_zero.mp hx
    rw [edge_green (by decide) _ (show x ∈ nnSteps from ⟨by omega,by omega⟩)]
    exact (interval 3 4 (by decide) (by decide)).2.trans (by norm_num [high])
  norm_num [tripleOff] at ha hb ⊢
  linarith only [ha,hb,mul_le_mul_of_nonneg_left he (pow_nonneg alpha_nn 3)]

end C710.NoBLE.Directed.Spatial.Cut.Strip
