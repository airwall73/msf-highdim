module

public import Insertion.SecondShell

@[expose] public section


/-! M17–M19 (1529–1533, 1571–1575). Average the derivative
before taking its supremum. At a neighbour remove the forbidden
zero argument of the initial Green term. -/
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

def lineN (p : unitInterval) (n : ℕ) (x : Point) :=
  if x = 0 then 0 else reduced p n x

def offGreen (n : ℕ) (x : Point) :=
  alpha^n * coeff n (n+1) x - alpha^n*coeff n n 0/20 * adj atom x

def feeRise (j : Fin 6) (n : ℕ) (b : ℝ) :=
  ((n:ℝ)+1)*(1064/1000)^n * (d j*(L^(2+n)*b))

theorem adj_green (h : Zone p j) {n : ℕ} (hn : 2+n ≤ 4) {x : Point}
    {b : ℝ} (hb : 0 ≤ b) (hc : Orbit.cost (2+n) (1+n+1) x ≤ b) :
    adj (lineN p (n+1)) x ≤ 20*(offGreen (n+1) x + feeRise j n b) := by
  have ht (y) : lineN p (n+1) y ≤
      alpha^(n+1) * coeff (n+1) (n+1) y - alpha^(n+1)*coeff (n+1) (n+1) 0 * atom y +
      ((n:ℝ)+1)*(1064/1000)^n * (rise p * V p (2+n) (1+n) y) := by
    by_cases he : y = 0
    · simp only [lineN,he,atom,ite_true,mul_one,sub_self,zero_add]
      exact mul_nonneg (by positivity) (mul_nonneg (step_nn h.lo) (v_nn _ _ _ _))
    rw [lineN,ite_eq_right he,atom,ite_eq_right he,mul_zero,sub_zero]
    exact reduced_increase h (by omega) y
  have hu := adj_mono ht x
  have hv := off_cost h (by omega : 2+n ≤ 4) hb hc
  let v := ((n:ℝ)+1)*(1064/1000)^n
  have hh : 0 ≤ v := by unfold v; positivity
  simp only [adj,sum_add_distrib,sum_sub_distrib,← mul_sum] at hu
  rw [← adj,← adj,← adj,← adj,adj_v h.sub,adj_eq (coeff _ _),
    ← ReturnCertificate.advance (by omega : n+1 ≤ 4)] at hu
  unfold offGreen feeRise
  apply hu.trans
  unfold v at hh
  linarith only [mul_le_mul_of_nonneg_left hv hh]

theorem adj_atom_near (i : Dir) : adj atom (edge i) = 1 := by
  rw [adj,sum_eq_single i]
  · simp [atom]
  · intro k _ hk
    simp [atom,sub_eq_zero,edge_inj.eq_iff,Ne.symm hk]
  simp

theorem offGreen_le (n : ℕ) (hn : n ≤ 4) (x : Point) :
    offGreen n x ≤ alpha^n * coeff n (n+1) x := by
  apply sub_le_self
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg alpha_nn _)
    (ReturnCertificate.green_pos hn _ _)) (by norm_num)) (sum_nonneg fun _ _ => atom_nn _)

theorem near_green (i : Dir) :
    offGreen 1 (edge i) ≤ 63/10000 ∧ offGreen 2 (edge i) ≤ 1177/100000 ∧
    offGreen 3 (edge i) ≤ 1877/100000 := by
  have he (n : ℕ) (hn : n ≤ 3) : offGreen n (edge i) ≤
      alpha^n*high n (n+2) - alpha^n*low n n/20 := by
    rw [offGreen,adj_atom_near,mul_one,edge_green (by omega) _ (edge_mem i)]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (interval _ _ (by omega) (by omega)).2
      (pow_nonneg alpha_nn _)) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (interval _ _ (by omega) (by omega)).1 (pow_nonneg alpha_nn _)) (by norm_num))
  exact ⟨(he 1 (by decide)).trans (by norm_num [high,low,alpha]),
    (he 2 (by decide)).trans (by norm_num [high,low,alpha]),
    (he 3 (by decide)).trans (by norm_num [high,low,alpha])⟩

set_option maxHeartbeats 9500000 in
theorem outer_green {x : Point} (hx : 2 ≤ l1 x) :
    offGreen 1 x ≤ 681/100000 ∧ offGreen 2 x ≤ 6784/1000000 ∧ offGreen 3 x ≤ 1877/100000 := by
  have ht {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 3) :
      offGreen n x ≤ alpha^n * (if 4 ≤ l1 x then shellCap n 4 else delayed n (n+1) (l1 x)) := by
    apply (offGreen_le n (by omega) x).trans
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg alpha_nn _)
    split
    · exact green_loose hn (by omega) _ (by assumption)
    exact delayed_le hn (by omega) _ _ (by omega)
  refine ⟨(ht (n:=1) (by decide) (by decide)).trans ?_,
    (ht (n:=2) (by decide) (by decide)).trans ?_,(ht (n:=3) (by decide) (by decide)).trans ?_⟩
  all_goals
    by_cases he : 4 ≤ l1 x
    · rw [ite_eq_left he]; norm_num [shellCap,Shell.bound,Shell.row,alpha]
    rcases show l1 x = 2 ∨ l1 x = 3 by omega with hl|hl <;>
      norm_num [hl,delayed,shellCap,Shell.bound,Shell.row,high,max_def,alpha]

end C710.NoBLE.Directed.Spatial.Cut.Strip
