module

public import Insertion.Round18Cut

@[expose] public section


/-! M17–M19, 1529–1533, 1571–1575. At the starting point the
first four delayed shells suffice for the fourth convolution. -/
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

set_option maxHeartbeats 7800000 in
theorem start_four_line (x : Point) :
    lineN StartingPoint.start 4 x ≤ 1/10 := by
  by_cases hx : x = 0
  · rw [lineN,ite_eq_left hx]; norm_num
  rw [lineN,ite_eq_right hx]
  by_cases he : l1 x = 1
  · obtain ⟨i,rfl⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    exact (four_short Zone.start strong_start i).trans (by norm_num [shortFour])
  have hn := mt l1_eq_zero.mp hx
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/10),
    ← show convPow (U StartingPoint.start) 4 x = ENNReal.ofReal (reduced StartingPoint.start 4 x) from
      congrFun (reduced_eq NoSquare.start_below _) _]
  apply (powers_initial (by decide : 4 ≤ 4) _).trans
  apply ENNReal.ofReal_le_ofReal
  by_cases h₅ : 5 ≤ l1 x
  · have ht : coeff 4 4 x ≤ shellCap 4 5 := by
      have hm (l : ℕ) : coeff 4 (l+1) x ≤ coeff 4 l x := by
        rw [Orbit.recursion (by decide : 3+1 ≤ 4)]
        exact sub_le_self _ (ReturnCertificate.green_pos (by decide) _ _)
      exact (hm 3).trans ((hm 2).trans ((hm 1).trans ((hm 0).trans
        (shell_loss (by decide) (by decide) (by decide) h₅))))
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg alpha_nn _)).trans
      (by norm_num [alpha,shellCap,Shell.bound,Shell.row])
  apply (mul_le_mul_of_nonneg_left (delayed_le (by decide : 1 ≤ 4)
    (by decide) 4 x (by omega)) (pow_nonneg alpha_nn 4)).trans
  rcases show l1 x = 2 ∨ l1 x = 3 ∨ l1 x = 4 by omega with ht|ht|ht <;>
    norm_num [ht,delayed,shellCap,Shell.bound,Shell.row,high,max_def,alpha]

theorem start_three_price (A : Finset Point) :
    TwoPrices StartingPoint.start A (limb StartingPoint.start 3) (zMax*shortFour 0)
      (zMax*(rowC 0 + 1/10)) := by
  apply price_open (n:=3) Zone.start (by decide) (price_three Zone.start strong_start A).same
    (fun hx => (adj_open Zone.start hx).2.2.1)
  intro x _
  apply (sum_le_sum (s:=univ) fun i _ => start_four_line (x-edge i)).trans
  rw [sum_const,nsmul_eq_mul,dir_count]
  norm_num

namespace Factors

def startOther (v : Factors) :=
  v.deleted * (zMax*rowP 0) + v.openOne * (zMax*(rowU 0+rowQ 0)) +
    (v.openTwo * (zMax*(rowQ 0+rowC 0)) + v.openThree * (zMax*(rowC 0+1/10)))

theorem start_response (A : Finset Point) {v : Factors} (hv : v.Good) :
    Response StartingPoint.start A (v.value StartingPoint.start) (v.same 0) v.startOther (v.old 0) := by
  have ht := ((price_zero Zone.start pin_start A).combine (price_one Zone.start A) hv.1 hv.2.1).combine
    ((price_two Zone.start A).combine (start_three_price A) hv.2.2.1 hv.2.2.2) zero_le_one zero_le_one
  simp only [one_mul] at ht
  have hh := response Zone.start pin_start strong_start A hv
  exact ht.previous hh.cp hh.old

end Factors
end C710.NoBLE.Directed.Spatial.Cut.Strip
