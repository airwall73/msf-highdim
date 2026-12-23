module

public import Insertion.BoundArrival

@[expose] public section


/-! M14 (1558–1569). Two uniform prices over all six parameter
boxes, distinguishing attachment at the source. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def sameFee : ℝ := 30/1000
def otherFee : ℝ := 252/10000
def fee (u z : Point) := if z = u then sameFee else otherFee

theorem global_prices (j : Fin 6) : Finite.lowZero j 0 ≤ 9/1000 ∧
    Gate.detourPrice j ≤ 42/10000 ∧ coreMass j ≤ 12650/10^6 := by
  fin_cases j <;> norm_num [Finite.lowZero,Gate.detourPrice,coreMass,Finite.diagramBudget,
    Finite.values,Finite.units,Finite.scale]

set_option maxHeartbeats 1800000 in
theorem same_budget (j : Fin 6) :
    1064/1000 * (neighborPair j * (1+Finite.lowZero j 0) +
      (neighborPair j+nearPrice j)*(15/1000)) ≤ sameFee := by
  fin_cases j <;> norm_num [neighborPair,nearPrice,tripleRise,L,alpha,d,Numeric.endpoint,pTwo,
    width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,sameFee]

set_option maxHeartbeats 1800000 in
theorem other_budget (j : Fin 6) :
    1064/1000 * ((181/10000 + pairRise j) * (1+Finite.lowZero j 0) +
      (2*(181/10000 + pairRise j)+farPrice j)*(15/1000)) ≤ otherFee := by
  fin_cases j <;> norm_num [pairRise,farPrice,tripleRise,L,alpha,d,Numeric.endpoint,pTwo,
    width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,otherFee]

theorem arrive_nn (p : unitInterval) (A s : Finset Point) (B : Config) (u z : Point) (i : Dir) :
    0 ≤ arrive p A (ends p s) B u z i := by
  refine sum_nonneg fun b _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (res_nn _ _ _ _) (ends_nn _ _ _ _ _)

theorem terminal_budget (h : Zone p j) (A s : Finset Point) (B : Config) (u z : Point) :
    (p:ℝ) * ∑ i, arrive p A (ends p s) B u z i ≤ fee u z := by
  apply (mul_le_mul_of_nonneg_right h.rate
    (sum_nonneg fun i _ => arrive_nn p A s B u z i)).trans
  rw [fee]
  split
  · subst z
    have ht := sum_le_sum (s:=univ) (fun i _ => arrive_same h A s B u i)
    rw [sum_const,nsmul_eq_mul,dir_count] at ht
    apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 532/10000)).trans
    rw [← mul_assoc,show (532:ℝ)/10000 * (20:ℕ) = 1064/1000 by norm_num]
    exact same_budget j
  rename_i hz
  have ht := sum_le_sum (s:=univ) (fun i _ => arrive_other h A s B u z i)
  have hu := pair_average h (sub_ne_zero.mpr (Ne.symm hz))
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,dir_count,
    show ∀ i, next i u-z=u-z-edge i from fun i => by rw [next]; abel] at ht
  unfold adj at hu
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 532/10000)).trans
  have hv := mul_le_mul_of_nonneg_right hu (add_nonneg zero_le_one (mass_nn j))
  push_cast
  linarith only [hu,hv,other_budget j]

end C710.NoBLE.Directed.Spatial.Cut.Strip
