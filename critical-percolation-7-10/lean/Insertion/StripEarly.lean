module

public import Insertion.StripRatio

@[expose] public section


/-! M17–M19 (1571–1575). Check the two shortest matrix orders
separately with their actual parities. -/
noncomputable section
namespace C710.NoBLE.Finite.Extra
open Finset
open scoped NNReal
variable {m : Inputs} {n : ℕ}

set_option maxHeartbeats 2800000 in
theorem early (j : Fin 6) :
    7 * ((atOrder (inputs j) 0 2:ℝ) + 6 * (atOrder (inputs j) 0 0:ℝ)) ≤
      6 * (199/10) * (atOrder (inputs j) 0 3:ℝ) := by
  fin_cases j <;> norm_num [atOrder,exactTerm,inputs,m0,m1,m2,m3,m4,m5,exactState,step,start,vm,mv,dot,vector,units,scale,
    Fin.sum_univ_three,tr,Vec.atFin,Mat.atFin]

set_option maxHeartbeats 5500000 in
theorem second (j : Fin 6) :
    10 * ((atOrder (inputs j) 1 2:ℝ) + 9 * (atOrder (inputs j) 1 0:ℝ)) ≤
      9 * (199/10) * (atOrder (inputs j) 1 3:ℝ) := by
  fin_cases j <;> norm_num [atOrder,exactTerm,inputs,m0,m1,m2,m3,m4,m5,exactState,step,start,vm,mv,dot,vector,units,scale,
    Fin.sum_univ_three,tr,Vec.atFin,Mat.atFin]
end C710.NoBLE.Finite.Extra
