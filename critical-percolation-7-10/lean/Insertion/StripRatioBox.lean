module

public import Insertion.StripRatio

@[expose] public section


/-! M17–M19, lines 1571–1575. Initial ratios on the six boxes. -/
noncomputable section
namespace C710.NoBLE.Finite.Extra
open Finset
open scoped NNReal
variable {m : Inputs} {n : ℕ}

set_option maxHeartbeats 4200000 in
theorem boxes (j : Fin 6) : ratio (exactState (inputs j) 1) ∧
    multiple 29 (exactState (inputs j) 1).p ≤ multiple 100 (exactState (inputs j) 1).w := by
  unfold ratio
  refine ⟨⟨?_,?_⟩,?_⟩ <;> intro i <;> apply NNReal.coe_le_coe.mp <;> fin_cases j <;> fin_cases i <;>
    norm_num [multiple,inputs,m0,m1,m2,m3,m4,m5,exactState,step,start,vm,mv,dot,vector,units,scale,
    Fin.sum_univ_three,tr,Vec.atFin,Mat.atFin]

theorem costs (j : Fin 6) (n : ℕ) :
    37 * (atOrder (inputs j) n 0:ℝ) ≤ 500 * (atOrder (inputs j) n 1:ℝ) ∧
    37 * ((n:ℝ)+3) * (atOrder (inputs j) n 2:ℝ) ≤
      500 * ((n:ℝ)+4) * (atOrder (inputs j) n 3:ℝ) :=
  compare (ratio_all (boxes j).1 n)
end C710.NoBLE.Finite.Extra
