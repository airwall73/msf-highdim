module

public import Insertion.StripGrowth
public import Insertion.StripRatioBox

@[expose] public section


/-! M17–M19, lines 1571–1575. Test the two possible transitions
and the two terminal parities before the induction. -/
noncomputable section
namespace C710.NoBLE.Finite.Extra
open Finset
open scoped NNReal
variable {m : Inputs} {n : ℕ}

set_option maxHeartbeats 2800000 in
theorem improved (j : Fin 6) : improves (inputs j) := by
  constructor <;> intro i k <;> apply NNReal.coe_le_coe.mp <;>
    fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [entry,inputs,m0,m1,m2,m3,m4,m5,vector,units,scale,Vec.atFin,Mat.atFin]

set_option maxHeartbeats 4000000 in
theorem terminal (j : Fin 6) :
    pays (inputs j) (inputs j).C1 (inputs j).H3 ∧
    pays (inputs j) (inputs j).C2 (inputs j).H2 := by
  constructor <;> intro i <;> apply NNReal.coe_le_coe.mp <;> fin_cases j <;> fin_cases i <;>
    norm_num [Y,W,inputs,m0,m1,m2,m3,m4,m5,mv,dot,vector,units,scale,
      Fin.sum_univ_three,Vec.atFin,Mat.atFin]
end C710.NoBLE.Finite.Extra
