module

public import Insertion.MatrixAllowance

@[expose] public section


/-! M17–M19, lines 1571–1575. Uniform positive mass prices across the six certified boxes. -/
noncomputable section
namespace C710.NoBLE.Finite
open Finset
open scoped NNReal

def inputs : Fin 6 → Inputs := ![m0,m1,m2,m3,m4,m5]
def totals : Fin 6 → Five × Five := ![t0,t1,t2,t3,t4,t5]

theorem computed_box (j : Fin 6) (i : Fin 5) :
    Computed (matrixRate (inputs j) i) (matrixTotal (totals j) i) := by
  obtain ⟨a,b,c,d,e,f⟩ := test_all
  obtain ⟨u,v,w,x,y,z⟩ := all_boxes
  fin_cases j
  · exact matrix_computed a u i
  · exact matrix_computed b v i
  · exact matrix_computed c w i
  · exact matrix_computed d x i
  · exact matrix_computed e y i
  · exact matrix_computed f z i

set_option maxHeartbeats 600000 in
theorem uniform_prices (j : Fin 6) :
    matrixTotal (totals j) 0 ≤ 1/400 ∧ matrixTotal (totals j) 1 ≤ 1/5000 := by
  fin_cases j <;>
    norm_num [matrixTotal,totals,values,units,scale,t0,t1,t2,t3,t4,t5,envelope]

theorem root_price (j : Fin 6) :
    Computed (matrixRate (inputs j) 0) (1/400) :=
  (computed_box j 0).raise (uniform_prices j).1

theorem branch_price (j : Fin 6) :
    Computed (matrixRate (inputs j) 1) (1/5000) :=
  (computed_box j 1).raise (uniform_prices j).2

end C710.NoBLE.Finite
