module

public import Insertion.StripShift

@[expose] public section


/-! M17–M19 (1571–1575). Lower bounds on the four certified
allowances at each individual order. Two rational row vectors
are propagated on the lower side of both parity recurrences. -/
noncomputable section
namespace C710.NoBLE.Finite.Floor
open Finset Extra
open scoped NNReal
variable {m : Inputs} {j : Fin 6}

def rho (j : Fin 6) : ℝ≥0 := ![757,817,855,897,945,1001] j / 10000
def base (j : Fin 6) : ℝ≥0 := ![1447301,1539609,1630293,1732673,1851796,1990630] j / 10^9
def mark (j : Fin 6) : ℝ≥0 := ![5794204,6287059,6881690,7560829,8366674,9308405] j / 10^9

def major (j : Fin 6) (i : Fin 3) : ℝ≥0 :=
  ![![17358447006,14957165311,43258634250],
    ![17910852811,14871314801,45366897301],
    ![18110025429,14985986114,47550452176],
    ![18342706405,15118063367,49966283403],
    ![18630118146,15273000970,52718544911],
    ![18908136788,15422736239,55903128271]] j i / 10^12

def insertRow (j : Fin 6) (i : Fin 3) : ℝ≥0 :=
  ![![5192828857,5167103580,14132677916],
    ![5609130218,5602355060,15458941570],
    ![6100264516,6093708913,17326025037],
    ![6654601197,6648438707,19504683523],
    ![7303906732,7298393778,22149511956],
    ![8052667237,8048180716,25250087551]] j i / 10^12

def lowerRows (m : Inputs) (j : Fin 6) : Prop :=
  major j ≤ (exactState m 1).p ∧ insertRow j ≤ (exactState m 1).w ∧
  multiple (rho j) (major j) ≤ vm (major j) m.B ∧
  multiple (rho j) (insertRow j) ≤ vm (insertRow j) m.D ∧
  multiple (rho j) (insertRow j) ≤ vm (major j) m.C1 ∧
  multiple (rho j) (insertRow j) ≤ vm (major j) m.C2

def rightEnd (m : Inputs) (j : Fin 6) : Prop :=
  base j ≤ dot (major j) (Y m) ∧
  mark j ≤ dot (insertRow j) (vector m.E) ∧
  mark j ≤ dot (major j) (Extra.W m m.H2) ∧ mark j ≤ dot (major j) (Extra.W m m.H3)

set_option maxHeartbeats 9800000 in
theorem lower (j : Fin 6) : lowerRows (inputs j) j := by
  unfold lowerRows
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro i <;> apply NNReal.coe_le_coe.mp <;>
    fin_cases j <;> fin_cases i <;>
    norm_num [multiple,rho,major,insertRow,inputs,m0,m1,m2,m3,m4,m5,exactState,step,
      start,vm,mv,dot,vector,units,scale,Fin.sum_univ_three,tr,Vec.atFin,Mat.atFin]

set_option maxHeartbeats 4800000 in
theorem right (j : Fin 6) : rightEnd (inputs j) j := by
  unfold rightEnd
  refine ⟨?_,?_,?_,?_⟩ <;> apply NNReal.coe_le_coe.mp <;> fin_cases j <;>
    norm_num [base,mark,major,insertRow,inputs,m0,m1,m2,m3,m4,m5,
      Extra.W,Y,mv,dot,vector,units,scale,Fin.sum_univ_three,Vec.atFin,Mat.atFin]

end C710.NoBLE.Finite.Floor
