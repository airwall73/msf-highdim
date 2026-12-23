module

public import Insertion.CostLower

@[expose] public section


/-! M17–M19, lines 1529–1533, 1571–1575. Preserve the two different injections into the moment row. Put the excess from a pair of steps into a common vector that grows faster than the mass. -/
noncomputable section
namespace C710.NoBLE.Finite.Floor.Reserve
open Finset Extra
open scoped NNReal
variable {m : Inputs} {j : Fin 6}

def carryRow (j : Fin 6) (i : Fin 3) : ℝ≥0 :=
  ![![9054435,8457692,21885275],
    ![9037349,8206641,21609951],
    ![8993944,8124199,21948210],
    ![8947324,8034449,22278988],
    ![8896369,7931821,22599903],
    ![8840448,7816337,22897374]] j i / 10^7

def oddRow (j : Fin 6) (i : Fin 3) : ℝ≥0 :=
  ![![7912947,7989162,14488052],
    ![9176182,9331982,16304943],
    ![10102795,10286539,18299175],
    ![11175296,11394025,20628648],
    ![12481463,12747504,23462144],
    ![14038737,14369156,26866656]] j i / 10^9

def growth (j : Fin 6) : ℝ≥0 := 1 + ![4270,3586,3757,3960,4219,4435] j / 10^5

def influx (j : Fin 6) : ℝ≥0 := ![7902,9100,10069,11203,12597,14275] j / 10^6

def tests (m : Inputs) (j : Fin 6) :=
  multiple (rho j * growth j) (carryRow j) ≤ vm (carryRow j) m.D ∧
  multiple (rho j) (oddRow j) + multiple (rho j * influx j) (carryRow j) ≤
    vm (insertRow j) m.D + vm (major j) m.C2 ∧
  multiple (rho j * influx j) (carryRow j) ≤ vm (oddRow j) m.D ∧
  1 ≤ dot (carryRow j) (vector m.E) ∧ mark j ≤ dot (oddRow j) (vector m.E)

set_option maxHeartbeats 18000000 in
theorem table (j : Fin 6) : tests (inputs j) j := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try intro i
  all_goals apply NNReal.coe_le_coe.mp
  all_goals fin_cases j
  all_goals try fin_cases i
  all_goals norm_num [Pi.add_apply,multiple,rho,major,insertRow,mark,carryRow,oddRow,growth,influx,
      inputs,m0,m1,m2,m3,m4,m5,vm,mv,dot,vector,units,scale,Fin.sum_univ_three,tr,Vec.atFin,Mat.atFin]

end C710.NoBLE.Finite.Floor.Reserve
