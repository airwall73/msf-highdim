module

public import Insertion.StripAdjacent

@[expose] public section


/-! M14–M16, lines 1558–1569. Reserve the remaining order-one
budget after the contribution with cut source zero and endpoint
inside its cluster. The directed contribution is averaged over twenty. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def coreMass (j : Fin 6) : ℝ := ![11706,11888,12073,12262,12455,12650] j / 10^6
def coreSquare (j : Fin 6) : ℝ := ![32799,35142,37687,40465,43568,47046] j / 10^6

set_option maxHeartbeats 3200000 in
theorem fit_mass (j : Fin 6) : insideMass j ≤ coreMass j := by
  fin_cases j <;> norm_num [coreMass,insideMass,loopCap,massCap,atTen,pairTen,
    d,L,alpha,Numeric.endpoint,pTwo,width]

set_option maxHeartbeats 4300000 in
theorem fit_square (j : Fin 6) : insideSquare j ≤ coreSquare j := by
  fin_cases j <;> norm_num [coreSquare,insideSquare,loopCap,atTen,weightedCap,
    atFour,atFive,weightCap,Continuation.initial,Continuation.limits,nearTwo,g,
    d,L,alpha,Shell.bound,Shell.row,Numeric.endpoint,pTwo,width]

set_option maxHeartbeats 1100000 in
theorem reserves (j : Fin 6) :
    coreMass j + 4099/10^6 ≤ Finite.lowOne j 0 ∧
    coreMass j /20 + 692/10^6 ≤ Finite.lowOne j 1 ∧
    coreSquare j + 19329/10^6 ≤ Finite.lowOne j 2 ∧
    coreSquare j /20 + 4553/10^6 ≤ Finite.lowOne j 3 := by
  fin_cases j <;> norm_num [coreMass,coreSquare,Finite.lowOne,Finite.diagramBudget,Finite.values,
    Finite.units,Finite.scale]
end C710.NoBLE.Directed.Spatial.Cut.Strip
