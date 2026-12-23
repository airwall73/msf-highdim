module

public import Insertion.SpanLoop

@[expose] public section


/-! M15–M16 (1569). Exact comparison of the remaining
contributions with the reserves for the two physical moments. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def returnRate (j : Fin 6) (m : ℝ) := m * onBase j + (2*tD j + m/2)*onMove j
def initialRate (j : Fin 6) := Finite.lowZero j 0 * offBase j +
  (tD j + Finite.lowZero j 0)/2 * offMove j
def rootTraceRate (j : Fin 6) :=
  returnRate j (Finite.lowZero j 0) + initialRate j + loopRate j

def bondTraceRate (j : Fin 6) := 19/20 * coreSquare j + 42/10000*(3*fullCap j+18/100)
def shiftedRate (j : Fin 6) (m t : ℝ) :=
  m * (mD j * offBase j + (tD j+mD j) * offMove j) + 2*t*mD j*offMove j
def coincidentRate (j : Fin 6) :=
  9/100 * offBase j + (2*fullCap j + 9/100)*offMove j
def branchTraceRate (j : Fin 6) :=
  42/10000 * (returnRate j (mD j) + initialRate j +
    shiftedRate j 1 1 + loopRate j + coincidentRate j) +
  shiftedRate j (13/1000) (bondTraceRate j)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6400000 in
theorem root_trace_arithmetic (j : Fin 6) : rootTraceRate j ≤ freeRoot j := by
  fin_cases j <;> norm_num [rootTraceRate,returnRate,initialRate,loopRate,onBase,onMove,
    offBase,offMove,baseRate,moveRate,gapRate,pAverage,fAverage,fSame,mD,tD,avgCap,
    Continuation.initial,Continuation.limits,fullCap,openCap,freeRoot,remaining,sharpCost,
    sharpFactor,spread,coreMass,coreSquare,nearPrice,neighborPair,farPrice,pairRise,closedPrice,
    tripleRise,L,alpha,d,Numeric.endpoint,pTwo,width,Finite.lowOne,Finite.lowZero,
    Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6400000 in
theorem branch_trace_arithmetic (j : Fin 6) : branchTraceRate j ≤ freeDir j := by
  fin_cases j <;> norm_num [branchTraceRate,bondTraceRate,shiftedRate,coincidentRate,
    returnRate,initialRate,loopRate,onBase,onMove,
    offBase,offMove,baseRate,moveRate,gapRate,pAverage,fAverage,fSame,mD,tD,avgCap,
    Continuation.initial,Continuation.limits,fullCap,openCap,freeDir,remaining,sharpCost,
    sharpFactor,spread,coreMass,coreSquare,nearPrice,neighborPair,farPrice,pairRise,closedPrice,
    tripleRise,L,alpha,d,Numeric.endpoint,pTwo,width,Finite.lowOne,Finite.lowZero,
    Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]

end C710.NoBLE.Directed.Spatial.Cut.Strip
