module

public import Insertion.CostRow

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A contracting row for the weighted transition with room to pay for all three displacement sums. -/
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

open Factors

def sBound (_j : Fin 6) : ℝ := 6000
def dBound (j : Fin 6) : ℝ := ![6252,6162,6168,6180,6186,6198] j
def cBound (j : Fin 6) : ℝ := ![2796,2580,2532,2478,2418,2352] j

theorem row_ranges (j : Fin 6) :
    (rho j:ℝ) ≤ 1/5 ∧
    sBound j ≤ 6300 ∧ dBound j ≤ 6300 ∧
    1 ≤ (sBound j) ∧ 1 ≤ dBound j ∧ 1 ≤ cBound j ∧
    0 ≤ sBound j ∧ 0 ≤ dBound j ∧ 0 ≤ cBound j ∧
    1000 ≤ sBound j ∧ 1000 ≤ dBound j ∧ 1000 ≤ cBound j ∧
    (Finite.Floor.base j:ℝ) ≤ 1 := by
  fin_cases j <;> norm_num [sBound,dBound,cBound,rho,Finite.Floor.base]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem row_contract (j : Fin 6) :
    let v := fromPrices j (sBound j) (dBound j) (cBound j)
    v.meet j + 3 ≤ (rho j:ℝ)*sBound j ∧
    v.apart j + 3 ≤ (rho j:ℝ)*dBound j ∧
    v.pastPrice j + 3 ≤ (rho j:ℝ)*cBound j := by
  fin_cases j <;> norm_num [sBound,dBound,cBound,rho,Factors.initial,advance,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem row_begin (j : Fin 6) :
    pinEnd j ≤ 1 ∧ offEnd j ≤ 1 ∧
    visitRate j (last j) ≤ 1 ∧ endFee j ≤ 1 := by
  fin_cases j <;> norm_num [pinEnd,coreSquare,offEnd,visitRate,max_def,endFee,endBand,
    bandOne,bandTwo,bigQ,bigC,bigF,avgCap,Continuation.initial,Continuation.limits,
    openCap,fullCap,pAverage,pairRise,tD,neighborPair,fSame,fAverage,nearPrice,farPrice,rho,Factors.initial,advance,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end C710.NoBLE.Directed.Spatial.Cut.Strip
