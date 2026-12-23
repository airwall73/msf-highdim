module

public import Insertion.FineRate

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A common four-component vector controls every unweighted step and its translated convolution. -/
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

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem cover_first (j : Fin 6) :
    (refineStep (last j) j).within (coverRow j) 1 ∧ (coverRow j).Good := by
  fin_cases j <;> norm_num [within,Good,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem cover_again (j : Fin 6) :
    (refineStep (coverRow j) j).within (coverRow j) (tempo j) := by
  fin_cases j <;> norm_num [within,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem cover_fee (j : Fin 6) :
    visitRate j (coverRow j) ≤ 2/1000 ∧ feeAfter j (coverRow j) ≤ tempo j*(12/1000) := by
  fin_cases j <;> norm_num [visitRate,max_def,feeAfter,stepBand,bandOne,bandTwo,bandPlus,bigQ,bigC,bigF,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end C710.NoBLE.Directed.Spatial.Cut.Strip
