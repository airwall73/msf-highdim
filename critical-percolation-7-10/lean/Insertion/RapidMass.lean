module

public import Insertion.RapidData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Compare the first feed with a fraction of the geometric majorant. Retain the same fraction at each step. -/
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

namespace Rapid
open Factors

set_option maxRecDepth 6000 in
set_option maxHeartbeats 32000000 in
theorem first (j : Fin 6) :
    (refineStep (last j) j).within (coverRow j) (weight0 j) := by
  fin_cases j <;> norm_num [within,weight0,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem spread_table (j : Fin 6) :
    weight0 j * visitRate j (coverRow j) ≤ kTop j ∧ feeAfter j (last j) ≤ lTop j ∧
    weight0 j * feeAfter j (coverRow j) ≤ tempo j * lTop j := by
  fin_cases j <;> norm_num [weight0,kTop,lTop,visitRate,feeAfter,stepBand,bandOne,bandTwo,bandPlus,
    bigQ,bigC,bigF,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
