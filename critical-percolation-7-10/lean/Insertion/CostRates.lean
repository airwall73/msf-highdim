module

public import Insertion.CostRow

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Uniform rational bounds for the unweighted visit and translated gap rates. -/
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
theorem gap_price_one (j : Fin 6) :
    feeAfter j (last j) ≤ 12/1000 ∧
    visitRate j (Factors.initial j) ≤ 2/1000 := by
  unfold Factors.initial Factors.advance
  fin_cases j <;> norm_num [feeAfter,visitRate,max_def,stepBand,bandOne,bandTwo,bandPlus,
    bigQ,bigC,bigF,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem gap_price_two (j : Fin 6) :
    feeAfter j (Factors.initial j) ≤ (rho j:ℝ)*(12/1000) := by
  unfold Factors.initial Factors.advance
  fin_cases j <;> norm_num [feeAfter,stepBand,bandOne,bandTwo,bandPlus,bigQ,bigC,bigF,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end C710.NoBLE.Directed.Spatial.Cut.Strip
