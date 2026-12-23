module

public import Insertion.MeanFactors

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The first iterate is an upper eigenvector for
all six transitions. Both entrance bounds leave strict slack. -/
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

namespace Factors

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
theorem mass_decay (j : Fin 6) :
    ((initial j).advance j).within (initial j) (rho j) := by
  fin_cases j <;> norm_num [within,rho,initial,advance,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
theorem mass_entrance (j : Fin 6) :
    (initial j).meet j ≤ 76/100 * (Finite.Floor.base j : ℝ) ∧
    (initial j).apart j ≤ 78/100 * (Finite.Floor.base j : ℝ) := by
  fin_cases j <;> norm_num [Finite.Floor.base,initial,advance,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Factors

end C710.NoBLE.Directed.Spatial.Cut.Strip
