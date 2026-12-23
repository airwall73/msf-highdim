module

public import Insertion.FineFeed

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Rowwise contraction certificates for the three weighted visit prices. -/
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

def factor (j : Fin 6) : ℝ := ![955,945,935,924,914,903] j / 1000
def tempo (j : Fin 6) := factor j * (rho j:ℝ)
def ss (_j : Fin 6) : ℝ := 105
def dd (j : Fin 6) : ℝ := 105 * ![10414,10313,10327,10342,10360,10380] j / 10000
def cc (j : Fin 6) : ℝ := 105 * ![4715,4428,4344,4256,4158,4050] j / 10000
def force (j : Fin 6) := fine_fromPrices j (ss j) (dd j) (cc j)
def coverRow (j : Fin 6) := fine_fromPrices j (ss j*(16/105000)) (dd j*(16/105000))
  (cc j*(16/105000))

def refineStep (v : Factors) (j : Fin 6) : Factors :=
  fine_fromPrices j (v.meet j) (v.apart j) (v.pastPrice j)

theorem fine_ranges (j : Fin 6) :
    0 ≤ tempo j ∧ tempo j ≤ 1/10 ∧
    40 ≤ ss j ∧ 40 ≤ dd j ∧ 40 ≤ cc j ∧ ss j ≤ 105 ∧ dd j ≤ 110 ∧
    3 ≤ tempo j*ss j ∧ 3 ≤ tempo j*dd j ∧ 3 ≤ tempo j*cc j := by
  fin_cases j <;> norm_num [tempo,factor,rho,ss,dd,cc]

def rhythm (j : Fin 6) (n : ℕ) := tempo j ^ n

theorem rhythm_nn (j : Fin 6) (n : ℕ) : 0 ≤ rhythm j n :=
  pow_nonneg (fine_ranges j).1 n

theorem rhythm_next (j : Fin 6) (n : ℕ) : rhythm j (n+1) = rhythm j n * tempo j :=
  pow_succ _ _

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem fine_contract (j : Fin 6) :
    (force j).meet j ≤ tempo j*ss j ∧
    (force j).apart j ≤ tempo j*dd j ∧
    (force j).pastPrice j ≤ tempo j*cc j := by
  fin_cases j <;> norm_num [force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem fine_start (j : Fin 6) :
    chargeRate (closePrice j 0) (gapPrice j 0) ≤ 25 := by
  fin_cases j <;> norm_num [chargeRate,loose,closePrice,gapPrice,visitRate,max_def,endFee,endBand,bandOne,bandTwo,bigQ,bigC,bigF,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end C710.NoBLE.Directed.Spatial.Cut.Strip
