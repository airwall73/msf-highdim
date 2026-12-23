module

public import Insertion.ThirdCheck

@[expose] public section


/-! M17–M19, 1571–1575. The directed mass comparison at N = 4.
All six rational checks are against the lower side of the certified
matrix allowance. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

namespace Factors

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem fourth_directed_check (j : Fin 6) :
    (sequence j 3).dirPrice j ≤ 37/500*massFloor j 2 := by
  fin_cases j <;> norm_num [dirPrice,large,deletedBill,bondBill,insideBill,sequence,step,fromPrices,
    same,other,old,last,commonBase,splitBase,zMax,coreMass,rowP,rowU,rowQ,rowC,pairClean,feeU,
    feeQ,feeC,feeRise,mD,neighborPair,tripleOff,closedPrice,tripleRise,L,alpha,d,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    massFloor,decay,rho,Finite.Floor.base,wideFour,shortFour,max_def]

theorem order_four_directed (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (S : Finset Point) :
    (∑ y ∈ S, |((actual h.sub 4).directed firstDir).fn y| * 1) ≤ rate j 2 1 := by
  have hb := (physical_masses h hw hr 2 S).2
  exact hb.trans ((fourth_directed_check j).trans (Finite.Floor.allowance j 2).2.1)

end Factors
end C710.NoBLE.Directed.Spatial.Cut.Strip
