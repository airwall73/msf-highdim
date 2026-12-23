module

public import Insertion.SecondCheck

@[expose] public section


/-! M17–M19, 1571–1575. The two mass comparisons at N = 3.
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
set_option maxHeartbeats 20000000 in
theorem third_checks (j : Fin 6) :
    (sequence j 2).rootPrice j ≤ massFloor j 1 ∧
    (sequence j 2).dirPrice j ≤ 37/500*massFloor j 1 := by
  fin_cases j <;> norm_num [rootPrice,dirPrice,large,rootBill,deletedBill,bondBill,insideBill,sequence,step,fromPrices,
    same,other,old,last,commonBase,splitBase,zMax,coreMass,rowP,rowU,rowQ,rowC,pairClean,feeU,
    feeQ,feeC,feeRise,mD,neighborPair,tripleOff,closedPrice,tripleRise,L,alpha,d,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    massFloor,decay,rho,Finite.Floor.base,wideFour,shortFour,max_def]

theorem order_three (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (S : Finset Point) :
    (∑ y ∈ S, |(actual h.sub 3).xi.fn y| * 1) ≤ rate j 1 0 ∧
    (∑ y ∈ S, |((actual h.sub 3).directed firstDir).fn y| * 1) ≤ rate j 1 1 := by
  obtain ⟨ha,hb⟩ := physical_masses h hw hr 1 S
  obtain ⟨hc,hd⟩ := third_checks j
  obtain ⟨he,hf,_⟩ := Finite.Floor.allowance j 1
  exact ⟨ha.trans (hc.trans he),hb.trans (hd.trans hf)⟩

end Factors
end C710.NoBLE.Directed.Spatial.Cut.Strip
