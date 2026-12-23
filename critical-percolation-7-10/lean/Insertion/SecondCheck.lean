module

public import Insertion.SecondFront

@[expose] public section


/-! M17–M19, 1571–1575. The two mass comparisons at N = 2.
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
set_option maxHeartbeats 12000000 in
theorem second_checks (j : Fin 6) :
    (sequence j 1).rootPrice j ≤ (Finite.Floor.base j:ℝ) ∧
    (sequence j 1).dirPrice j ≤ 37/500*(Finite.Floor.base j:ℝ) := by
  fin_cases j <;> norm_num [rootPrice,dirPrice,large,rootBill,deletedBill,bondBill,insideBill,sequence,step,fromPrices,
    same,other,old,last,commonBase,splitBase,zMax,coreMass,rowP,rowU,rowQ,rowC,pairClean,feeU,
    feeQ,feeC,feeRise,mD,neighborPair,tripleOff,closedPrice,tripleRise,L,alpha,d,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    Finite.Floor.base,wideFour,shortFour,max_def]

theorem order_two (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (S : Finset Point) :
    (∑ y ∈ S, |(actual h.sub 2).xi.fn y| * 1) ≤ rate j 0 0 ∧
    (∑ y ∈ S, |((actual h.sub 2).directed firstDir).fn y| * 1) ≤ rate j 0 1 := by
  obtain ⟨ha,hb⟩ := physical_masses h hw hr 0 S
  obtain ⟨hc,hd⟩ := second_checks j
  obtain ⟨he,hf,_⟩ := Finite.Floor.allowance j 0
  simp only [massFloor,decay,pow_zero,mul_one] at he hf
  exact ⟨ha.trans (hc.trans he),hb.trans (hd.trans hf)⟩

end Factors
end C710.NoBLE.Directed.Spatial.Cut.Strip
