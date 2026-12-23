module

public import Insertion.ChainBody
public import Insertion.SecondOff

@[expose] public section


/-! M17–M19 (1159–1205, 1571–1575). Collect a repeated
insertion in four elementary rows, with three scalar prices. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

structure Factors where
  deleted : ℝ
  openOne : ℝ
  openTwo : ℝ
  openThree : ℝ

namespace Factors

def Good (v : Factors) :=
  0 ≤ v.deleted ∧ 0 ≤ v.openOne ∧ 0 ≤ v.openTwo ∧ 0 ≤ v.openThree

def value (v : Factors) (p : unitInterval) : Feed :=
  combineRows (combineRows (limb p 0) (limb p 1) v.deleted v.openOne)
    (combineRows (limb p 2) (limb p 3) v.openTwo v.openThree) 1 1

def same (v : Factors) (j : Fin 6) :=
  v.deleted * coreMass j + v.openOne * (zMax*neighborPair j) +
    (v.openTwo * (zMax*pairClean j) + v.openThree * (zMax*shortFour j))

def other (v : Factors) (j : Fin 6) :=
  v.deleted * (zMax*rowP j) + v.openOne * (zMax*(rowU j+rowQ j)) +
    (v.openTwo * (zMax*(rowQ j+rowC j)) + v.openThree * (zMax*(rowC j+wideFour j)))

def old (v : Factors) (j : Fin 6) :=
  v.deleted * (zMax*rowU j) + v.openOne * (zMax*rowU j) +
    (v.openTwo * (zMax*rowQ j) + v.openThree * (zMax*rowC j))

def fromPrices (j : Fin 6) (s d c : ℝ) : Factors :=
  ⟨commonBase j s d c,splitBase j s d c,splitBase j s d c + (mD j+15/1000)*d,3/100*d⟩

def step (v : Factors) (j : Fin 6) := fromPrices j (v.same j) (v.other j) (v.old j)
def last (j : Fin 6) : Factors := ⟨mD j,15/1000,15/1000,0⟩

theorem last_good (j : Fin 6) : (last j).Good :=
  ⟨mD_nn j,by norm_num [last],by norm_num [last],le_rfl⟩

theorem prices_value (p : unitInterval) (j : Fin 6) (s d c : ℝ) :
    (fromPrices j s d c).value p = paid p j s d c := by
  funext i r a
  simp only [fromPrices,value,combineRows,limb,paid,reduce_one,ite_true,ite_eq_right
    (by decide : (1:ℕ) ≠ 0),ite_eq_right (by decide : (2:ℕ) ≠ 0),
    ite_eq_right (by decide : (3:ℕ) ≠ 0)]
  split
  · ring
  rw [limb_flip p 2 (next i r) a,limb_flip p 3 (next i r) a,← neg_sub a (next i r),puncture_neg]
  ring

theorem last_value (p : unitInterval) (j : Fin 6) :
    (last j).value p = massEnd p j := by
  funext i r a
  norm_num [last,value,combineRows,limb,massEnd,reduce_one]
  split
  · ring
  rw [limb_flip p 2 (next i r) a,← neg_sub a (next i r),puncture_neg]
  ring

theorem two (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) {v : Factors} (hv : v.Good) :
    TwoPrices p A (v.value p) (v.same j) (v.other j) := by
  have ht := ((price_zero h hw A).combine (price_one h A) hv.1 hv.2.1).combine
    ((price_two h A).combine (price_three h hr A) hv.2.2.1 hv.2.2.2) zero_le_one zero_le_one
  simp only [one_mul] at ht
  exact ht

end Factors
end C710.NoBLE.Directed.Spatial.Cut.Strip
