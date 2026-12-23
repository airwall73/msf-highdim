module

public import Insertion.ClearCycle
public import Insertion.ClearCheck

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Quadratic estimates for the two moments with the split by arrival site. -/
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

namespace Clear


open Factors

def incrementAt (j : Fin 6) (n : ℕ) := (n:ℝ)*(adder j/105)
def price (j : Fin 6) (n : ℕ) (a b : ℝ) := rhythm j n * (a + incrementAt j n * b)

def rateS (j : Fin 6) (n : ℕ) := price j n (baseS j) (ss j)
def rateD (j : Fin 6) (n : ℕ) := price j n (baseD j) (dd j)
def rateC (j : Fin 6) (n : ℕ) := price j n (baseC j) (cc j)

set_option maxHeartbeats 3000000 in
theorem affine (j : Fin 6) (n : ℕ) :
    let v := fine_fromPrices j (rateS j n) (rateD j n) (rateC j n)
    v.meet j = price j n ((baseline j).meet j) ((force j).meet j) ∧
    v.apart j = price j n ((baseline j).apart j) ((force j).apart j) ∧
    v.pastPrice j = price j n ((baseline j).pastPrice j) ((force j).pastPrice j) := by
  simp only [baseline,force,rateS,rateD,rateC,price,fine_fromPrices,meet,apart,pastPrice,
    commonBase,fine_splitBase]
  exact ⟨by ring,by ring,by ring⟩

theorem propagate {a b c x y : ℝ} (ha : a+c ≤ tempo j*(x + adder j/105*y))
    (hb : b ≤ tempo j*y) (n : ℕ) :
    price j n a b + rhythm j n*c ≤ price j (n+1) x y := by
  have he : 0 ≤ incrementAt j n := by
    have ht : 0 ≤ adder j := by fin_cases j <;> norm_num [adder]
    unfold incrementAt
    positivity
  unfold price
  rw [rhythm_next,show incrementAt j (n+1) = incrementAt j n + adder j/105 by
    unfold incrementAt; rw [Nat.cast_succ]; ring]
  linarith only [mul_le_mul_of_nonneg_left ha (rhythm_nn j n),
    mul_le_mul_of_nonneg_left hb (mul_nonneg (rhythm_nn j n) he)]



open Rapid (kTop lTop rootFee)
variable {A S : Finset Point} {n : ℕ} {s d c k l : ℝ}


open Finite.Down (newR newD)

def a (j : Fin 6) (n : ℕ) := baseS j + incrementAt j n * ss j
def b (j : Fin 6) (n : ℕ) := baseD j + incrementAt j n * dd j

set_option maxHeartbeats 9000000 in
theorem coefficients (j : Fin 6) (n : ℕ) :
    tempo j = (Finite.Down.speed j:ℝ)/10^7 ∧ a j n ≤ b j n ∧
    ((n:ℝ)+2)*a j n + ((n:ℝ)+3)*rootBill (b j n) (kTop j) (lTop j) ≤ Finite.Down.cost (newR j) n ∧
    ((n:ℝ)+2+1/3)*(deletedBill (b j n) (3*kTop j) (3*lTop j) + (a j n+3*kTop j)/20) ≤
      Finite.Down.cost (newD j) n := by
  have hn := Nat.cast_nonneg (α:=ℝ) n
  fin_cases j <;> norm_num [tempo,Finite.Down.speed,Strip.factor,rho,a,b,incrementAt,adder,baseS,baseD,ss,dd,
    rootBill,deletedBill,insideBill,bondBill,kTop,lTop,Finite.Down.cost,newR,newD]
  all_goals refine ⟨?_,?_,?_⟩ <;> linarith only [hn,sq_nonneg (n:ℝ)]

theorem dominate (j : Fin 6) (n : ℕ) :
    rootFee n (rateS j n) (rateD j n) (rhythm j n*kTop j) (rhythm j n*lTop j) ≤
      Finite.Down.envelope j (newR j) n ∧
    Rapid.shiftFee n (rateS j n) (rateD j n) (rhythm j n*kTop j) (rhythm j n*lTop j) ≤
      Finite.Down.envelope j (newD j) n := by
  obtain ⟨ht,hd,hr,hu⟩ := coefficients j n
  have hh : rateS j n ≤ rateD j n := mul_le_mul_of_nonneg_left hd (rhythm_nn j n)
  simp only [rootFee,Rapid.shiftFee,max_eq_right hh,Finite.Down.envelope,← ht]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hr (rhythm_nn j n))
    unfold rateS rateD price rootBill a b
    exact le_of_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (rhythm_nn j n))
  unfold rateS rateD price deletedBill insideBill bondBill a b
  exact le_of_eq (by ring)

end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
