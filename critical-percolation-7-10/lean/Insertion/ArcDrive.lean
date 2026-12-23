module

public import Insertion.ArcCycle

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Propagate a constant vector and a linear increment at the common spectral rate. -/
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

namespace Arc
open Factors

def incrementAt (j : Fin 6) (n : ℕ) := (n:ℝ)*(adder j/105)
def price (j : Fin 6) (n : ℕ) (a b : ℝ) := rhythm j n * (a + incrementAt j n * b)

def rateS (j : Fin 6) (n : ℕ) := price j n (s0 j) (ss j)
def rateD (j : Fin 6) (n : ℕ) := price j n (originD j) (dd j)
def rateC (j : Fin 6) (n : ℕ) := price j n (originC j) (cc j)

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

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
