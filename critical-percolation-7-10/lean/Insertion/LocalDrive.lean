module

public import Insertion.LocalCycle

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Insert a charge at the current mass scale and verify the affine price update. -/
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

namespace Local
open Factors
variable {A S : Finset Point} {n : ℕ}

theorem by_order (j : Fin 6) (n : ℕ) :
    nearRate j n ≤ rhythm j n * kTop j ∧ farRate j n ≤ rhythm j n * lTop j := by
  obtain ⟨ha,hb,hc⟩ := spread_table j
  refine ⟨mul_le_mul_of_nonneg_left ha (rhythm_nn j n),?_⟩
  cases n with
  | zero => simpa [farRate,rhythm] using hb
  | succ n =>
    rw [farRate,rhythm_next,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (rhythm_nn j n)

theorem by_scale (j : Fin 6) (r w : Point) (k l t : ℝ) :
    bound j r w (t*k) (t*l) = t*bound j r w k l := by
  unfold bound oldPrice total
  ring

theorem by_mass (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) :
    Charges p A (massAtEnd p A S (n+1)) (rhythm j n * diag j (kTop j) (lTop j))
      (rhythm j n * away j (kTop j) (lTop j)) (rhythm j n * away j (kTop j) (lTop j)) := by
  apply visits (k:=rhythm j n*kTop j) (l:=rhythm j n*lTop j) h hr ha _ (by_scale _ _ _ _ _ _).le
    (by_scale _ _ _ _ _ _).le
  intro D E
  obtain ⟨q⟩ := fine_spread h hw hr D E n
  obtain ⟨hk,hl⟩ := by_order j n
  exact ⟨⟨q.slope,q.pos,fun x => (q.ceiling x).trans hk,fun V x => (q.along V x).trans hl,q.any⟩⟩

def incrementAt (j : Fin 6) (n : ℕ) := (n:ℝ)*(adder j/105)
def price (j : Fin 6) (n : ℕ) (a b : ℝ) := rhythm j n * (a + incrementAt j n * b)

def rateS (j : Fin 6) (n : ℕ) := price j n (originS j) (ss j)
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

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
