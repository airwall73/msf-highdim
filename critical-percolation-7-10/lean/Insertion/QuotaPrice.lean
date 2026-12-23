module

public import Insertion.QuotaFront

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Both entrance comparisons hold at the proposed visit bounds for every order. -/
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

theorem quota_nn (j : Fin 6) (n : ℕ) : 0 ≤ quota j n := by
  have hp := decay_nn j n
  unfold quota principal increment
  positivity

theorem priced_front (j : Fin 6) (n : ℕ) :
    ((n:ℝ)+3) * rootEstimate (quota j n) (quota j n*(106/100)) (closePrice j (n+1))
      (gapPrice j (n+1)) ≤ rate j n 2 ∧
    ((n:ℝ)+3) * directedEstimate (quota j n) (quota j n*(106/100)) (closePrice j (n+1))
      (gapPrice j (n+1)) (massFloor j n) ≤ rate j n 3 := by
  have hm : quota j n ≤ quota j n*(106/100) := by linarith only [quota_nn j n]
  obtain ⟨ha,hb⟩ := price_depth j n
  obtain ⟨hc,hd⟩ := front_rates j n
  simp only [rootEstimate,directedEstimate,max_eq_right hm]
  constructor
  · apply le_trans _ hc
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold quota frontR frontA rootBill
    linarith only [ha,hb]
  apply le_trans _ hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold quota frontD frontA deletedBill insideBill bondBill massFloor
  linarith only [ha,hb]

end C710.NoBLE.Directed.Spatial.Cut.Strip
