module

public import Insertion.SecondAverage

@[expose] public section


/-! M17–M19 (1529–1533, 1571–1575). The three averaged
increases use the shifted orbit prices. -/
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

def feeU (j : Fin 6) := feeRise j 0 (38837/10^6)
def feeQ (j : Fin 6) := feeRise j 1 (43007/10^6)
def feeC (j : Fin 6) := feeRise j 2 (144875/10^6)
def rowU (j : Fin 6) := 681/100000 + feeU j
def rowQ (j : Fin 6) := 1177/100000 + feeQ j
def rowC (j : Fin 6) := 1877/100000 + feeC j
def rowP (j : Fin 6) := 13595/1000000 + feeU j + feeQ j

theorem adj_open (h : Zone p j) {x : Point} (hx : x ≠ 0) :
    adj (lineN p 1) x ≤ 20 * rowU j ∧ adj (lineN p 2) x ≤ 20 * rowQ j ∧
    adj (lineN p 3) x ≤ 20 * rowC j ∧
    adj (lineN p 1) x + adj (lineN p 2) x ≤
      20*rowP j + (if l1 x = 1 then 19*(19/10*pTwo^2) else 0) := by
  have h₁ : adj (lineN p 1) x ≤ 20*(offGreen 1 x + feeU j) :=
    adj_green h (n:=0) (by decide) (by norm_num) ((c221 hx).trans (by norm_num [Finite.val]))
  have h₂ : adj (lineN p 2) x ≤ 20*(offGreen 2 x + feeQ j) :=
    adj_green h (n:=1) (by decide) (by norm_num) ((c331 hx).trans (by norm_num [Finite.val]))
  have h₃ : adj (lineN p 3) x ≤ 20*(offGreen 3 x + feeC j) :=
    adj_green h (n:=2) (by decide) (by norm_num) ((c441 hx).trans (by norm_num [Finite.val]))
  have hn := mt l1_eq_zero.mp hx
  unfold rowU rowQ rowC rowP
  by_cases he : l1 x = 1
  · obtain ⟨i,hi⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    have ht := near_green i
    rw [hi] at ht
    rw [ite_eq_left he]
    unfold pTwo
    obtain ⟨a,b,c⟩ := ht
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,a,b,c]
  obtain ⟨a,b,c⟩ := outer_green (x:=x) (by omega)
  rw [ite_eq_right he]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,a,b,c]

end C710.NoBLE.Directed.Spatial.Cut.Strip
