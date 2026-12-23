module

public import Insertion.CostBill

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). An absolute constant for the sum of marked diagrams in relative coordinates. -/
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

variable {A : Finset Point} {H : Feed} {k l : ℝ} (q : SpreadCost p A H k l)

def loose (k l : ℝ) := 132*k+156*(k+l)

theorem fullCostRow_total (h : Zone p j) {w x g : Point} (hg : g = w ∨ R (x-g) ≤ 1)
    (D B C V : Finset Point) :
    ∑ a ∈ D, ∑ b ∈ B, ∑ c ∈ C, fullCostRow q w x g a b c V ≤ loose k l := by
  let F := fun b c => k*(T p b*bandCell p (x-w) b c 0 0)
  let G := fun b c v => axial p (x-w) b c v * q.slope (c-v) + central p k (x-w) b c v +
      joinArm q (x-w) b c v id (fun _ => 0) + joinArm q (x-w) b c v (fun _ => 0) id
  have ht (b c) : ∑ a ∈ D, fullCostRow q w x g a b c V ≤ F b c + ∑ v ∈ V, G b c v := by
    rw [show (∑ a ∈ D, fullCostRow q w x g a b c V) =
      (∑ a ∈ D, stay p k w x g a b c) + ∑ v ∈ V, ∑ a ∈ D, passMark q w x g a b c v by
        unfold fullCostRow; rw [sum_add_distrib,sum_comm (s:=V)]]
    exact add_le_add (stay_total h q.k0 hg D b c) (sum_le_sum fun v _ => pass_total q h hg D b c v)
  rw [sum_comm]
  apply le_trans (b:=∑ b ∈ B, ∑ c ∈ C, (F b c+∑ v ∈ V, G b c v))
  · refine sum_le_sum fun b _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun c _ => ht b c
  have he : ∑ b ∈ B, ∑ c ∈ C, F b c ≤ k*60 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (band_short h B C (x-w) 0 0) q.k0)
    simp only [F,mul_sum,le_refl]
  simp only [G,sum_add_distrib,loose]
  linarith only [he,axial_sum q h B C V (x-w),central_sum h q.k0 B C V (x-w),
    joinArm_sum q h B C V (x-w) id (fun _ => 0),
    joinArm_sum q h B C V (x-w) (fun _ => 0) id]

end C710.NoBLE.Directed.Spatial.Cut.Strip
