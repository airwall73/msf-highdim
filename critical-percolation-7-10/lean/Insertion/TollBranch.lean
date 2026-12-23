module

public import Insertion.TollSum
public import Insertion.TollPlace

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Place the finite split sum inside the bound in relative coordinates. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}

variable (q : SpreadCost p A H k l) {r w g : Point} {I : Finset Dir}

theorem cover_branch (hn : 0 ≤ H) (o : Node) (r w g : Point)
    (K Z D : Finset Point) {a : Point} (ha : a ∈ D) :
    T p (a-w) * branchToll p A H g o r a K Z ≤
      ∑ b ∈ differences K D, ∑ c ∈ differences A D,
        ticket q w o.origin g a b c (differences Z D) := by
  let F := fun b c => ticket q w o.origin g a b c (differences Z D)
  have hf (b c) : 0 ≤ F b c := ticket_nn _ _ _ _ _ _ _ _
  let U := fun t => T p (a-w) * ∑ u ∈ A, forkToll p A H g o r a u t Z
  rw [branchToll,mul_sum]
  apply le_trans (b:=∑ t ∈ K, U t)
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset a K) fun t _ _ =>
      mul_nonneg (T_nn _ _) (sum_nonneg fun u _ => box_branch_nn hn _ _ _ _ _ _ _)
  refine sum_difference K ha (fun b => sum_nonneg fun c _ => hf b c) ?_
  intro t
  rw [show U t = ∑ u ∈ A, T p (a-w) * forkToll p A H g o r a u t Z by
    unfold U; rw [mul_sum]]
  refine sum_difference A ha (hf (t-a)) ?_
  intro u
  rw [forkToll]
  split
  · exact cover_line q hn (by assumption) _ _ _ _ _ ha
  rw [mul_zero]
  exact hf _ _

include q in
theorem split_total (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (hn : 0 ≤ H) (K Z : Finset Point) :
    ∑ i ∈ I, ∑ a ∈ A, T p (a-w) * branchToll p A H g (incoming i r) r a K Z ≤
      (I.card:ℝ) * (96/100*k + 255/1000*l) := by
  apply le_trans _ (enclosed q hv h ha (fun _ => A) (differences K A)
    (differences A A) (differences Z A))
  exact sum_le_sum fun i _ => sum_le_sum fun a he => cover_branch q hn (incoming i r) r w g K Z A he

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
