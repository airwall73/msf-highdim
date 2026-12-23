module

public import Insertion.TollCollect

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The summed estimate handles a whole visit, a single diagonal direction, and the previous site. -/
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

def bill (k l : ℝ) := zMax*rate k l

variable (q : SpreadCost p A H k l)

include q in
theorem grouped {r w g : Point} {I : Finset Dir} (hv : View I r w g)
    (h : Zone p j) (ha : avgBound p j) (hn : 0 ≤ H) (K Z : Finset Point) (B : Config) :
    (p:ℝ) * ∑ i ∈ I, arrive p A (impulse p A H g K Z) B r w i ≤
      (I.card:ℝ) * bill k l / 20 := by
  have hh := sum_nonneg (s:=I) fun i _ =>
    arrive_pos (impulse_nonneg h hn A g K Z) p A B r w i
  exact (mul_le_mul h.rate (averaged q hv h ha hn K Z B)
    hh (by norm_num)).trans_eq (by unfold bill zMax; ring)

include q in
theorem charges (h : Zone p j) (ha : avgBound p j) (hn : 0 ≤ H) :
    Charges p A H (bill k l) (bill k l) (bill k l) := by
  have ht (K Z B r w g) (hg : g = r ∨ g = w) :
      visit p A (impulse p A H g K Z) B r w ≤ bill k l := by
    have hv : View univ r w g := ⟨hg.symm.imp_right (fun he => ⟨rfl,he⟩),fun _ => rfl⟩
    apply (grouped q hv h ha hn K Z B).trans_eq
    rw [dir_count]
    ring
  refine ⟨?_,fun K Z B r w g _ hg => ht K Z B r w g hg,?_⟩
  · intro K Z B r i
    have hv : View {i} r r r := ⟨Or.inl rfl,fun he => (he rfl).elim⟩
    simpa only [sum_singleton,card_singleton,Nat.cast_one,one_mul] using grouped q hv h ha hn K Z B
  intro K Z u z g hg
  exact (previous_le (impulse_nonneg h hn A g K Z) p A u z).trans (ht K Z ∅ u z g hg)

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
