module

public import Insertion.ArcSplit
public import Insertion.ArcFlat

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Assemble the three contributions on the active set for each direction. -/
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
open Local
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable (q : SpreadCost p A H k l)

def ticket (j : Fin 6) (r w g : Point) (K Z : Finset Point) (i : Dir) (a : Point) :=
  (∑ c ∈ differences A A, ∑ v ∈ differences Z A, Toll.path q w (next i r) g a c v) +
    T p (a-w)*puncture p (a-next i r)*flatCost j k l r g a +
    T p (a-w)*branchToll p A H g (incoming i r) r a K Z/2

theorem collect (h : Zone p j) (hw : avgBound p j) (hn : 0 ≤ H) (r w g : Point)
    (K Z : Finset Point) (B : Config) (i : Dir) :
    arrive p A (impulse p A H g K Z) B r w i ≤
      ∑ a ∈ active A r i, ticket q j r w g K Z i a := by
  rw [leg_unfold]
  have hh : active A r i ⊆ A.erase (next i r) := erase_subset_erase _ (erase_subset _ _)
  rw [← sum_subset (f:=fun a => restricted p (B ∪ touch {next i r}) w a *
    impulse p A H g K Z i r a) hh (fun a ha ht => by
    have he : a = r := by
      by_contra he
      exact ht (mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_erase.mpr ⟨he,(mem_erase.mp ha).2⟩⟩)
    simp [impulse,he])]
  refine sum_le_sum fun a ha => ?_
  apply (mul_le_mul_of_nonneg_right (reach_T _ _ _ _) (impulse_nonneg h hn A g K Z i r a)).trans
  rw [impulse,ite_eq_right (mem_erase.mp (mem_erase.mp ha).2).1,mul_add,← mul_div_assoc]
  exact add_le_add (Arc.joint q h hw hn (incoming i r) w g r Z
    (active_le _ _ _ ha) (mem_erase.mp ha).1) le_rfl

include q in
theorem branch_total (hg : g = r ∨ g = w) (h : Zone p j) (hr : Strong p j)
    (ha : avgBound p j) (hn : 0 ≤ H) (K Z : Finset Point) :
    ∑ i, ∑ a ∈ active A r i, T p (a-w) * branchToll p A H g (incoming i r) r a K Z ≤
      20 * branch j r w k l := by
  apply le_trans _ (Arc.cover q hg h hr ha A (differences K A)
    (differences A A) (differences Z A))
  exact sum_le_sum fun i _ => sum_le_sum fun a he =>
    Toll.cover_branch q hn (incoming i r) r w g K Z A (active_le _ _ _ he)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
