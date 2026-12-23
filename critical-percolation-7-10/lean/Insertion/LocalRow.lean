module

public import Insertion.LocalSplit
public import Insertion.LocalBridge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Pay the common bridge and the split triangle on the two-sided truncation. -/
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
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable (q : SpreadCost p A H k l)

theorem active_le (A : Finset Point) (r : Point) (i : Dir) : active A r i ⊆ A :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem collect (h : Zone p j) (hn : 0 ≤ H) (r w g : Point)
    (K Z : Finset Point) (B : Config) (i : Dir) :
    arrive p A (impulse p A H g K Z) B r w i ≤
      ∑ a ∈ active A r i, Toll.row q r w g K Z i a := by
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
  exact add_le_add (joint_cost q h hn (incoming i r) w g r Z
    (active_le _ _ _ ha) (mem_erase.mp ha).1) le_rfl

include q in
theorem branch_total (hg : g = r ∨ g = w) (h : Zone p j) (hr : Strong p j)
    (ha : avgBound p j) (hn : 0 ≤ H) (K Z : Finset Point) :
    ∑ i, ∑ a ∈ active A r i, T p (a-w) * branchToll p A H g (incoming i r) r a K Z ≤
      20 * total j r w k l := by
  apply le_trans _ (enclosed q hg h hr ha A (differences K A)
    (differences A A) (differences Z A))
  exact sum_le_sum fun i _ => sum_le_sum fun a he =>
    cover_branch q hn (incoming i r) r w g K Z A (active_le _ _ _ he)

def oldPrice (j : Fin 6) (r w : Point) (k l : ℝ) :=
  (1009/1000*k + (k+l)*(182/1000))*front j r w + (27/1000*k+(k+l)*(28/100))*(28/1000)

theorem bridge (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hg : g = r ∨ g = w) (A : Finset Point) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    ∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*ordinary k l g a ≤
      20*oldPrice j r w k l := by
  have hs : ∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*R (a-g) ≤
      20*front j r w := by
    apply le_trans _ (square h ha hg A 0)
    simp only [lead,ite_self,add_zero,joint]
    exact sum_le_sum fun i _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (puncture_le _ _) (T_nn _ _)) (R_nn _)
  have ht := bridge_flat h hr (active A r) r w (by simp [active])
  let d := 1009/1000*k + (k+l)*(182/1000)
  let e := 27/1000*k + (k+l)*(28/100)
  change (∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*(d*R (a-g)+e)) ≤
    20*(d*front j r w+e*(28/1000))
  simp only [mul_add,sum_add_distrib,mul_left_comm (T _ _ * puncture _ _) d,← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left hs (by unfold d; positivity : 0 ≤ d),
    mul_le_mul_of_nonneg_right ht (by unfold e; positivity : 0 ≤ e)]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
