module

public import Insertion.ChainBond

@[expose] public section


/-! M17–M19 (1571–1575). The directed entrance has the price
of a deleted bond plus one prescribed direction at zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
variable {d k l : ℝ}

def deletedBill (d k l : ℝ) := 42/10000 * (1009/1000*d + 27/1000*k +
    1009/1000*(d+k) + 9/1000*d + insideBill d k l) + 1009/1000 * bondBill d k

theorem Quote.branch_total (q : Quote p d k l) (h : Zone p j) (hw : pinned p j)
    (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, firstMark p u z * q.atSite east u z ≤ deletedBill d k l := by
  have hm : ∑ u ∈ A, X p root (u-east) ≤ 1009/1000 :=
    (full_mass h A east).trans ((add_le_add (le_refl 1) (global_prices j).1).trans_eq (by norm_num))
  have hp := q.plain h A east (fun u => X p root (u-east)) (fun _ => measureReal_nonneg) hm
    (fun _ => le_rfl)
  have hn := q.fee
  have hk := q.k_nn
  have hl := q.l_nn
  have hb : 0 ≤ bondBill d k := by unfold bondBill; positivity
  apply (sum_le_sum (s:=A) fun u _ => q.deleted h hw Z u).trans
  simp only [sum_add_distrib,← sum_mul,← mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hm hb)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hp
    (mul_le_mul_of_nonneg_right hm (add_nonneg hn hk)))
    (mul_le_mul_of_nonneg_right (nonTip_sum h A) hn)) (q.interior h A Z))
    (show 0 ≤ u0 p from measureReal_nonneg)).trans
  exact mul_le_mul_of_nonneg_right (h.detour.trans (global_prices j).2.1)
    (by unfold insideBill; positivity)

theorem Quote.directed (q : Quote p d k l) (h : Zone p j) (hw : pinned p j)
    {A : Finset Point} (hz : 0 ∈ A) {H : Feed} (hn : 0 ≤ H) (ha : admission p A H q east) :
    transfer A (directRow p) H ≤ deletedBill d k l + stripCharge p A H (rev firstDir) := by
  have ht := batch_transition h (q:=start firstDir) rfl east A A H hn
    (q.atSite east) (q.nn _) (ha _) (q.branch_total h hw A)
  simp only [transfer,directRow,add_mul,sum_add_distrib]
  apply add_le_add ht
  rw [sum_eq_single_of_mem (rev firstDir) (mem_univ _)
    (fun i _ hi => by simp [hi])]
  simp only [true_and,ite_mul,zero_mul]
  rw [sum_eq_single_of_mem 0 hz (fun u _ hu => by simp [hu])]
  simp only [ite_true,charge_zero,le_refl]

end C710.NoBLE.Directed.Spatial.Cut.Strip
