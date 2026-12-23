module

public import Insertion.ChainQuote

@[expose] public section


/-! M17–M19 (1571–1575). The initial link at zero uses only
the deleted connection. All other initial root sources can be
paid from the open double mass and the integrated slope. -/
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

def stripCharge (p : unitInterval) (A : Finset Point) (H : Feed) (i : Dir) :=
  (p:ℝ) * arrive p A H ∅ 0 0 i

theorem charge_zero (p : unitInterval) (A : Finset Point) (H : Feed) (i : Dir) :
    ∑ b ∈ A, outgoing p i 0 b * H i 0 b = stripCharge p A H i := by
  rw [stripCharge,arrive,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [outgoing,ite_true,Set.empty_union,mul_assoc]
  split
  · subst b
    have hx : (0:Point) ≠ next i 0 := by simpa [next] using Plaquette.ne_zero i
    have he := contact_zero p ∅ hx.symm
    rw [Set.empty_union,res_reverse] at he
    rw [he,zero_mul]
  rfl

def admission (p : unitInterval) (A : Finset Point) (H : Feed) (q : Quote p d k l)
    (a : Point) :=
  ∀ (B : Config) (u z : Point), (p:ℝ)*∑ i, arrive p A H B u z i ≤ q.atSite a u z

theorem Quote.root_price (q : Quote p d k l)
    {u : Point} (hu : u ≠ 0) (Z : Finset Point) :
    ∑ z ∈ Z, pointPrice (visitLine p root 0 u) root.origin z * q.atSite 0 u z ≤
      X p root u * q.atSite 0 u u + X p root u * d +
      ∑ z ∈ Z, loopPrice p 0 u z * q.atSite 0 u z := by
  have ht (z : Point) :
      pointPrice (visitLine p root 0 u) root.origin z ≤
        (if z = u then X p root u else 0) + (if z = 0 then X p root u else 0) +
          loopPrice p 0 u z := by
    rw [visitLine,ite_eq_left (show (0:Point) = root.origin from rfl),pointPrice]
    apply (min_le_right _ _).trans
    rw [show root.origin = 0 from rfl]
    by_cases he : z = 0
    · simp only [ite_eq_left he,ite_eq_right (show z ≠ u by exact fun ht => hu (ht.symm.trans he)),
        zero_add,twinLine,sub_zero]
      exact le_add_of_nonneg_right (loop_nn _ _ _ _)
    rw [ite_eq_right he,ite_eq_right he,add_zero]
    split
    · exact (min_le_left _ _).trans (by rw [sub_zero]; exact le_add_of_nonneg_right (loop_nn _ _ _ _))
    rw [zero_add]
    exact twin_open p he (by assumption) hu
  apply (sum_le_sum (s:=Z) fun z _ => mul_le_mul_of_nonneg_right (ht z) (q.nn _ _ _)).trans
  simp only [add_mul,sum_add_distrib]
  exact add_le_add (add_le_add (q.atom _ _ _ _ measureReal_nonneg)
    ((q.atom _ _ _ _ measureReal_nonneg).trans_eq (by rw [q.anchor]; rfl))) le_rfl

def rootBill (d k l : ℝ) := 99/1000 * d + 27/1000 * k + 13/100 * l

theorem Quote.root_total (q : Quote p d k l) (h : Zone p j) (A Z : Finset Point) :
    ∑ u ∈ A.erase 0, ∑ z ∈ Z, pointPrice (visitLine p root 0 u) root.origin z * q.atSite 0 u z ≤
      rootBill d k l := by
  apply (sum_le_sum fun u hu => q.root_price (mem_erase.mp hu).1 Z).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_mul]
  have hm := (double_mass h (notMem_erase 0 A)).trans (global_prices j).1
  have hh := q.plain h (A.erase 0) 0 (X p root) (fun _ => measureReal_nonneg) hm
    (fun _ => by rw [sub_zero])
  exact (add_le_add (add_le_add hh (mul_le_mul_of_nonneg_right hm q.fee))
    (q.loop h _ _ _)).trans_eq (by unfold rootBill; ring)

theorem Quote.initial (q : Quote p d k l) (h : Zone p j) {A : Finset Point} (hz : 0 ∈ A)
    {H : Feed} (hn : 0 ≤ H) (ha : admission p A H q 0) :
    transfer A (outgoing p) H ≤ (∑ i, stripCharge p A H i) + rootBill d k l := by
  have ht := batch_transition h (q:=root) rfl 0 A (A.erase 0) H hn
    (q.atSite 0) (q.nn _) (ha _) (q.root_total h A)
  unfold transfer
  rw [show (∑ i, ∑ u ∈ A, ∑ b ∈ A, outgoing p i u b * H i u b) =
      ∑ i, ((∑ u ∈ A.erase 0, ∑ b ∈ A, outgoing p i u b * H i u b) + stripCharge p A H i) from
    sum_congr rfl fun i _ => by rw [← charge_zero, sum_erase_add _ _ hz]]
  rw [sum_add_distrib,add_comm]
  refine add_le_add le_rfl (le_trans ?_ ht)
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun u hu => by
    simp only [outgoing,ite_eq_right (mem_erase.mp hu).1])

end C710.NoBLE.Directed.Spatial.Cut.Strip
