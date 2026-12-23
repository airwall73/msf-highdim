module

public import Insertion.ClearData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The first mark of the split triangle can be charged directly to the endpoint when the reference is the pivot. -/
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

namespace Clear
open Local
open Toll (exchange)
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}
theorem last_leg (h : Zone p j) (ha : avgBound p j) (hw : g ≠ w) (hg : g = r ∨ g = w)
    (S : Finset Point) (c v : Point) :
    ∑ i, ∑ a ∈ active S r i, costAt p w (next i r) g a v c v ≤ 20*front j r w := by
  apply le_trans _ (Local.square h ha hg S v)
  simp only [lead,ite_eq_right hw]
  exact sum_le_sum fun i _ => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (joint_nn p w (next i r) a v)

variable (q : SpreadCost p A H k l)

open Toll (marked)
def extras (j : Fin 6) (r w g b c v : Point) :=
  axis p j r w g b c v * q.slope (c-v)/2 + Local.center p j k r w g b c v +
    arm q j r w g b c v id (fun _ => 0) + arm q j r w g b c v (fun _ => 0) id

theorem inserted (hw : g ≠ w) (hg : g = r ∨ g = w) (h : Zone p j) (ha : avgBound p j)
    (S : Finset Point) (b c v : Point) :
    ∑ i, ∑ a ∈ active S r i, marked q w (next i r) g a b c v ≤
      20*extras q j r w g b c v := by
  simp only [marked,extras,sum_add_distrib,← mul_sum,mul_add]
  have hk := q.k0
  have hs : 0 ≤ q.slope (c-v) := q.pos _
  have hb : 0 ≤ puncture p b := puncture_nn _ _
  have hc : 0 ≤ puncture p c := puncture_nn _ _
  have hv : 0 ≤ puncture p v := puncture_nn _ _
  have hd : 0 ≤ puncture p (c-b) := puncture_nn _ _
  have ht : 0 ≤ puncture p (v-b) := puncture_nn _ _
  have hu : 0 ≤ puncture p (c-v) := puncture_nn _ _
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (last_leg h ha hw hg S c v)
      (by positivity)).trans_eq ?_
    simp only [axis,cap,chargeSide,ite_eq_right hw,sub_self,R_zero]
    ring
  · refine (mul_le_mul_of_nonneg_left (pair h ha hg S b c v (.inl rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [Local.center,cell,sub_zero,add_zero]
    ring
  · refine (mul_le_mul_of_nonneg_left (pair h ha hg S b c v (.inr rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [arm,id,cell,sub_zero,add_zero,sub_sub_cancel]
    ring
  refine (mul_le_mul_of_nonneg_left (pair h ha hg S b c v (.inl rfl) (.inr rfl))
    (by positivity)).trans_eq ?_
  simp only [arm,id,cell,sub_zero,sub_sub_cancel,show c-(b+(c-v))=v-b by abel]
  ring

def insertCost (j : Fin 6) (r w g b c : Point) (V : Finset Point) :=
  4*(k*(puncture p b*cell p j r w g b c 0 0)) + ∑ v ∈ V, extras q j r w g b c v

theorem insert_bound (h : Zone p j) (hr : Strong p j) (ha : avgBound p j) (r w g : Point) (B C V : Finset Point) :
    ∑ b ∈ B, ∑ c ∈ C, insertCost q j r w g b c V ≤ homeSplit j r w k l := by
  have hh : ∑ b ∈ B, ∑ c ∈ C, 4*(k*(puncture p b*cell p j r w g b c 0 0)) ≤
      4*(k*Arc.seed j r w) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Arc.starts h hr ha B C r w g) q.k0) (by norm_num : (0:ℝ) ≤ 4))
    simp only [mul_sum,le_refl]
  simp only [insertCost,extras,sum_add_distrib,homeSplit,← sum_div]
  linarith only [hh,Arc.column q h hr ha B C V w g r,Arc.centered h hr ha q.k0 B C V r w g,
    Arc.arms q h hr ha B C V r w g id (fun _ => 0),Arc.arms q h hr ha B C V r w g (fun _ => 0) id]

theorem cover (hw : g ≠ w) (hg : g = r ∨ g = w) (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (S B C V : Finset Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ b ∈ B, ∑ c ∈ C, Toll.ticket q w (next i r) g a b c V ≤
      20 * homeSplit j r w k l := by
  have ht (b c) : ∑ i, ∑ a ∈ active S r i, Toll.ticket q w (next i r) g a b c V ≤
      20*insertCost q j r w g b c V := by
    simp only [Toll.ticket,insertCost,sum_add_distrib,← mul_sum,mul_add]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (original hg h ha q.k0 S b c)
        (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
    rw [exchange,mul_sum]
    exact sum_le_sum fun v _ => inserted q hw hg h ha S b c v
  apply le_trans _ (mul_le_mul_of_nonneg_left (insert_bound q h hr ha r w g B C V)
    (by norm_num : (0:ℝ) ≤ 20))
  rw [exchange,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [exchange,mul_sum]
  exact sum_le_sum fun c _ => ht b c

include q in
theorem branch_total (hw : g ≠ w) (hg : g = r ∨ g = w) (h : Zone p j) (hr : Strong p j)
    (ha : avgBound p j) (hn : 0 ≤ H) (K Z : Finset Point) :
    ∑ i, ∑ a ∈ active A r i, T p (a-w) * branchToll p A H g (incoming i r) r a K Z ≤
      20 * homeSplit j r w k l := by
  apply le_trans _ (cover q hw hg h hr ha A (differences K A)
    (differences A A) (differences Z A))
  exact sum_le_sum fun i _ => sum_le_sum fun a he =>
    Toll.cover_branch q hn (incoming i r) r w g K Z A (active_le _ _ _ he)

end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
