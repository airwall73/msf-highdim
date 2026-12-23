module

public import Insertion.TollAxis

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Move one end of the exterior pair by the entire internal displacement before summing the moment. -/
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

variable {A D B C V : Finset Point} {H : Feed} {k l : ℝ}
variable {r w g : Point} {I : Finset Dir}

structure View (I : Finset Dir) (r w g : Point) : Prop where
  atEnd : g = w ∨ (I = univ ∧ g = r)
  all : r ≠ w → I = univ

theorem view_direct (h : Zone p j) (x : Point) (S : Finset Point) :
    ∑ l ∈ S, joinedPair p x l * R l ≤ fullCap j := by
  apply le_trans _ (weighted_pair h.sub h.hi h.weight S x)
  exact sum_le_sum fun l _ => le_of_eq (by unfold joinedPair; ring)

theorem view_axis (h : Zone p j) (ha : avgBound p j) (x : Point) (S : Dir → Finset Point) :
    ∑ i, ∑ l ∈ S i, joinedPair p (x-edge i) l * R (-x+l) ≤ 20 * adjBill j := by
  by_cases hx : x = 0
  · subst x
    simp only [neg_zero,zero_add,zero_sub]
    have ht := sum_le_sum (s:=univ) fun i _ =>
      (leg_weight h.sub (S i) (-edge i)).trans (open_fold h.sub h.weight (neg_ne_zero.mpr (Plaquette.ne_zero i)))
    rw [sum_const,nsmul_eq_mul,dir_count] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  apply (sum_le_sum (s:=univ) fun i _ => shifted_axis h hx i (S i) (c:= -x) (.inl rfl)).trans
  rw [sum_add_distrib,← sum_mul,project_sum hx,← adj]
  linarith only [folded_avg h ha hx,show avgCap j + 109/2000 ≤ adjBill j from le_max_right _ _]

def joint (p : unitInterval) (w x a b : Point) :=
  T p (a-w) * T p (a+b-x)

theorem joint_nn (p : unitInterval) (w x a b : Point) : 0 ≤ joint p w x a b :=
  mul_nonneg (T_nn _ _) (T_nn _ _)

theorem joint_shift (p : unitInterval) (w x a b : Point) :
    joint p w x a b = joinedPair p (x-w-b) (a-w) := by
  rw [joint,joinedPair,show x-w-b-(a-w)= -(a+b-x) by abel,even_T]

def lead (_r w g b : Point) := if g = w then 0 else b
def unitCost (j : Fin 6) (g w : Point) := if g = w then fullCap j else adjBill j

theorem View.square (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (S : Dir → Finset Point) (b : Point) :
    ∑ i ∈ I, ∑ a ∈ S i, joint p w (next i r) a b * R (a + lead r w g b - g) ≤
      (I.card:ℝ)*unitCost j g w := by
  let X := r-w-b
  let F := fun i => (S i).map (Equiv.subRight w).toEmbedding
  have ht (i a) : joint p w (next i r) a b = joinedPair p (X-edge i) (a-w) := by
    rw [joint_shift,show next i r-w-b=X-edge i by unfold X next; abel]
  by_cases he : g = w
  · simp only [ht,lead,unitCost,he,ite_true,add_zero]
    have hh := sum_le_sum (s:=I) fun i _ => view_direct h (X-edge i) (F i)
    simpa only [F,sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,sum_const,nsmul_eq_mul] using hh
  obtain ⟨rfl,hg⟩ := hv.atEnd.resolve_left he
  subst g
  simp only [ht,lead,unitCost,ite_eq_right he,dir_count,show ∀ a, a+b-r= -X+(a-w) by
    intro a; unfold X; abel]
  simpa only [F,sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,Nat.cast_ofNat] using view_axis h ha X F

end C710.NoBLE.Directed.Spatial.Cut.Strip
