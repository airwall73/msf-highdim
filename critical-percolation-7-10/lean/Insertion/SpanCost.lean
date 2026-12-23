module

public import Insertion.SpanEnd

@[expose] public section


/-! M15–M16 (1569). Keep the displacement-independent part,
the atom at the visit site, and the midpoint contribution separate. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def openQ (p : unitInterval) (q : Point) := if q = 0 then 0 else reduced p 2 q
def openF (p : unitInterval) (q : Point) := if q = 0 then 0 else sidesCost p q
def localPrice (p : unitInterval) (j : Fin 6) (d q : Point) :=
  folded p q * mD j + (directU p d q + openQ p q) * tD j +
    (openF p q + closedPrice j) * (fullCap j / 2)

def atVisit (p : unitInterval) (j : Fin 6) (d q : Point) := directU p d q * mD j
def atMiddle (p : unitInterval) (j : Fin 6) (q : Point) :=
  openQ p q * mD j + openF p q * (15/1000)
def atStep (p : unitInterval) (j : Fin 6) (d q : Point) := atVisit p j d q + atMiddle p j q

def costOne (p : unitInterval) (j : Fin 6) (c d q : Point) :=
  localPrice p j d q + atVisit p j d q * R c + atMiddle p j q * middle c q

theorem Q_nn (p : unitInterval) (q : Point) : 0 ≤ openQ p q := by
  rw [openQ]
  split
  · exact le_rfl
  exact reduced_nn _ _ _

theorem F_nn (p : unitInterval) (q : Point) : 0 ≤ openF p q := by
  rw [openF]
  split
  · exact le_rfl
  exact sidesCost_nn _ _

theorem local_nn (h : Zone p j) (d q : Point) : 0 ≤ localPrice p j d q :=
  add_nonneg (add_nonneg (mul_nonneg (folded_nn _ _) (mD_nn _))
    (mul_nonneg (add_nonneg (direct_nn _ _ _) (Q_nn _ _)) (tD_nn _)))
    (mul_nonneg (add_nonneg (F_nn _ _) ((reduced_nn _ _ _).trans (cube_origin h)))
      (div_nonneg (full_nn _) (by norm_num)))

theorem atVisit_nn (p : unitInterval) (j : Fin 6) (d q : Point) : 0 ≤ atVisit p j d q :=
  mul_nonneg (direct_nn _ _ _) (mD_nn _)
theorem atMiddle_nn (p : unitInterval) (j : Fin 6) (q : Point) : 0 ≤ atMiddle p j q :=
  add_nonneg (mul_nonneg (Q_nn _ _) (mD_nn _)) (mul_nonneg (F_nn _ _) (by norm_num))
theorem costOne_nn (h : Zone p j) (c d q : Point) : 0 ≤ costOne p j c d q :=
  add_nonneg (add_nonneg (local_nn h d q) (mul_nonneg (atVisit_nn _ _ _ _) (R_nn _)))
    (mul_nonneg (atMiddle_nn _ _ _) (middle_nn _ _))

theorem weighted_arrive (h : Zone p j) (A Y : Finset Point) (B : Config) (a u z : Point) (i : Dir) :
    arrive p A (weightedEnds p Y a) B u z i ≤ costOne p j (z-a) (u-z) (next i u-z) := by
  by_cases hx : next i u-z = 0
  · apply le_trans _ (costOne_nn h _ _ _)
    apply sum_nonpos
    intro b _
    split
    · exact le_rfl
    rename_i hb
    rw [← sub_eq_zero.mp hx,contact_zero _ _ (Ne.symm hb),zero_mul]
  apply (sum_le_sum (s:=A) (fun b _ => end_item h Y B a u z i b)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_div]
  have ht := shifted_legs h (A.map (Equiv.subRight z).toEmbedding) (next i u-z) (z-a)
  rw [sum_map] at ht
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,
    show ∀ b, z-a+(b-z)=b-a from fun _ => by abel] at ht
  have hv := atom_total A z (mul_nonneg (direct_nn p (u-z) (next i u-z)) (moveD_nn j (z-a)))
  have hf : ∑ b ∈ A, fanTerm p Y a z i u b ≤ fanCost p j (z-a) (next i u-z) :=
    fork_trace h (incoming i u) z a A Y
  apply (add_le_add (add_le_add hv ht) (div_le_div_of_nonneg_right hf
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  simp only [costOne,localPrice,atVisit,atMiddle,openQ,openF,ite_eq_right hx,fanCost,moveD]
  ring

def service (p : unitInterval) (j : Fin 6) (c d : Point) :=
  (p:ℝ) * ∑ i, costOne p j c d (d-edge i)

theorem service_nn (h : Zone p j) (c d : Point) : 0 ≤ service p j c d :=
  mul_nonneg p.property.1 (sum_nonneg fun _ _ => costOne_nn h _ _ _)

theorem service_price (h : Zone p j) (A Y : Finset Point) (B : Config) (a u z : Point) :
    (p:ℝ)*∑ i, arrive p A (weightedEnds p Y a) B u z i ≤ service p j (z-a) (u-z) := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) p.property.1
  exact (weighted_arrive h A Y B a u z i).trans_eq (by rw [next,show u-edge i-z=u-z-edge i by abel])

end C710.NoBLE.Directed.Spatial.Cut.Strip
