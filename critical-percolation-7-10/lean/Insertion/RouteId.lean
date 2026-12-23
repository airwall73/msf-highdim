module

public import Insertion.RouteSquare

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Relative coordinates in the identified-site term. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

def kernel3 (T X : PositiveKernel d) (k : Frequency d) (a q u i j : Site d) :=
  T u * T i * T j * (T (i+j) * w k (i+j)) * conv T X (a-i+u) * conv T X (j+u-q)

def mid (T X : PositiveKernel d) (k : Frequency d) (q s : Site d) :=
  ∑' i, ∑' j, T (i-s) * T i * T j * (T (i+j) * w k (i+j)) * conv T X (j+(i-s)-q)

theorem mid_eq (ht : ∀ i, T (-i) = T i) (X : PositiveKernel d) (k : Frequency d)
    (q : Site d) (b : Pair d) :
    (∑' c, identified T b c * w k (spanLeg true b c) * conv T X (sep c-q)) =
      mid T X k q (sep b) := by
  rw [ENNReal.tsum_prod',tsum_eq_single b.2]
  · simp only [identified,ite_true,← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm,← (Equiv.addLeft b.1).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.addLeft (b.1+i)).tsum_eq]
    refine tsum_congr fun j => ?_
    simp only [Equiv.coe_addLeft,spanLeg,ite_true,sep,add_sub_cancel_left,
      show b.2-(b.1+i) = -(i-(b.2-b.1)) by abel,
      show b.1+i-(b.1+i+j) = -j by abel,show b.1-(b.1+i+j) = -(i+j) by abel,
      show b.1+i+j-b.1 = i+j by abel,show b.1+i+j-b.2 = j+(i-(b.2-b.1)) by abel,ht,
      mul_assoc]
  intro y hy
  simp [identified,Ne.symm hy]

theorem id_eq (ht : ∀ i, T (-i) = T i) (X : PositiveKernel d) (k : Frequency d)
    (a : Pair d) (q : Site d) :
    inside T X k q a true (identified T) = ∑' u, ∑' i, ∑' j, kernel3 T X k (sep a) q u i j := by
  simp only [inside,mid_eq ht,enter_gap ht]
  rw [conv]
  unfold mid
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm,ENNReal.tsum_comm (f := fun u i => ∑' j, kernel3 T X k (sep a) q u i j)]
  refine tsum_congr fun i => ?_
  rw [← (Equiv.subLeft i).tsum_eq]
  refine tsum_congr fun u => tsum_congr fun j => ?_
  simp only [Equiv.subLeft_apply,sub_sub_cancel,show sep a-(i-u) = sep a-i+u by abel,kernel3]
  exact mul_right_comm _ _ _

end C710.HKS.Gap
