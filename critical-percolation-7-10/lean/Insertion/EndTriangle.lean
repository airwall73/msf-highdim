module

public import Insertion.ShiftedBubble
public import Insertion.CosineRates

@[expose] public section


/-! S12 and S14. Reindex the ordinary BCHSS order-one diagram
by the two endpoint triangles and the intervening displacement.
Lines 176–195, 450–456 and 491–501. -/
noncomputable section
namespace C710.HKS.Ends
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ}

abbrev Test (d : ℕ) := Site d → Site d → ℝ≥0∞

def tri (T : PositiveKernel d) (a u : Site d) := T a * T u * T (a+u)

def act (T : PositiveKernel d) (f : Test d) (s t : Site d) :=
  ∑' a, ∑' u, tri T a u * f (s+a) (t+u)

def core (T X : PositiveKernel d) (k : Frequency d) (s t : Site d) :=
  ∑' m, T m * X (s-m) * w k (t+m)

def enter : Pair d ≃ Pair d where
  toFun a := (a.2,a.1+a.2)
  invFun b := (b.2-b.1,b.1)
  left_inv := by rintro ⟨a,u⟩; simp
  right_inv := by rintro ⟨a,u⟩; simp

def leave (x : Site d) : Pair d ≃ Pair d where
  toFun a := (x-a.2,x-a.2-a.1)
  invFun b := (b.1-b.2,x-b.1)
  left_inv := by rintro ⟨a,u⟩; simp
  right_inv := by rintro ⟨a,u⟩; simp

variable {T X : PositiveKernel d}

theorem change_ends (ht : ∀ i, T (-i) = T i) (x : Site d) :
    (∑' a, triangle T 0 a * chain T X 0 a x) =
    ∑' a, ∑' u, tri T a u * ∑' b, ∑' r, tri T b r *
      (T (x-(u+r)) * X (a+b-(x-(u+r)))) := by
  rw [← enter.tsum_eq (fun a => triangle T 0 a * chain T X 0 a x),ENNReal.tsum_prod']
  refine tsum_congr fun a => tsum_congr fun u => ?_
  have he : triangle T 0 (enter (a,u)) = tri T a u := by
    simp only [triangle,enter,Equiv.coe_fn_mk,tri,zero_sub,ht,
      show u-(a+u) = -a by abel]
    ac_rfl
  rw [he,chain,← (leave x).tsum_eq,ENNReal.tsum_prod']
  congr 1
  refine tsum_congr fun b => tsum_congr fun r => ?_
  simp only [first,triangle,leave,enter,Equiv.coe_fn_mk,tri,
    show u-(x-r) = -(x-(u+r)) by abel,
    show a+u-(x-r-b) = a+b-(x-(u+r)) by abel,
    show x-(x-r-b) = b+r by abel,sub_sub_cancel,ht]
  ac_rfl

theorem evaluate (ht : ∀ i, T (-i) = T i) (k : Frequency d) :
    (∑' x, (∑' a, triangle T 0 a * chain T X 0 a x) * w k x) =
      act T (act T (core T X k)) 0 0 := by
  simp only [change_ends ht,act,zero_add,← ENNReal.tsum_mul_right,mul_assoc]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun u => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.addLeft (u+r)).tsum_eq]
  simp [core,mul_assoc,add_assoc]

end C710.HKS.Ends
