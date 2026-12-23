module

public import Insertion.OrdinaryOne

@[expose] public section


/-! S12/S14, lines 176–195, 450–456. Transfer on the displacement
of a pair. Its column sum is a reversed ordinary row sum, including
the identified vertex term of the second block. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d}

def sep (a : Pair d) := a.2-a.1
def atGap (z : Site d) : Pair d := (0,z)

def link (T : PositiveKernel d) (z y : Site d) :=
  ∑' u, Blocks.second T (atGap z) (u,y+u)

def slide (a : Pair d) (x : Site d) : Pair d := (a.1-x,a.2-x)

theorem second_slide (a b : Pair d) (x : Site d) :
    Blocks.second T (slide a x) (slide b x) = Blocks.second T a b := by
  simp only [Blocks.second,slide,square,identified,sub_sub_sub_cancel_right,sub_left_inj]
  by_cases h : a.2 = b.1
  · simp only [h,ite_true]
    congr 1
    rw [← (Equiv.subRight x).tsum_eq]
    simp only [Equiv.subRight_apply,sub_sub_sub_cancel_right]
  simp [h]

theorem step_eq (b : Pair d) (F : PositiveKernel d) :
    (∑' c, Blocks.second T b c * F (sep c)) = ∑' y, link T (sep b) y * F y := by
  have he (y u : Site d) :
      Blocks.second T b (u,y+u) = Blocks.second T (atGap (sep b)) (u-b.1,y+(u-b.1)) := by
    rw [← second_slide b (u,y+u) b.1]
    simp [slide,atGap,sep,add_sub_assoc]
  rw [← Ends.enter.tsum_eq,ENNReal.tsum_prod']
  refine tsum_congr fun y => ?_
  rw [link,← ENNReal.tsum_mul_right]
  rw [← (Equiv.subRight b.1).tsum_eq (fun u =>
    Blocks.second T (atGap (sep b)) (u,y+u) * F y)]
  exact tsum_congr fun u => by
    simp only [Ends.enter,Equiv.coe_fn_mk,sep,add_sub_cancel_right,Equiv.subRight_apply,he]

theorem symmetric (ht : ∀ i, T (-i) = T i) (z y : Site d) :
    link T z y = link T (-y) (-z) := by
  unfold link
  rw [← (Equiv.subLeft (z-y)).tsum_eq (fun u => Blocks.second T (atGap (-y)) (u,-z+u))]
  apply tsum_congr
  intro u
  rw [← reverse_second ht]
  rw [← second_slide _ _ (y+u)]
  simp only [slide,atGap,Prod.snd_swap,Prod.fst_swap,Equiv.subLeft_apply,sub_self,
    show u-(y+u) = -y by abel,show z-(y+u) = z-y-u by abel,
    show 0-(y+u) = -z+(z-y-u) by abel]

end C710.HKS.Gap
