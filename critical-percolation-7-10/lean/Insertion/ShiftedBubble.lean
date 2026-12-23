module

public import Insertion.AngularLine
public import Insertion.OrdinaryZ

@[expose] public section


/-! S12, S14, lines 450–456 and 491–501. The translated bubble
with a cosine on one of its two smeared lines. -/
noncomputable section
namespace C710.HKS.Double
open Diagrams Spread Criterion Bootstrap Finset
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem shifted_bubble (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hp : 1 ≤ z S p)
    (hi : z S p = 1 ∨ Inside S p) (hc : Common S)
    (k : Frequency d) (hk : k ∈ torusBox d) (y : Site d) :
    conv (lost k (smeared S p)) (smeared S p) y ≤
      ENNReal.ofReal (96/1000) * ENNReal.ofReal (1-stepSymbol S k) := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hz : z S p ≤ 101/100 := hi.elim (fun he => he.trans_le (by norm_num)) (fun he => he.1)
  let A := fun x => ENNReal.ofReal (z S p) * positiveStep S x
  let X := smeared S p
  let T := positiveTau S p
  have he : X = conv A T := (conv_scale _ _ _).symm
  have ht := Ordinary.ready hd h hu hc hs hp hi
  let g := ENNReal.ofReal (1-stepSymbol S k)
  have h₁ : conv (conv (lost k A) T) X y ≤
      ENNReal.ofReal (4530/10^6) * (ENNReal.ofReal (101/100)*g) := by
    rw [conv_assoc,conv_comm T,conv]
    refine (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ht.cross h (y-x)) (lost k A x)).trans ?_
    rw [ENNReal.tsum_mul_right,loss_step h hn k,mul_comm]
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hz) g) _
  have h₂ : conv (conv A (lost k T)) X y ≤
      ENNReal.ofReal (5*Cost.k^2*Cost.l*Cost.g*Cost.e₃)*g := by
    rw [conv_comm A,conv_assoc]
    have ha : conv A X = pairLine S p := conv_scale _ _ _
    rw [ha]
    apply (conv_mono (loss_first h p k) le_rfl y).trans
    refine (two_shift hd h hu hs hb hi hc k hk y).trans_eq ?_
    exact ENNReal.ofReal_mul (by norm_num [Cost.k,Cost.l,Cost.g,Cost.e₃])
  change conv (lost k X) X y ≤ _
  have hl := conv_loss k A T
  rw [← he] at hl
  refine (conv_mono hl (le_refl X) y).trans ?_
  rw [conv_comm,conv_add,Pi.add_apply,conv_comm X,conv_comm X,conv_scale,conv_scale]
  apply (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)).trans
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← add_mul]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num [Cost.k,Cost.l,Cost.g,Cost.e₃])]
  exact ENNReal.ofReal_le_ofReal (by norm_num [Cost.k,Cost.l,Cost.g,Cost.e₃])

end C710.HKS.Double
