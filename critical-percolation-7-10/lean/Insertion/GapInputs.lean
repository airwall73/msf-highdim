module

public import Insertion.GapLines

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. The exceptional single step and the smeared remainder. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

open Criterion Spread Bootstrap
variable {S : Set (Site d)} {p : unitInterval}

theorem lines (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hp : 1 ≤ z S p)
    (hi : z S p = 1 ∨ Inside S p) (hc : Common S) (hk : k ∈ torusBox d) :
    ∃ D, Lines (positiveTau S p) (smeared S p) D k (ENNReal.ofReal (1-stepSymbol S k)) := by
  have hdg := inputs hd h hu hs hb hp hi hc k hk
  have ht := Ordinary.ready hd h hu hc hs hp hi
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hz : z S p ≤ 101/100 := hi.elim (fun he => he.trans_le (by norm_num)) (fun he => he.1)
  let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
  let g := ENNReal.ofReal (1-stepSymbol S k)
  have hm : (∑' y, lost k A y) ≤ zcap * g := by
    rw [loss_step h hn k]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hz) g
  have he : conv A (positiveTau S p) = smeared S p := conv_scale _ _ _
  have ha : A ≤ smeared S p := by
    have hd' : atom d ≤ positiveTau S p := by
      intro x
      by_cases hx : x = 0 <;> simp [atom,hx,hdg.origin]
    simpa only [conv_atom_right,he] using conv_mono (le_refl A) hd'
  refine ⟨lost k A,hdg,(even_lines h p).1,fun i =>
    (le_iSup _ i).trans (ht.cap h),?_,(intact h (Ordinary.blocks h ht)).1,hm,fun x => ?_⟩
  · rw [conv_comm (positiveTau S p) (smeared S p),← conv_assoc,
      conv_comm (positiveTau S p) (smeared S p),conv_assoc,← Spread.pow_two]
    rw [show triCap = ENNReal.ofReal (9670/10^6) by unfold triCap cost; norm_num]
    exact ht.triple h
  have h1 : conv (lost k A) (smeared S p) x ≤ zcap*g*l := by
    apply (ENNReal.tsum_le_tsum (fun y => mul_le_mul_right (hdg.line (x-y)) (lost k A y))).trans
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left hm _
  have h2 : conv A (lost k (smeared S p)) x ≤ V g := by
    rw [conv_comm]
    apply (conv_mono le_rfl ha x).trans
    simpa using (M_eq hdg.even k (-x)).symm.trans_le (hdg.loss _)
  have ht' := conv_mono (le_refl A) (Deletion.first_step h p) x
  rw [he,conv_add,conv_atom_right,Pi.add_apply] at ht'
  apply (mul_le_mul_left ht' (w k x)).trans
  rw [add_mul]
  apply add_le_add le_rfl
  apply (conv_loss k A (smeared S p) x).trans
  apply (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)).trans
  unfold V
  rw [mul_right_comm zcap,← mul_assoc,← mul_assoc,← mul_assoc,← add_mul]
  apply mul_le_mul_left
  unfold zcap l remCap cost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

end C710.HKS.Gap
