import MSF10.ClassicalLaceWeightedCuts
import MSF10.ClassicalLaceContinuity
import MSF10.ClassicalLaceMoments

/-! Propagating the squared-displacement weight through the classical diagrams. -/

noncomputable section

namespace MSF10.ClassicalLace

open Set
open WP2 (Site)
open scoped Classical ENNReal

open private line triangle ladderTail incomingTriangle_mass from MSF10.ClassicalLaceDiagrams
open private beforeBond sum_B1_beforeBond line_swap from MSF10.ClassicalLaceComparison
open private weight weight_neg bondMark loopMark bothEntryMarks triangle_swap
  B1_le_parallel parallel parallel_swap entryMark entryMark_slice swap_slice from MSF10.ClassicalLaceWeightedCuts
open private beforeBond_sum_with_mass terminalTriangle_mass ReverseBounds from MSF10.ClassicalLaceContinuity
open private normsq_nonneg from MSF10.Continuation
open private criticalLadderBlock criticalLadderMass from MSF10.Statements
open private criticalProbability from MSF10.ClassicalLaceSeries

private abbrev Sites := Site dd
private abbrev Ends := Sites × Sites
private abbrev F₁ (a b : Ends) := BCHSS.B1 pc a.1 a.2 b.1 b.2
private abbrev F₂ (a b : Ends) := BCHSS.B2 pc a.1 a.2 b.1 b.2
private abbrev entry (a : Ends) := triangle 0 a.1 a.2
private abbrev terminal (a : Ends) (x : Sites) := triangle a.1 a.2 x

private abbrev dilation : ℝ≥0∞ := ENNReal.ofReal (101 / 100 : ℝ)
private abbrev k₀ : ℝ≥0∞ := 100

private theorem one_le_dilation : 1 ≤ dilation := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private abbrev pairWeight (a : Ends) : ℝ≥0∞ := weight a.1 + weight a.2
private abbrev distanceWeight (a b : Ends) : ℝ≥0∞ := weight (b.1 - a.1) + weight (b.2 - a.2)

private theorem weight_step (a b : Sites) : weight b ≤ dilation * (weight a + k₀ * weight (b-a)) := by
  have hr : normsq b ≤ (101 / 100 : ℝ) * (normsq a + 100 * normsq (b-a)) := by
    unfold normsq
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.sub_apply, Int.cast_sub]
    nlinarith only [sq_nonneg ((a i : ℝ) - 100 * ((b i : ℝ) - (a i : ℝ)))]
  have := ENNReal.ofReal_le_ofReal hr
  have h100 : 0 ≤ (100 : ℝ) := by norm_num
  have hn := mul_nonneg h100 (normsq_nonneg (b - a))
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 101 / 100 by norm_num),
    ENNReal.ofReal_add (normsq_nonneg a) hn, ENNReal.ofReal_mul h100, ENNReal.ofReal_ofNat] at this
  exact this

private theorem pairWeight_step (a b : Ends) :
    pairWeight b ≤ dilation * (pairWeight a + k₀ * distanceWeight a b) := by
  refine (add_le_add (weight_step a.1 b.1) (weight_step a.2 b.2)).trans_eq ?_
  simp only [pairWeight, distanceWeight, mul_add, add_assoc, add_left_comm]

private theorem pairWeight_swap_step (a b : Ends) :
    pairWeight b ≤ dilation * (pairWeight a + k₀ * distanceWeight a.swap b) := by
  simpa only [pairWeight, Prod.fst_swap, Prod.snd_swap, add_comm (weight a.2)] using pairWeight_step a.swap b

private def prepend (K : Ends → Ends → ℝ≥0∞) (T : Ends → Sites → ℝ≥0∞) (a : Ends) (x : Sites) : ℝ≥0∞ :=
  ∑' b : Ends, K a b * T b x

private theorem prepend_mark_le {K D : Ends → Ends → ℝ≥0∞} {T M : Ends → Sites → ℝ≥0∞}
    (A : ℝ≥0∞)
    (hD : ∀ a b, pairWeight b ≤ dilation * (pairWeight a + k₀ * D a b))
    (hT : ∀ a x, weight x * T a x ≤ A * (pairWeight a * T a x + k₀ * M a x))
    (a : Ends) (x : Sites) :
    weight x * prepend K T a x ≤ dilation * A * (pairWeight a * prepend K T a x + k₀ *
      (prepend (fun a b => D a b * K a b) T a x + prepend K M a x)) := by
  simp only [prepend, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  calc
    _ = K a b * (weight x * T b x) := by ac_rfl
    _ ≤ K a b * (A * (pairWeight b * T b x + k₀ * M b x)) := mul_le_mul' le_rfl (hT b x)
    _ ≤ K a b * (A * ((dilation * (pairWeight a + k₀ * D a b)) * T b x + dilation * (k₀ * M b x))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hD a b) le_rfl)
        (by simpa only [one_mul] using mul_le_mul' one_le_dilation (le_refl (k₀ * M b x)))))
    _ = _ := by simp only [mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm, add_assoc]

private def terminalMark (a : Ends) (x : Sites) : ℝ≥0∞ := distanceWeight a (x,x) * terminal a x

private theorem terminalMark_le (a : Ends) (x : Sites) :
    weight x * terminal a x ≤ dilation * (pairWeight a * terminal a x + k₀ * terminalMark a x) := by
  have h0 : weight x ≤ pairWeight (x,x) := le_self_add
  have h := h0.trans (pairWeight_step a (x,x))
  refine (mul_le_mul' h (le_refl (terminal a x))).trans_eq ?_
  simp only [terminalMark, mul_add, add_mul, mul_assoc]

private def ladderMark : ℕ → Ends → Sites → ℝ≥0∞
  | 0 => fun a x => prepend bondMark terminal a x + prepend F₁ terminalMark a x
  | n + 1 => fun a x => prepend bondMark (beforeBond (n + 1)) a x +
      prepend F₁ (fun b y => prepend loopMark (ladderTail n) b y + prepend F₂ (ladderMark n) b y) a x

private theorem ladderMark_le (n : ℕ) (a : Ends) (x : Sites) :
    weight x * ladderTail n a x ≤ dilation ^ (2*n+2) * (pairWeight a * ladderTail n a x + k₀ * ladderMark n a x) := by
  induction n generalizing a x with
  | zero =>
    simpa only [ladderTail, prepend, ladderMark, bondMark, distanceWeight, Nat.mul_zero, Nat.zero_add, pow_two] using
      prepend_mark_le (K := F₁) dilation pairWeight_step terminalMark_le a x
  | succ n ih =>
    have hMid := prepend_mark_le (K := F₂) (dilation ^ (2*n+2)) pairWeight_swap_step ih
    have h := prepend_mark_le (K := F₁) (dilation * dilation ^ (2*n+2)) pairWeight_step hMid a x
    have hT (b : Ends) (y : Sites) : prepend F₁ (prepend F₂ (ladderTail n)) b y = ladderTail (n+1) b y :=
      sum_B1_beforeBond (n+1) b y
    have hN : dilation * (dilation * dilation ^ (2*n+2)) = dilation ^ (2*(n+1)+2) := by
      calc
        _ = (dilation ^ (2*n+2) * dilation) * dilation := by ac_rfl
        _ = _ := by rw [← pow_succ, ← pow_succ, show (2*n+2)+1+1 = 2*(n+1)+2 by omega]
    rw [hT, hN] at h
    simpa only [ladderMark, bondMark, loopMark, distanceWeight, Prod.fst_swap, Prod.snd_swap,
      beforeBond, prepend, F₁, F₂] using h

private theorem diagram_weight_le (n : ℕ) (x : Sites) :
    weight x * diagramMajorant (n+1) x ≤ dilation ^ (2*n+2) *
      ((∑' a : Ends, bothEntryMarks a * ladderTail n a x) + k₀ * (∑' a : Ends, entry a * ladderMark n a x)) := by
  simp only [diagramMajorant, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  calc
    _ = entry a * (weight x * ladderTail n a x) := by simp only [entry, mul_assoc, mul_comm]
    _ ≤ entry a * (dilation ^ (2*n+2) * (pairWeight a * ladderTail n a x + k₀ * ladderMark n a x)) :=
      mul_le_mul' le_rfl (ladderMark_le n a x)
    _ = _ := by simp only [bothEntryMarks, pairWeight, entry, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm]

private def shifted (a : Ends) (x : Sites) : Ends := (a.1-x,a.2-x)

private def shiftPair (x : Sites) : Ends ≃ Ends := Equiv.prodCongr (Equiv.addRight x) (Equiv.addRight x)

private theorem terminal_shift (a : Ends) (x : Sites) : terminal a x = entry (shifted a x) := by
  simp only [terminal, entry, shifted, triangle, sub_zero, sub_sub_sub_cancel_right,
    line_swap x a.1, line_swap x a.2, mul_comm, mul_left_comm]

private theorem F₁_shift (a b : Ends) (x : Sites) : F₁ (shifted a x) (shifted b x) = F₁ a b := by
  simp only [F₁, shifted, BCHSS.B1, sub_sub_sub_cancel_right]

private theorem F₂_shift (a b : Ends) (x : Sites) : F₂ (shifted a x) (shifted b x) = F₂ a b := by
  simp only [F₂, shifted, BCHSS.B2, BCHSS.B2Type, sub_sub_sub_cancel_right, sub_left_inj,
    Bool.false_eq_true, ite_false, ite_true]
  congr 1
  split_ifs with h
  · congr 1
    rw [← (Equiv.subRight x).tsum_eq (fun j =>
      line (j-(b.1-x)) * line (a.1-x-j) * line (b.2-x-j))]
    refine tsum_congr fun j => ?_
    change line ((j-x)-(b.1-x)) * line (a.1-x-(j-x)) * line (b.2-x-(j-x)) = _
    simp only [sub_sub_sub_cancel_right]
  · rfl

private theorem beforeBond_shift (n : ℕ) (a : Ends) (x : Sites) :
    beforeBond n a x = beforeBond n (shifted a x) 0 := by
  induction n generalizing a with
  | zero =>
    rw [show beforeBond 0 a x = terminal a x from rfl, terminal_shift]
    simp only [beforeBond, triangle, line_swap 0, sub_zero, mul_comm, mul_left_comm]
  | succ n ih =>
    change (∑' b : Ends, F₂ a b * ladderTail n b x) = ∑' b : Ends, F₂ (shifted a x) b * ladderTail n b 0
    rw [← (shiftPair x).symm.tsum_eq (fun b => F₂ (shifted a x) b * ladderTail n b 0)]
    refine tsum_congr fun b => ?_
    change F₂ a b * ladderTail n b x = F₂ (shifted a x) (shifted b x) * ladderTail n (shifted b x) 0
    rw [F₂_shift, ← sum_B1_beforeBond n b x, ← sum_B1_beforeBond n (shifted b x) 0,
      ← (shiftPair x).symm.tsum_eq (fun c => F₁ (shifted b x) c * beforeBond n c 0)]
    refine congrArg (F₂ a b * ·) (tsum_congr fun c => ?_)
    change F₁ b c * beforeBond n c x = F₁ (shifted b x) (shifted c x) * beforeBond n (shifted c x) 0
    rw [F₁_shift, ih]

private def shiftIndices : Sites × Ends ≃ Ends × Sites where
  toFun y := (shifted y.2 y.1, y.2.1)
  invFun y := (y.2-y.1.1,(y.2,y.2+(y.1.2-y.1.1)))
  left_inv y := by rcases y with ⟨x, b, c⟩; simp [shifted, sub_sub_sub_cancel_right]
  right_inv y := by
    rcases y with ⟨⟨b, c⟩, w⟩
    change ((w-(w-b),w+(c-b)-(w-b)),w) = ((b,c),w)
    rw [sub_sub_cancel, show w+(c-b)-(w-b) = c by abel]

private theorem shifted_sum (G R : Ends → ℝ≥0∞) :
    (∑' x : Sites, ∑' b : Ends, G b * R (shifted b x)) =
      ∑' c : Ends, R c * ∑' w : Sites, G (w,w+(c.2-c.1)) := by
  calc
    _ = ∑' y : Sites × Ends, G y.2 * R (shifted y.2 y.1) := ENNReal.tsum_prod'.symm
    _ = ∑' y : Ends × Sites, G (shiftIndices.symm y).2 * R (shifted (shiftIndices.symm y).2 (shiftIndices.symm y).1) :=
      (shiftIndices.symm.tsum_eq (fun y : Sites × Ends => G y.2 * R (shifted y.2 y.1))).symm
    _ = ∑' y : Ends × Sites, G (y.2,y.2+(y.1.2-y.1.1)) * R y.1 :=
      tsum_congr fun y => by
        rw [show shifted (shiftIndices.symm y).2 (shiftIndices.symm y).1 = y.1 from
          congrArg Prod.fst (shiftIndices.apply_symm_apply y)]
        rfl
    _ = _ := by simp only [ENNReal.tsum_prod', mul_comm (G _), ENNReal.tsum_mul_left]

private def advance (L : Ends → ℝ≥0∞) (K : Ends → Ends → ℝ≥0∞) (b : Ends) : ℝ≥0∞ :=
  ∑' a : Ends, L a * K a b

private def massAfter (L : Ends → ℝ≥0∞) (T : Ends → Sites → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x : Sites, ∑' a : Ends, L a * T a x

private theorem massAfter_prepend (L : Ends → ℝ≥0∞) (K : Ends → Ends → ℝ≥0∞)
    (T : Ends → Sites → ℝ≥0∞) : massAfter L (prepend K T) = massAfter (advance L K) T := by
  unfold massAfter prepend advance
  refine tsum_congr fun x => ?_
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => (mul_assoc _ _ _).symm

private theorem advance_two (L : Ends → ℝ≥0∞) (K M : Ends → Ends → ℝ≥0∞) :
    advance (advance L K) M = advance L (fun a c => ∑' b : Ends, K a b * M b c) := by
  funext c
  unfold advance
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => mul_assoc _ _ _

private theorem advance_slice_le {K : Ends → Ends → ℝ≥0∞} {C : ℝ≥0∞} (L : Ends → ℝ≥0∞)
    (hK : ∀ a d, (∑' w : Sites, K a (w,w+d)) ≤ C) (d : Sites) :
    (∑' w : Sites, advance L K (w,w+d)) ≤ (∑' a : Ends, L a) * C := by
  unfold advance
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (hK a d)

private theorem massAfter_shifted_le (G R : Ends → ℝ≥0∞) (C : ℝ≥0∞)
    (hC : ∀ d, (∑' w : Sites, G (w,w+d)) ≤ C) :
    massAfter G (fun b x => R (shifted b x)) ≤ (∑' b : Ends, R b) * C := by
  rw [massAfter, shifted_sum]
  exact (ENNReal.tsum_le_tsum fun b : Ends => mul_le_mul' le_rfl (hC (b.2-b.1))).trans_eq ENNReal.tsum_mul_right

private theorem massAfter_add (L : Ends → ℝ≥0∞) (U V : Ends → Sites → ℝ≥0∞) :
    massAfter L (fun a x => U a x + V a x) = massAfter L U + massAfter L V := by
  simp only [massAfter, mul_add, ENNReal.tsum_add]

private abbrev P := BCHSS.plainTriangle pc
private abbrev W := Hara.bubble 2 0
private abbrev CEntry := (20 : ℝ≥0∞) * (W * P + W * P)
private abbrev CBond := (20 : ℝ≥0∞) * (W + W)
private abbrev CLoop := (20 : ℝ≥0∞) ^ 2 * (W * P * P + W * P * P + Hara.hDiagram 2)

private theorem markedExit_mass (L : Ends → ℝ≥0∞) :
    massAfter L (prepend F₁ terminalMark) ≤ (∑' a : Ends, L a) * CEntry := by
  unfold massAfter prepend
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ?_).trans_eq ENNReal.tsum_mul_right
  have h (x : Sites) (b : Ends) : terminalMark b x = bothEntryMarks (shifted b x) := by
    simp only [terminalMark, distanceWeight, terminal_shift, bothEntryMarks, shifted, entry]
    rw [show x-b.1 = -(b.1-x) by abel, show x-b.2 = -(b.2-x) by abel, weight_neg, weight_neg]
  have hpar (a b : Ends) (x : Sites) : parallel a b = parallel (shifted b x) (shifted a x) := by
    simp only [parallel, shifted, sub_sub_sub_cancel_right, line_swap a.1 b.1, line_swap a.2 b.2]
  calc
    _ ≤ ∑' x : Sites, ∑' b : Ends, 20 * (entryMark (shifted b x) + entryMark (shifted b x).swap) *
        parallel (shifted b x) (shifted a x) := by
      refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun b => ?_
      rw [h]
      refine (mul_le_mul' (B1_le_parallel a b) le_rfl).trans_eq ?_
      rw [hpar a b x]
      simp only [bothEntryMarks, entryMark, Prod.fst_swap, Prod.snd_swap,
        ← triangle_swap 0 (shifted b x).1 (shifted b x).2, add_mul, mul_add, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ _ := by
      have hFull (d : Sites) : (∑' w : Sites, ∑' b : Ends,
          (entryMark b + entryMark b.swap) * parallel b (w,w+d)) ≤ W * P + W * P := by
        simp only [add_mul, ENNReal.tsum_add]
        refine add_le_add (entryMark_slice d) ?_
        have hSwap (w : Sites) : (∑' b : Ends, entryMark b.swap * parallel b (w,w+d)) =
            ∑' b : Ends, entryMark b * parallel b (w+d,w) := by
          rw [← (Equiv.prodComm Sites Sites).tsum_eq (fun b => entryMark b * parallel b (w+d,w))]
          refine tsum_congr fun b => ?_
          change _ = entryMark b.swap * parallel b.swap (w,w+d).swap
          rw [parallel_swap]
        simp only [hSwap, swap_slice (fun q => ∑' b : Ends, entryMark b * parallel b q)]
        simpa only [sub_eq_add_neg] using entryMark_slice (-d)
      have heq : (∑' x : Sites, ∑' b : Ends, 20 * (entryMark (shifted b x) + entryMark (shifted b x).swap) *
          parallel (shifted b x) (shifted a x)) =
          20 * ∑' w : Sites, ∑' b : Ends, (entryMark b + entryMark b.swap) * parallel b (w,w+(a.2-a.1)) := by
        let e : Sites ≃ Sites := ⟨fun x => a.1-x, fun x => a.1-x, fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩
        simp only [← ENNReal.tsum_mul_left, mul_assoc]
        rw [← e.tsum_eq (fun w => ∑' b : Ends, 20 * ((entryMark b + entryMark b.swap) *
          parallel b (w,w+(a.2-a.1))))]
        refine tsum_congr fun x => ?_
        rw [← (shiftPair x).tsum_eq (fun b =>
          20 * ((entryMark (shifted b x) + entryMark (shifted b x).swap) * parallel (shifted b x) (shifted a x)))]
        refine tsum_congr fun b => ?_
        have hb : shifted (shiftPair x b) x = b := by
          change (b.1+x-x,b.2+x-x) = b
          simp
        rw [hb]
        change 20 * ((entryMark b + entryMark b.swap) * parallel b (shifted a x)) =
          20 * ((entryMark b + entryMark b.swap) * parallel b (a.1-x,a.1-x+(a.2-a.1)))
        rw [show a.1-x+(a.2-a.1) = a.2-x by abel]
        rfl
      rw [heq]
      exact mul_le_mul' le_rfl (hFull _)

private abbrev ρ : ℝ≥0∞ := ENNReal.ofReal (811 / 1000 : ℝ)
private abbrev CM := P * CBond + CEntry + 2 * P * CLoop
private abbrev ladderRatio := 2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))

private abbrev ForwardBounds := ∀ a : Ends, ∀ r : ℕ,
  criticalLadderMass false (List.replicate r none) a ≤ ENNReal.ofReal (ladderRatio ^ r)

private theorem ratio_nonneg : 0 ≤ ladderRatio :=
  mul_nonneg (mul_nonneg (by norm_num) classicalOpenTriangle_nonneg)
    (Real.sSup_nonneg (forall_mem_range.2 (cpow_nonneg_of_nonneg
      (fun x => MeasureTheory.measureReal_nonneg : ∀ x, 0 ≤ tau pc x) 3)))

private theorem ratio_le {C : ℝ}
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < C) : ladderRatio ≤ C :=
  ((mul_le_mul_of_nonneg_left Tprime_le_one_add_B
    (mul_nonneg (by norm_num) classicalOpenTriangle_nonneg)).trans_lt hSmall).le

private theorem beforeBond_mass_le (hRatio : ladderRatio ≤ 811 / 1000) (hRev : ReverseBounds) (n : ℕ) :
    (∑' c : Ends, beforeBond n c 0) ≤ P * ρ ^ n := by
  have h := beforeBond_sum_with_mass (0 : Sites) n 0
  simp only [List.replicate_zero, criticalLadderMass_nil, mul_one, Nat.add_zero] at h
  rw [h]
  have hr : ENNReal.ofReal (ladderRatio ^ n) ≤ ρ ^ n := by
    have h := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ratio_nonneg hRatio n)
    rwa [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 811 / 1000)] at h
  refine (ENNReal.tsum_le_tsum fun d => mul_le_mul' le_rfl ((hRev d n).trans hr)).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' (terminalTriangle_mass 0) le_rfl

private theorem block_row_le (hRatio : ladderRatio ≤ 811 / 1000) (hForw : ForwardBounds) (a : Ends) :
    (∑' b : Ends, criticalLadderBlock false none a b) ≤ ρ := by
  have h := hForw a 1
  simp only [List.replicate_succ, List.replicate_zero, criticalLadderMass_cons, criticalLadderMass_nil, mul_one,
    pow_one] at h
  exact h.trans (ENNReal.ofReal_le_ofReal hRatio)

private theorem advance_block_mass (L : Ends → ℝ≥0∞) (hRow : ∀ a,
    (∑' b : Ends, criticalLadderBlock false none a b) ≤ ρ) :
    (∑' b : Ends, advance (advance L F₁) F₂ b) ≤ (∑' a : Ends, L a) * ρ := by
  rw [advance_two]
  simp only [advance, ← criticalLadderBlock_false_none_pair]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (hRow a)

private theorem markedBond_mass (L : Ends → ℝ≥0∞) (n : ℕ)
    (hPrev : (∑' b : Ends, beforeBond n b 0) ≤ P * ρ ^ n) :
    massAfter L (prepend bondMark (beforeBond n)) ≤ (∑' a : Ends, L a) * CBond * (P * ρ ^ n) := by
  rw [massAfter_prepend]
  have h := massAfter_shifted_le (advance L bondMark) (fun b => beforeBond n b 0)
    ((∑' a : Ends, L a) * CBond) (advance_slice_le L markedBond_slice)
  unfold massAfter at h ⊢
  exact (le_of_eq (tsum_congr fun x => tsum_congr fun b => by rw [beforeBond_shift])).trans
    (h.trans ((mul_le_mul' hPrev le_rfl).trans_eq (mul_comm _ _)))

private theorem markedLoop_mass (L : Ends → ℝ≥0∞) (n : ℕ)
    (hPrev : (∑' b : Ends, beforeBond n b 0) ≤ P * ρ ^ n) :
    massAfter L (prepend F₁ (prepend loopMark (ladderTail n))) ≤ (∑' a : Ends, L a) * CLoop * (P * ρ ^ n) := by
  have hTail : ladderTail n = prepend F₁ (beforeBond n) := by
    funext a x
    exact (sum_B1_beforeBond n a x).symm
  rw [hTail, massAfter_prepend, massAfter_prepend, massAfter_prepend, advance_two, advance_two]
  let K (a y : Ends) := ∑' b : Ends, ∑' c : Ends, F₁ a b * loopMark b c * F₁ c y
  have hK (a d) : (∑' w : Sites, K a (w,w+d)) ≤ CLoop := markedLoop_slice a d
  have hE : advance L (fun a y => (∑' b : Ends, F₁ a b * ∑' c : Ends, loopMark b c * F₁ c y)) =
      advance L K := by
    funext y
    refine tsum_congr fun a => congrArg (L a * ·) ?_
    simp only [← ENNReal.tsum_mul_left, K, mul_assoc]
  rw [hE]
  have h := massAfter_shifted_le (advance L K) (fun b => beforeBond n b 0)
    ((∑' a : Ends, L a) * CLoop) (advance_slice_le L hK)
  unfold massAfter at h ⊢
  exact (le_of_eq (tsum_congr fun x => tsum_congr fun b => by rw [beforeBond_shift])).trans
    (h.trans ((mul_le_mul' hPrev le_rfl).trans_eq (mul_comm _ _)))

private theorem markedEntry_mass (n : ℕ) (hPrev : (∑' b : Ends, beforeBond n b 0) ≤ P * ρ ^ n) :
    massAfter bothEntryMarks (ladderTail n) ≤ (P * ρ ^ n) * CEntry := by
  have h := massAfter_shifted_le (advance bothEntryMarks F₁) (fun b => beforeBond n b 0) CEntry markedEntry_slice
  rw [show ladderTail n = prepend F₁ (beforeBond n) by funext a x; exact (sum_B1_beforeBond n a x).symm,
    massAfter_prepend]
  unfold massAfter at h ⊢
  exact (le_of_eq (tsum_congr fun x => tsum_congr fun b => by rw [beforeBond_shift])).trans
    (h.trans (mul_le_mul' hPrev le_rfl))

private theorem ladderMark_mass (hForw : ∀ a,
    (∑' b : Ends, criticalLadderBlock false none a b) ≤ ρ)
    (hRev : ∀ n, (∑' b : Ends, beforeBond n b 0) ≤ P * ρ ^ n) (n : ℕ) (L : Ends → ℝ≥0∞) :
    massAfter L (ladderMark n) ≤ (∑' a : Ends, L a) * (CM * (n+1 : ℝ≥0∞) * ρ^n) := by
  have h1 : P * CBond + CEntry ≤ CM := le_self_add
  have h2 : P * CLoop ≤ ρ * (2 * P * CLoop) := by
    have h : (1 : ℝ≥0∞) ≤ ρ * 2 := by
      calc
        _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal ((811 / 1000 : ℝ) * 2) := ENNReal.ofReal_le_ofReal (by norm_num)
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 811 / 1000), ENNReal.ofReal_ofNat]
    calc
      _ = 1 * (P * CLoop) := by simp
      _ ≤ (ρ * 2) * (P * CLoop) := mul_le_mul' h le_rfl
      _ = _ := by ac_rfl
  induction n generalizing L with
  | zero =>
    simp only [ladderMark, massAfter_add, pow_zero, mul_one, Nat.cast_zero, zero_add]
    refine (add_le_add (markedBond_mass L 0 (hRev 0)) (markedExit_mass L)).trans ?_
    simp only [pow_zero, mul_one]
    calc
      _ = (∑' a : Ends, L a) * (P * CBond + CEntry) := by rw [mul_add]; ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl h1
  | succ n ih =>
    let M := ∑' a : Ends, L a
    let L' := advance (advance L F₁) F₂
    have heq : massAfter L (ladderMark (n+1)) = massAfter L (prepend bondMark (beforeBond (n+1))) +
        massAfter L (prepend F₁ (prepend loopMark (ladderTail n))) + massAfter L' (ladderMark n) := by
      simp only [ladderMark, massAfter_add, massAfter_prepend, L', add_assoc]
    rw [heq]
    refine (add_le_add (add_le_add (markedBond_mass L (n+1) (hRev _)) (markedLoop_mass L n (hRev n)))
      ((ih L').trans (mul_le_mul' (advance_block_mass L hForw) le_rfl))).trans ?_
    change M * CBond * (P * ρ^(n+1)) + M * CLoop * (P * ρ^n) + M * ρ * (CM * (n+1 : ℝ≥0∞) * ρ^n) ≤ _
    have he : M * CBond * (P * ρ^(n+1)) + M * CLoop * (P * ρ^n) ≤ M * ρ^(n+1) * CM := by
      calc
        _ = M * ρ^n * (ρ * (P*CBond) + P*CLoop) := by rw [pow_succ]; ring
        _ ≤ M * ρ^n * (ρ * (P*CBond) + ρ * (2*P*CLoop)) := mul_le_mul' le_rfl (add_le_add le_rfl h2)
        _ = M * ρ^(n+1) * (P*CBond + 2*P*CLoop) := by rw [← mul_add, pow_succ]; ac_rfl
        _ ≤ M * ρ^(n+1) * CM := by
          refine mul_le_mul' le_rfl (add_le_add ?_ le_rfl)
          exact (le_self_add : P*CBond ≤ P*CBond+CEntry)
    refine (add_le_add he le_rfl).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring

private theorem diagram_weight_mass (hForw : ∀ a, (∑' b : Ends, criticalLadderBlock false none a b) ≤ ρ)
    (hRev : ∀ n, (∑' b : Ends, beforeBond n b 0) ≤ P * ρ ^ n) (n : ℕ) :
    (∑' x : Sites, weight x * diagramMajorant (n+1) x) ≤
      (P * CEntry + k₀ * P * CM) * (n+1 : ℝ≥0∞) * (dilation ^ 2) * (dilation ^ 2 * ρ) ^ n := by
  refine (ENNReal.tsum_le_tsum (diagram_weight_le n)).trans ?_
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add]
  have hM : massAfter entry (ladderMark n) ≤ P * (CM * (n+1 : ℝ≥0∞) * ρ^n) :=
    (ladderMark_mass hForw hRev n entry).trans (mul_le_mul' incomingTriangle_mass le_rfl)
  have hn : (1 : ℝ≥0∞) ≤ (n+1 : ℝ≥0∞) := by simp
  calc
    _ ≤ dilation ^ (2*n+2) * (P * ρ^n * CEntry + k₀ * (P * (CM * (n+1 : ℝ≥0∞) * ρ^n))) :=
      mul_le_mul' le_rfl (add_le_add (markedEntry_mass n (hRev n)) (mul_le_mul' le_rfl hM))
    _ ≤ dilation ^ (2*n+2) * (P * ρ^n * CEntry * (n+1 : ℝ≥0∞) + k₀ * (P * (CM * (n+1 : ℝ≥0∞) * ρ^n))) :=
      mul_le_mul' le_rfl (add_le_add (by simpa only [mul_one] using mul_le_mul' (le_refl (P * ρ^n * CEntry)) hn) le_rfl)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring

/-- [PROVED] The positive orders have an absolutely summable second moment under the
critical bubble and `H` diagram bounds. The single marked factor is estimated at the
cuts of BCHSS v1, (4.51)–(4.63). The other factors use the intact ladder ratio. -/
theorem pivotalCoefficient_secondMoment_positiveOrders (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (hPlain : P < ∞) (hBubble : W < ∞) (hH : Hara.hDiagram 2 < ∞)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) :
    Summable (fun nx : ℕ × Sites => normsq nx.2 * (pivotalCoefficient p (nx.1+1) nx.2).toReal) := by
  have hRatio := ratio_le hSmall
  have hCEntry : CEntry < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hBubble hPlain, ENNReal.mul_lt_top hBubble hPlain⟩)
  have hCBond : CBond < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.mpr ⟨hBubble,hBubble⟩)
  have hRect := ENNReal.mul_lt_top (ENNReal.mul_lt_top hBubble hPlain) hPlain
  have hCLoop : CLoop < ∞ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hRect,hRect⟩, hH⟩)
  have hCM : CM < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hPlain hCBond, hCEntry⟩,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hPlain) hCLoop⟩
  have hWeight : (∑' n : ℕ, (n+1 : ℝ≥0∞) * (dilation ^ 2 * ρ) ^ n) < ∞ := by
    let r : ℝ := (101 / 100) ^ 2 * (811 / 1000)
    have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
    have hr₀ : 0 ≤ r := by norm_num [r]
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add (summable_geometric_of_norm_lt_one hr)
    have hs' : Summable (fun n : ℕ => ((n : ℝ)+1) * r^n) := by simpa only [pow_one, add_mul, one_mul] using hs
    have hrE : ENNReal.ofReal r = dilation ^ 2 * ρ := by
      dsimp [r]
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 101 / 100)]
    have he (n : ℕ) : ENNReal.ofReal (((n : ℝ) + 1) * r ^ n) = (n+1 : ℝ≥0∞) * (dilation^2*ρ)^n := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) + 1), ENNReal.ofReal_pow hr₀,
        ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one, hrE]
    simpa only [he] using hs'.tsum_ofReal_lt_top
  have h : (∑' nx : ℕ × Sites, weight nx.2 * pivotalCoefficient p (nx.1+1) nx.2) < ∞ := by
    rw [ENNReal.tsum_prod']
    refine (ENNReal.tsum_le_tsum fun n => (ENNReal.tsum_le_tsum fun x =>
      mul_le_mul' le_rfl (pivotalCoefficient_le_diagramMajorant p hp (n+1) x)).trans
      (diagram_weight_mass (block_row_le hRatio hForw) (beforeBond_mass_le hRatio hRev) n)).trans_lt ?_
    have hh : (P * CEntry + k₀ * P * CM) * dilation ^ 2 < ∞ :=
      ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hPlain hCEntry,
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hPlain) hCM⟩)
        (by rw [pow_two]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have he : (∑' n : ℕ, (P * CEntry + k₀ * P * CM) * (n+1 : ℝ≥0∞) * dilation ^ 2 * (dilation ^ 2 * ρ) ^ n) =
        ((P * CEntry + k₀ * P * CM) * dilation ^ 2) * ∑' n : ℕ, (n+1 : ℝ≥0∞) * (dilation ^ 2 * ρ) ^ n := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by ac_rfl
    rw [he]
    exact ENNReal.mul_lt_top hh hWeight
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (normsq_nonneg _)] using ENNReal.summable_toReal h.ne

/-- [PROVED] The initial absolute second moment of the signed critical coefficient. -/
theorem criticalCoefficient_secondMoment (hPlain : P < ∞) (hBubble : W < ∞) (hH : Hara.hDiagram 2 < ∞)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) :
    Summable (fun x : Sites => normsq x * |coefficient criticalProbability x|) :=
  coefficient_secondMoment_of_summed_positiveOrders criticalProbability le_rfl hBubble
    (pivotalCoefficient_secondMoment_positiveOrders criticalProbability le_rfl hPlain hBubble hH hSmall hForw hRev)

/-- [PROVED] The signed pivotal series supplies the critical expansion of Hara v3,
Proposition 1.3, from the infrared bound and the finite critical diagrams. -/
theorem criticalExpansion_of_classicalLace (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (hPlain : P < ∞) (hBubble : W < ∞) (hH : Hara.hDiagram 2 < ∞)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) : Hara.CriticalExpansion (coefficient criticalProbability) :=
  criticalExpansion_of_classicalSecondMoment hpc hIR hPlain hRev (diagramMajorant_finite hPlain hSmall hForw)
    (criticalCoefficient_secondMoment hPlain hBubble hH hSmall hForw hRev)

private theorem summable_with_secondMoment {lace : Sites → ℝ} (h : Hara.CriticalExpansion lace) :
    Summable (fun x => (1 + normsq x) * |lace x|) := by
  simpa only [add_mul, one_mul] using h.1.add h.2.1

private theorem latticeNorm_sq (x : Sites) : latticeNorm x ^ (2 : ℝ) = normsq x := by
  rw [Real.rpow_two]
  exact Real.sq_sqrt (normsq_nonneg x)

/-- [PROVED] The critical expansion gives the marked moments of Hara v3, Lemma 1.8(ii),
for total weight at most two. -/
theorem criticalExpansion_moment_le_two {lace : Sites → ℝ} (h : Hara.CriticalExpansion lace)
    {φ : ℝ} (hφ : φ ∈ Icc 0 2) : Hara.Moment lace φ := by
  unfold Hara.Moment
  refine (summable_with_secondMoment h).of_nonneg_of_le
    (fun x => mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (abs_nonneg _)) fun x => ?_
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  by_cases hx : latticeNorm x ≤ 1
  · exact (Real.rpow_le_one (Real.sqrt_nonneg _) hx hφ.1).trans (le_add_of_nonneg_right (normsq_nonneg x))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hφ.2).trans
      ((latticeNorm_sq x).le.trans (le_add_of_nonneg_left zero_le_one))

/-- [PROVED] The critical expansion gives the marked pointwise decay of Hara v3,
Lemma 1.7, for exponents at most one. -/
theorem criticalExpansion_decay_le_one {lace : Sites → ℝ} (h : Hara.CriticalExpansion lace)
    {a : ℝ} (ha : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Sites, |lace x| ≤ C * max 1 (latticeNorm x) ^ (-2 * a) := by
  let F (x : Sites) := (1 + normsq x) * |lace x|
  have hF : Summable F := summable_with_secondMoment h
  have hF₀ (x : Sites) : 0 ≤ F x := mul_nonneg (by positivity [normsq_nonneg x]) (abs_nonneg _)
  let C := 1 + ∑' x : Sites, F x
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hF₀)
  refine ⟨C, hC, fun x => ?_⟩
  let r := max 1 (latticeNorm x)
  have hr₁ : 1 ≤ r := le_max_left _ _
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hr₂ : r ^ (2 : ℝ) ≤ 1 + normsq x := by
    by_cases hx : latticeNorm x ≤ 1
    · simpa only [r, max_eq_left hx, Real.one_rpow] using le_add_of_nonneg_right (normsq_nonneg x)
    · simpa only [r, max_eq_right (le_of_not_ge hx), latticeNorm_sq] using
        le_add_of_nonneg_left (a := normsq x) (show (0 : ℝ) ≤ 1 by norm_num)
  have hb : r ^ (2 : ℝ) * |lace x| ≤ C :=
    (mul_le_mul_of_nonneg_right hr₂ (abs_nonneg _)).trans
      ((hF.le_tsum x (fun y _ => hF₀ y)).trans (le_add_of_nonneg_left zero_le_one))
  have hd := (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr (by simpa only [mul_comm] using hb)
  rw [div_eq_mul_inv, ← Real.rpow_neg hr.le] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)) hC.le)

end MSF10.ClassicalLace
