import MSF10.ClassicalLaceMarked

/-! Separated marks in the diagrams of Hara v3, Lemmas 1.7–1.8. -/

noncomputable section

namespace MSF10.ClassicalLace

open WP2 (Site)
open scoped Classical ENNReal

open private line from MSF10.ClassicalLaceDiagrams
open private line_swap beforeBond from MSF10.ClassicalLaceComparison
open private parallel parallel_swap parallel_triangle bubbleLine bubble_shift bubble_neg line_neg
  bubble_le_plain B1_le_parallel from MSF10.ClassicalLaceWeightedCuts
open private compose secondTypeLeg F₁ F₂ sum_bubble_sq parallel_flip prefixMass pointwiseCut_bound
  sumAtGap sumAtGap_compose TranslationInvariant rectangleLegs rectangleLegs_translation markedCut_mass
  from MSF10.ClassicalLaceMarked
open private square_chain_le from MSF10.Claim20Closing
open private weightedLine from MSF10.InputDefinitions
open private criticalSquareSup from MSF10.Statements
open private ForwardBounds ladderRatio ratio_le block_row_le prepend ρ F₁_shift F₂_shift
  shifted massAfter from MSF10.ClassicalLaceSecondMoment
open private ReverseBounds from MSF10.ClassicalLaceContinuity
open private tau_root from MSF10.Subcritical
open private spreadLaw_probability from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

private abbrev Sites := Site dd
private abbrev Ends := Sites × Sites
private abbrev Kernel := Ends → Ends → ℝ≥0∞
private abbrev P := BCHSS.plainTriangle pc
private abbrev S := criticalSquareSup

private theorem compose_assoc (K L M : Kernel) :
    compose (compose K L) M = compose K (compose L M) := by
  funext a b
  simp only [compose, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_comm

private theorem compose_le {K L K' L' : Kernel}
    (hK : ∀ a b, K a b ≤ K' a b) (hL : ∀ a b, L a b ≤ L' a b) (a b : Ends) :
    compose K L a b ≤ compose K' L' a b :=
  ENNReal.tsum_le_tsum fun c => mul_le_mul' (hK a c) (hL c b)

private def kernelPower (K : Kernel) : ℕ → Kernel
  | 0 => fun a b => if a = b then 1 else 0
  | n + 1 => compose K (kernelPower K n)

private theorem compose_power_zero (K L : Kernel) : compose (kernelPower K 0) L = L := by
  funext a b
  simp only [compose, kernelPower, ite_mul, one_mul, zero_mul, tsum_ite_eq']

private theorem compose_zero_power (K L : Kernel) : compose L (kernelPower K 0) = L := by
  funext a b
  simp only [compose, kernelPower, mul_ite, mul_one, mul_zero, tsum_ite_eq]

private theorem kernelPower_succ_right (K : Kernel) (n : ℕ) :
    kernelPower K (n + 1) = compose (kernelPower K n) K := by
  induction n with
  | zero =>
    change compose K (kernelPower K 0) = compose (kernelPower K 0) K
    rw [compose_power_zero, compose_zero_power]
  | succ n ih =>
    change compose K (kernelPower K (n+1)) = compose (compose K (kernelPower K n)) K
    rw [ih, compose_assoc]

private theorem kernelPower_zero_row (K : Kernel) (a : Ends) :
    (∑' b, kernelPower K 0 a b) = 1 := by
  simp only [kernelPower, tsum_ite_eq']

private theorem kernelPower_zero_col (K : Kernel) (b : Ends) :
    (∑' a, kernelPower K 0 a b) = 1 := by
  simp only [kernelPower, tsum_ite_eq]

private theorem compose_row_le {K L : Kernel} {k l : ℝ≥0∞}
    (hK : ∀ a, (∑' b, K a b) ≤ k) (hL : ∀ a, (∑' b, L a b) ≤ l) (a : Ends) :
    (∑' b, compose K L a b) ≤ k * l := by
  simp only [compose]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum fun c => mul_le_mul' le_rfl (hL c)).trans
    (by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' (hK a) le_rfl)

private theorem compose_col_le {K L : Kernel} {k l : ℝ≥0∞}
    (hK : ∀ b, (∑' a, K a b) ≤ k) (hL : ∀ b, (∑' a, L a b) ≤ l) (b : Ends) :
    (∑' a, compose K L a b) ≤ k * l := by
  simp only [compose]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right]
  exact (ENNReal.tsum_le_tsum fun c => mul_le_mul' (hK c) le_rfl).trans
    (by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl (hL b))

private theorem block_col_le (hRatio : ladderRatio ≤ 811 / 1000) (hRev : ReverseBounds) (b : Ends) :
    (∑' a : Ends, compose F₂ F₁ a b) ≤ ρ := by
  have h := hRev b 1
  simp only [List.replicate_succ, List.replicate_zero, criticalLadderMass_cons, criticalLadderMass_nil,
    mul_one, pow_one, criticalLadderBlock_true_none_pair] at h
  exact h.trans (ENNReal.ofReal_le_ofReal hRatio)

private theorem power_col_le {K : Kernel} {c : ℝ≥0∞} (h : ∀ b, (∑' a, K a b) ≤ c) (n : ℕ) :
    ∀ b, (∑' a, kernelPower K n a b) ≤ c ^ n := by
  induction n with
  | zero =>
    intro b
    rw [kernelPower_zero_col, pow_zero]
  | succ n ih =>
    intro b
    rw [kernelPower, pow_succ']
    exact compose_col_le h ih b

private theorem power_row_le {K : Kernel} {c : ℝ≥0∞} (h : ∀ a, (∑' b, K a b) ≤ c) (n : ℕ) :
    ∀ a, (∑' b, kernelPower K n a b) ≤ c ^ n := by
  induction n with
  | zero =>
    intro a
    rw [kernelPower_zero_row, pow_zero]
  | succ n ih =>
    intro a
    rw [kernelPower, pow_succ']
    exact compose_row_le h ih a

private theorem gap_bridge (n : ℕ) :
    compose (kernelPower (compose F₂ F₁) n) F₂ =
      compose F₂ (kernelPower (compose F₁ F₂) n) := by
  induction n with
  | zero => rw [compose_power_zero, compose_zero_power]
  | succ n ih =>
    rw [kernelPower, kernelPower, compose_assoc, ih]
    simp only [compose_assoc]

private abbrev erasedSecondType : Kernel := secondTypeLeg (fun _ => 1)

private theorem secondType_flip (g : Sites → ℝ≥0∞) (hg : ∀ x, g (-x) = g x) (a b : Ends) :
    secondTypeLeg g b.swap a.swap = secondTypeLeg g a b := by
  unfold secondTypeLeg
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases h : a.2 = b.1
  · rw [ite_eq_left h.symm, ite_eq_left h, h, show a.1 - b.2 = -(b.2 - a.1) by abel, hg]
    congr 1
    exact tsum_congr fun z => by ac_rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

private theorem rectangle_flip (a b : Ends) :
    BCHSS.B2Type pc false b.swap.1 b.swap.2 a.swap.1 a.swap.2 =
      BCHSS.B2Type pc false a.1 a.2 b.1 b.2 := by
  change line (b.1-b.2) * line (a.1-b.2) * line (a.2-b.1) * line (a.1-a.2) =
    line (a.2-a.1) * line (b.2-a.1) * line (b.1-a.2) * line (b.2-b.1)
  rw [line_swap b.1 b.2, line_swap a.1 b.2, line_swap a.2 b.1, line_swap a.1 a.2]
  ac_rfl

private theorem F₂_flip (a b : Ends) : F₂ b.swap a.swap = F₂ a b := by
  unfold F₂ BCHSS.B2
  rw [rectangle_flip]
  have h (c d : Ends) : BCHSS.B2Type pc true c.1 c.2 d.1 d.2 = secondTypeLeg line c d := by
    simp only [BCHSS.B2Type, ite_true, secondTypeLeg, line, mul_comm]
  simp only [h, secondType_flip line (fun x => congrArg ENNReal.ofReal (tau_even pc x))]

private theorem line_le_one (x : Sites) : line x ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal MeasureTheory.measureReal_le_one

private theorem F₂_row_le (a : Ends) : (∑' b : Ends, F₂ a b) ≤ P + P ^ 2 := by
  unfold F₂ BCHSS.B2
  rw [ENNReal.tsum_add]
  apply add_le_add
  · calc
      _ ≤ ∑' x : Sites, ∑' y : Sites, parallel a.swap (x,y) * line (y-x) := by
        rw [ENNReal.tsum_prod']
        refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
        have h := mul_le_mul' (line_le_one (a.2-a.1))
          (le_refl (line (y-a.1) * line (x-a.2) * line (y-x)))
        simp only [parallel, Prod.fst_swap, Prod.snd_swap]
        simpa only [BCHSS.B2Type, Bool.false_eq_true, ite_false, line, one_mul, mul_assoc, mul_comm,
          mul_left_comm] using h
      _ ≤ P := parallel_triangle a.swap
  · calc
      _ = ∑' y : Sites, ∑' z : Sites,
            (line (z-a.2) * line (a.1-z)) * (line (y-z) * line (y-a.1)) := by
        rw [ENNReal.tsum_prod']
        have h (x : Sites) : (∑' y : Sites, BCHSS.B2Type pc true a.1 a.2 x y) =
            if a.2 = x then ∑' y : Sites, BCHSS.B2Type pc true a.1 a.2 a.2 y else 0 := by
          by_cases hx : a.2 = x
          · simp [hx]
          · simp [BCHSS.B2Type, hx]
        rw [tsum_congr h, tsum_ite_eq']
        simp only [BCHSS.B2Type, ite_true, ← ENNReal.tsum_mul_right, line, mul_assoc]
      _ ≤ P ^ 2 := by
        rw [ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left, bubble_shift]
        calc
          _ ≤ ∑' z : Sites, (line (z-a.2) * line (a.1-z)) * P :=
            ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl (bubble_le_plain _)
          _ ≤ P ^ 2 := by
            rw [ENNReal.tsum_mul_right, pow_two]
            simp_rw [line_swap a.1]
            rw [bubble_shift]
            exact mul_le_mul' (bubble_le_plain _) le_rfl

private theorem F₂_col_le (b : Ends) : (∑' a : Ends, F₂ a b) ≤ P + P ^ 2 := by
  rw [← (Equiv.prodComm Sites Sites).tsum_eq (fun a : Ends => F₂ a b)]
  exact (tsum_congr fun a : Ends => F₂_flip b.swap a).le.trans (F₂_row_le b.swap)

private theorem mul_le_add_squares (u v : ℝ≥0∞) : u * v ≤ u ^ 2 + v ^ 2 := by
  rcases le_total u v with h | h
  · exact (mul_le_mul' h le_rfl).trans (by simp only [pow_two]; exact le_add_left le_rfl)
  · exact (mul_le_mul' le_rfl h).trans (by simp only [pow_two]; exact le_add_right le_rfl)

private theorem sum_square_mixture {I J : Type*} (w : I → ℝ≥0∞) (f : I → J → ℝ≥0∞)
    {C : ℝ≥0∞} (hf : ∀ i, (∑' j, f i j ^ 2) ≤ C) :
    (∑' j, (∑' i, w i * f i j) ^ 2) ≤ (∑' i, w i) ^ 2 * (C + C) := by
  calc
    _ = ∑' i, ∑' k, (w i * w k) * ∑' j, f i j * f k j := by
      simp only [pow_two, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro i
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun k => tsum_congr fun j => by ac_rfl
    _ ≤ ∑' i, ∑' k, (w i * w k) * (C + C) := by
      refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_
      refine (ENNReal.tsum_le_tsum fun j => mul_le_add_squares (f i j) (f k j)).trans ?_
      rw [ENNReal.tsum_add]
      exact add_le_add (hf i) (hf k)
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]

private theorem compose_square_bound (K L M : Kernel) (a b : Ends) (k l m : ℝ≥0∞)
    (hK : (∑' x, K a x ^ 2) ≤ k) (hM : (∑' y, M y b ^ 2) ≤ m)
    (hrow : ∀ x, (∑' y, L x y) ≤ l) (hcol : ∀ y, (∑' x, L x y) ≤ l) :
    compose K (compose L M) a b ≤ (k + m) * l := by
  calc
    _ = ∑' x : Ends, ∑' y : Ends, (K a x * M y b) * L x y := by
      simp only [compose, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun x => tsum_congr fun y => by ac_rfl
    _ ≤ ∑' x : Ends, ∑' y : Ends, (K a x ^ 2 + M y b ^ 2) * L x y :=
      ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y =>
        mul_le_mul' (mul_le_add_squares _ _) le_rfl
    _ = (∑' x : Ends, K a x ^ 2 * ∑' y : Ends, L x y) +
        (∑' y : Ends, M y b ^ 2 * ∑' x : Ends, L x y) := by
      simp only [add_mul, ENNReal.tsum_add, ENNReal.tsum_mul_left]
      congr 1
      rw [← ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left]
    _ ≤ (k + m) * l := by
      rw [add_mul]
      exact add_le_add
        ((ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (hrow x)).trans
          (by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' hK le_rfl))
        ((ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (hcol y)).trans
          (by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' hM le_rfl))

private def endWeight (a c : Ends) : ℝ≥0∞ :=
  line (c.1-a.2) * line (c.2-c.1) * bubbleLine (c.2-a.1)

private def endTail (c b : Ends) : ℝ≥0∞ :=
  line (b.1-c.1) * bubbleLine (b.2-c.2)

private def erasedEnd : Kernel := compose (compose parallel erasedSecondType) parallel

private theorem parallel_erased (a : Ends) (v y : Sites) :
    compose parallel erasedSecondType a (v,y) =
      ∑' z : Sites, line (v-a.2) * line (z-v) * bubbleLine (z-a.1) * line (y-z) := by
  simp only [compose, ENNReal.tsum_prod', parallel, secondTypeLeg, one_mul, mul_ite, mul_zero]
  rw [show (∑' u : Sites, ∑' w : Sites, if w = v then line (u-a.1) * line (w-a.2) *
          ∑' z : Sites, line (z-v) * line (u-z) * line (y-z) else 0) =
      ∑' u : Sites, line (u-a.1) * line (v-a.2) * ∑' z : Sites, line (z-v) * line (u-z) * line (y-z) from
    tsum_congr fun u => tsum_ite_eq v _]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [← bubble_shift a.1 z]
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun _ => by simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem erasedEnd_apply (a b : Ends) :
    erasedEnd a b = ∑' c : Ends, endWeight a c * endTail c b := by
  change (∑' c : Ends, compose parallel erasedSecondType a c * parallel c b) = _
  simp only [ENNReal.tsum_prod', endWeight, endTail, parallel_erased]
  refine tsum_congr fun v => ?_
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [← bubble_shift z b.2]
  simp only [← ENNReal.tsum_mul_left, parallel]
  exact tsum_congr fun y => by
    rw [line_swap b.2 y]
    simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem endWeight_mass (a : Ends) : (∑' c, endWeight a c) ≤ S := by
  rw [ENNReal.tsum_prod']
  unfold endWeight
  rw [← (Equiv.addRight a.2).tsum_eq]
  refine (tsum_congr fun v => ?_).le.trans (square_chain_le (a.1-a.2))
  rw [← (Equiv.addRight a.2).tsum_eq]
  refine tsum_congr fun z => ?_
  change line (v+a.2-a.2) * line (z+a.2-(v+a.2)) * bubbleLine (z+a.2-a.1) =
    line v * line (z-v) * bubbleLine (a.1-a.2-z)
  rw [add_sub_cancel_right, add_sub_add_right_eq_sub,
    show z+a.2-a.1 = -(a.1-a.2-z) by abel, bubble_neg]

private theorem endTail_square (c : Ends) : (∑' b, endTail c b ^ 2) ≤ P * S := by
  simp only [ENNReal.tsum_prod', endTail, mul_pow, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have h₁ : (∑' x : Sites, line (x-c.1) ^ 2) ≤ P := by
    simp only [pow_two, bubble_shift]
    exact bubble_le_plain _
  have h₂ : (∑' y : Sites, bubbleLine (y-c.2) ^ 2) ≤ S := by
    rw [← (Equiv.addRight c.2).tsum_eq]
    change (∑' y : Sites, bubbleLine (y+c.2-c.2) ^ 2) ≤ S
    simpa only [add_sub_cancel_right] using sum_bubble_sq
  exact mul_le_mul' h₁ h₂

private abbrev endConstant : ℝ≥0∞ := S ^ 2 * (P * S + P * S)

private theorem erasedEnd_row_square (a : Ends) : (∑' b, erasedEnd a b ^ 2) ≤ endConstant := by
  simp only [erasedEnd_apply]
  exact (sum_square_mixture (endWeight a) endTail endTail_square).trans
    (mul_le_mul' (pow_le_pow_left' (endWeight_mass a) 2) le_rfl)

private theorem erasedEnd_flip (a b : Ends) : erasedEnd b.swap a.swap = erasedEnd a b := by
  simp only [erasedEnd, compose, ← ENNReal.tsum_mul_right]
  rw [← (Equiv.prodComm Sites Sites).tsum_eq
    (fun c : Ends => ∑' d : Ends, parallel b.swap d * erasedSecondType d c * parallel c a.swap)]
  refine (tsum_congr fun c : Ends => ((Equiv.prodComm Sites Sites).tsum_eq
    (fun d : Ends => parallel b.swap d * erasedSecondType d c.swap * parallel c.swap a.swap)).symm).trans ?_
  refine ENNReal.tsum_comm.trans (tsum_congr fun d : Ends => tsum_congr fun c : Ends => ?_)
  change parallel b.swap d.swap * erasedSecondType d.swap c.swap * parallel c.swap a.swap =
    parallel a c * erasedSecondType c d * parallel d b
  simp only [parallel_swap, parallel_flip b d, parallel_flip c a, erasedSecondType,
    secondType_flip (fun _ => (1 : ℝ≥0∞)) (fun _ => rfl)]
  ac_rfl

private theorem erasedEnd_col_square (b : Ends) : (∑' a, erasedEnd a b ^ 2) ≤ endConstant := by
  rw [← (Equiv.prodComm Sites Sites).tsum_eq (fun a : Ends => erasedEnd a b ^ 2)]
  exact (tsum_congr fun a : Ends => congrArg (· ^ 2) (erasedEnd_flip b.swap a)).le.trans
    (erasedEnd_row_square b.swap)

private abbrev erasedWithBonds : Kernel := compose (compose F₁ erasedSecondType) F₁

private theorem erasedWithBonds_le (a b : Ends) : erasedWithBonds a b ≤ 20 ^ 2 * erasedEnd a b := by
  refine (compose_le (fun c d => compose_le B1_le_parallel (fun _ _ => le_rfl) c d) B1_le_parallel a b).trans_eq ?_
  simp only [compose, erasedEnd, pow_two, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun c => tsum_congr fun d => by ac_rfl

private theorem erasedWithBonds_row_square (a : Ends) :
    (∑' b, erasedWithBonds a b ^ 2) ≤ 20 ^ 4 * endConstant := by
  refine (ENNReal.tsum_le_tsum fun b => pow_le_pow_left' (erasedWithBonds_le a b) 2).trans ?_
  rw [show (20 : ℝ≥0∞) ^ 4 = (20 ^ 2) ^ 2 by rw [← pow_mul]]
  simp only [mul_pow, ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (erasedEnd_row_square a)

private theorem erasedWithBonds_col_square (b : Ends) :
    (∑' a, erasedWithBonds a b ^ 2) ≤ 20 ^ 4 * endConstant := by
  refine (ENNReal.tsum_le_tsum fun a => pow_le_pow_left' (erasedWithBonds_le a b) 2).trans ?_
  rw [show (20 : ℝ≥0∞) ^ 4 = (20 ^ 2) ^ 2 by rw [← pow_mul]]
  simp only [mul_pow, ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (erasedEnd_col_square b)

private theorem erasedWithRightBond_col_square (b : Ends) :
    (∑' a, compose erasedSecondType F₁ a b ^ 2) ≤ 20 ^ 4 * endConstant := by
  have h (a : Ends) : compose erasedSecondType F₁ a b ≤ 20 ^ 2 * erasedEnd a b := by
    calc
      _ ≤ 20 * compose erasedSecondType parallel a b := by
        refine (compose_le (fun _ _ => le_rfl) B1_le_parallel a b).trans_eq ?_
        simp only [compose, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun _ => by ac_rfl
      _ ≤ 20 ^ 2 * erasedEnd a b := by
        rw [pow_two]
        refine mul_le_mul' (by norm_num) ?_
        rw [erasedEnd, compose_assoc]
        have h := ENNReal.le_tsum
          (f := fun c : Ends => parallel a c * compose erasedSecondType parallel c b) a
        simpa only [compose, parallel, sub_self, line, tau_root, ENNReal.ofReal_one, one_mul] using h
  refine (ENNReal.tsum_le_tsum fun a => pow_le_pow_left' (h a) 2).trans ?_
  rw [show (20 : ℝ≥0∞) ^ 4 = (20 ^ 2) ^ 2 by rw [← pow_mul]]
  simp only [mul_pow, ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (erasedEnd_col_square b)

private def erasedSecondTypeCut (r : ℕ) : Kernel :=
  compose erasedWithBonds (compose (kernelPower (compose F₂ F₁) r) (compose erasedSecondType F₁))

private abbrev erasedEndBound : ℝ≥0∞ := 20 ^ 4 * endConstant

private abbrev erasedConstant : ℝ≥0∞ :=
  (erasedEndBound + erasedEndBound) * (1 + (P + P ^ 2))

/-- [PROVED] The two erased second-type loops retain their adjacent bonds. The square
supremum bounds the sum of squares at each end, and the intact middle has both a
forward row bound and a reverse column bound. This is the middle cut of Hara v3,
Lemma 1.7, §3.5, (3.16) and Figure 5(d), for two second-type loops. -/
theorem erasedSecondTypeCut_le
    (hRatio : ladderRatio ≤ 811 / 1000) (hForw : ForwardBounds) (hRev : ReverseBounds)
    (r : ℕ) (a b : Ends) :
    erasedSecondTypeCut r a b ≤ erasedConstant * ρ ^ (r - 1) := by
  let C := erasedEndBound
  cases r with
  | zero =>
    unfold erasedSecondTypeCut
    have h := compose_square_bound erasedWithBonds (kernelPower (compose F₂ F₁) 0)
      (compose erasedSecondType F₁) a b C 1 C (erasedWithBonds_row_square a)
      (erasedWithRightBond_col_square b)
      (fun a => (kernelPower_zero_row _ a).le) (fun b => (kernelPower_zero_col _ b).le)
    calc
      _ ≤ (C + C) * 1 := h
      _ ≤ (C + C) * (1 + (P + P ^ 2)) := mul_le_mul' le_rfl (le_add_right le_rfl)
      _ = _ := by rw [Nat.zero_sub, pow_zero, mul_one]
  | succ n =>
    let M := compose (kernelPower (compose F₂ F₁) n) F₂
    have hrow : ∀ a, (∑' b, M a b) ≤ (P + P ^ 2) * ρ ^ n := by
      dsimp only [M]
      rw [gap_bridge]
      apply compose_row_le F₂_row_le
      apply power_row_le
      intro a
      simpa only [criticalLadderBlock_false_none_pair, compose] using block_row_le hRatio hForw a
    have hcol : ∀ b, (∑' a, M a b) ≤ (P + P ^ 2) * ρ ^ n := by
      intro b
      rw [mul_comm]
      exact compose_col_le (power_col_le (block_col_le hRatio hRev) n) F₂_col_le b
    have hsplit : erasedSecondTypeCut (n+1) = compose erasedWithBonds (compose M erasedWithBonds) := by
      unfold erasedSecondTypeCut
      rw [kernelPower_succ_right]
      simp only [M, erasedWithBonds, compose_assoc]
    rw [hsplit, Nat.add_sub_cancel]
    calc
      _ ≤ (C + C) * ((P + P ^ 2) * ρ ^ n) :=
        compose_square_bound _ _ _ a b C _ C (erasedWithBonds_row_square a)
          (erasedWithBonds_col_square b) hrow hcol
      _ ≤ (C + C) * ((1 + (P + P ^ 2)) * ρ ^ n) :=
        mul_le_mul' le_rfl (mul_le_mul' (le_add_left le_rfl) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

/-- [PROVED] The constant in the two-erasure bound is finite under the ordinary
triangle and square bounds. -/
theorem erasedSecondType_constant_finite (hP : P < ∞) (hS : S < ∞) : erasedConstant < ∞ := by
  have hEnd : erasedEndBound < ∞ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hS)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hP hS, ENNReal.mul_lt_top hP hS⟩))
  apply ENNReal.mul_lt_top
  · exact ENNReal.add_lt_top.mpr ⟨hEnd, hEnd⟩
  · exact ENNReal.add_lt_top.mpr ⟨by norm_num, ENNReal.add_lt_top.mpr ⟨hP, ENNReal.pow_lt_top hP⟩⟩

/-- [PROVED] The outer forward and reverse runs retain their geometric powers
when the two erased second-type loops and the middle run are inserted. -/
theorem erasedSecondType_pointwise
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) (i r j : ℕ) (x : Sites) :
    (∑' a : Ends, prefixMass i a * prepend (erasedSecondTypeCut r) (beforeBond j) a x) ≤
      P ^ 2 * erasedConstant * ρ ^ (i + (r - 1) + j) := by
  have h := ratio_le hSmall
  refine (pointwiseCut_bound _ _ (erasedSecondTypeCut_le h hForw hRev r)
    h hForw hRev i j x).trans_eq ?_
  change P ^ 2 * (erasedConstant * ρ ^ (r - 1)) * ρ ^ (i + j) = _
  simp only [pow_add]
  ac_rfl

private theorem compose_translation {K L : Kernel}
    (hK : TranslationInvariant K) (hL : TranslationInvariant L) :
    TranslationInvariant (compose K L) := by
  intro s a b
  unfold compose
  let e : Ends ≃ Ends := Equiv.prodCongr (Equiv.addRight s) (Equiv.addRight s)
  rw [← e.tsum_eq]
  exact tsum_congr fun c => by
    change K (a.1+s,a.2+s) (c.1+s,c.2+s) * L (c.1+s,c.2+s) (b.1+s,b.2+s) = _
    rw [hK, hL]

private theorem power_translation {K : Kernel} (hK : TranslationInvariant K) (n : ℕ) :
    TranslationInvariant (kernelPower K n) := by
  induction n with
  | zero =>
    intro s a b
    simp only [kernelPower, Prod.ext_iff, add_right_cancel_iff]
  | succ n ih => exact compose_translation hK ih

private theorem F₁_translation : TranslationInvariant F₁ := by
  intro t a b
  simpa only [shifted, sub_neg_eq_add] using F₁_shift a b (-t)

private theorem F₂_translation : TranslationInvariant F₂ := by
  intro t a b
  simpa only [shifted, sub_neg_eq_add] using F₂_shift a b (-t)

private theorem sumAtGap_col {K : Kernel} (hK : TranslationInvariant K) (d : Sites) :
    (∑' e : Sites, sumAtGap K (0,e) d) = ∑' a : Ends, K a (0,d) := by
  rw [ENNReal.tsum_prod']
  unfold sumAtGap
  rw [ENNReal.tsum_comm]
  rw [← (Equiv.neg Sites).tsum_eq (fun t => ∑' e : Sites, K (t,e) (0,d))]
  refine tsum_congr fun w => ?_
  change (∑' e : Sites, K (0,e) (w,w+d)) = ∑' e : Sites, K (-w,e) (0,d)
  rw [← (Equiv.addRight (-w)).tsum_eq (fun e => K (-w,e) (0,d))]
  refine tsum_congr fun e => ?_
  change K (0,e) (w,w+d) = K (-w,e + -w) (0,d)
  have h := hK (-w) (0,e) (w,w+d)
  simpa only [zero_add, add_neg_cancel, add_right_comm w d (-w)] using h.symm

private theorem sumAtGap_compose_le {K L : Kernel} {k l : ℝ≥0∞}
    (hL : TranslationInvariant L) (hK : ∀ a d, sumAtGap K a d ≤ k)
    (hcol : ∀ b, (∑' a, L a b) ≤ l) (a : Ends) (d : Sites) :
    sumAtGap (compose K L) a d ≤ k * l := by
  rw [sumAtGap_compose _ _ hL]
  refine (ENNReal.tsum_le_tsum fun e => mul_le_mul' (hK a e) le_rfl).trans ?_
  rw [ENNReal.tsum_mul_left, sumAtGap_col hL]
  exact mul_le_mul' le_rfl (hcol _)

private theorem weightedLine_zero_le_one (γ : ℝ) : weightedLine γ (0 : Sites) ≤ 1 := by
  have h : latticeNorm (0 : Sites) = 0 := by simp [latticeNorm]
  by_cases hγ : γ = 0
  · simp [weightedLine, hγ, tau_root]
  · simp [weightedLine, h, Real.zero_rpow hγ]

private theorem weightedTriangle_total (γ : ℝ) (d : Sites) :
    (∑' x : Sites, ∑' y : Sites, line x * weightedLine γ (y-x) * line (d-y)) ≤
      1 + Hara.triangle 0 γ := by
  let F (x y : Sites) := line x * weightedLine γ (y-x) * line (d-y)
  let Z (x y : Sites) : ℝ≥0∞ := if x = 0 then if y = 0 then 1 else 0 else 0
  let G (x y : Sites) := if x = 0 ∧ y = 0 ∧ d = 0 then 0 else F x y
  calc
    _ ≤ ∑' x : Sites, ∑' y : Sites, (Z x y + G x y) := by
      refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
      change F x y ≤ Z x y + G x y
      by_cases h : x = 0 ∧ y = 0 ∧ d = 0
      · rcases h with ⟨rfl, rfl, rfl⟩
        simpa only [F, G, Z, sub_self, line, tau_root, ENNReal.ofReal_one, one_mul, mul_one, ite_true,
          and_self, add_zero] using weightedLine_zero_le_one γ
      · exact le_add_left (by simp only [G, ite_eq_right h, le_rfl])
    _ = 1 + ∑' x : Sites, ∑' y : Sites, G x y := by
      simp only [ENNReal.tsum_add]
      congr 1
      simp only [Z]
      have h (x : Sites) : (∑' y : Sites, if x = 0 then if y = 0 then (1 : ℝ≥0∞) else 0 else 0) =
          if x = 0 then 1 else 0 := by
        by_cases hx : x = 0 <;> simp [hx, tsum_ite_eq]
      simp only [h, tsum_ite_eq]
    _ ≤ _ := by
      apply add_le_add le_rfl
      unfold Hara.triangle
      exact le_iSup_of_le d (by simp only [G, F, haraWeightedLine_zero]; rfl)

private abbrev markedRectangle (γ : ℝ) : Kernel := rectangleLegs line (weightedLine γ)

private theorem markedRectangle_col_le (γ : ℝ) (c : Ends) :
    (∑' a, markedRectangle γ a c) ≤ line (c.2-c.1) * (1 + Hara.triangle 0 γ) := by
  calc
    _ = line (c.2-c.1) * ∑' x : Sites, ∑' y : Sites,
        line x * weightedLine γ (y-x) * line ((c.2-c.1)-y) := by
      simp only [ENNReal.tsum_prod', rectangleLegs, ← ENNReal.tsum_mul_left]
      change (∑' u : Sites, ∑' v : Sites, line (v-u) *
        (line (c.1-v) * weightedLine γ (c.2-u)) * line (c.2-c.1)) = _
      rw [ENNReal.tsum_comm]
      rw [← (Equiv.addLeft c.1).tsum_eq]
      refine tsum_congr fun x => ?_
      let e : Sites ≃ Sites := (Equiv.neg Sites).trans (Equiv.addLeft (x+c.2))
      rw [← e.tsum_eq]
      refine tsum_congr fun y => ?_
      change line (c.1+x-(x+c.2 + -y)) *
          (line (c.1-(c.1+x)) * weightedLine γ (c.2-(x+c.2 + -y))) * line (c.2-c.1) = _
      rw [show c.1+x-(x+c.2 + -y) = y-(c.2-c.1) by abel,
        line_swap y (c.2-c.1), show c.1-(c.1+x) = -x by abel, line_neg,
        show c.2-(x+c.2 + -y) = y-x by abel]
      simp only [mul_comm, mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl (weightedTriangle_total γ _)

private theorem markedRectangleWithBond_col_le (γ : ℝ) (b : Ends) :
    (∑' a, compose (markedRectangle γ) F₁ a b) ≤ 20 * ((1 + Hara.triangle 0 γ) * P) := by
  unfold compose
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right]
  calc
    _ ≤ ∑' c : Ends, (line (c.2-c.1) * (1 + Hara.triangle 0 γ)) * (20 * parallel b c) := by
      refine ENNReal.tsum_le_tsum fun c => mul_le_mul' (markedRectangle_col_le γ c) ?_
      rw [← parallel_flip c b]
      exact B1_le_parallel c b
    _ = 20 * ((1 + Hara.triangle 0 γ) * ∑' c : Ends, parallel b c * line (c.2-c.1)) := by
      simp only [← ENNReal.tsum_mul_left]
      exact tsum_congr fun c => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (by simpa only [ENNReal.tsum_prod'] using parallel_triangle b))

private def secondTypeMarkedWithBonds (β : ℝ) : Kernel :=
  compose (compose F₁ (secondTypeLeg (weightedLine β))) F₁

private theorem secondTypeMarkedWithBonds_slice (β : ℝ) (a : Ends) (d : Sites) :
    sumAtGap (secondTypeMarkedWithBonds β) a d ≤ 20 ^ 2 * Hara.hDiagram β := by
  calc
    _ ≤ sumAtGap (compose (compose (fun a b => 20 * parallel a b) (secondTypeLeg (weightedLine β)))
        (fun a b => 20 * parallel a b)) a d :=
      ENNReal.tsum_le_tsum fun w => compose_le
        (fun b c => compose_le B1_le_parallel (fun _ _ => le_rfl) b c) B1_le_parallel a (w,w+d)
    _ = 20 ^ 2 * sumAtGap (compose (compose parallel (secondTypeLeg (weightedLine β))) parallel) a d := by
      simp only [sumAtGap, compose, pow_two, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (weightedSecondType_cut β a d)

private def separatedMarkedCut (β γ : ℝ) (r : ℕ) : Kernel :=
  compose (secondTypeMarkedWithBonds β)
    (compose (kernelPower (compose F₂ F₁) r) (compose (markedRectangle γ) F₁))

/-- [PROVED] A marked second-type loop and a later marked rectangular loop
retain the common translation at the two cuts. The middle uses the reverse
column bound, and the right cut costs the triangle weighted on one leg.
This placement occurs in Hara v3, Lemma 1.8(ii), §3.4, (3.14)–(3.15). -/
theorem separatedSecondTypeRectangle_mass (β γ : ℝ)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) (i r j : ℕ) :
    massAfter (prefixMass i) (prepend (separatedMarkedCut β γ r) (beforeBond j)) ≤
      P ^ 2 * (20 ^ 2 * Hara.hDiagram β * (20 * ((1 + Hara.triangle 0 γ) * P))) * ρ ^ (i+r+j) := by
  have h := ratio_le hSmall
  have hTrans := compose_translation (power_translation (compose_translation F₂_translation F₁_translation) r)
    (compose_translation (rectangleLegs_translation line (weightedLine γ)) F₁_translation)
  have hCut (a : Ends) (d : Sites) :
      sumAtGap (separatedMarkedCut β γ r) a d ≤
        (20 ^ 2 * Hara.hDiagram β) * (ρ ^ r * (20 * ((1 + Hara.triangle 0 γ) * P))) :=
    sumAtGap_compose_le hTrans (secondTypeMarkedWithBonds_slice β)
      (compose_col_le (power_col_le (block_col_le h hRev) r) (markedRectangleWithBond_col_le γ)) a d
  refine (markedCut_mass _ _ hCut h hForw hRev i j).trans_eq ?_
  change P ^ 2 * ((20 ^ 2 * Hara.hDiagram β) * (ρ ^ r * (20 * ((1 + Hara.triangle 0 γ) * P)))) *
    ρ ^ (i+j) = _
  simp only [pow_add]
  ac_rfl

end MSF10.ClassicalLace
