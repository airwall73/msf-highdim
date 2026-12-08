import MSF10.ClassicalLaceSecondMoment

/-! Two marked legs in the classical lace diagrams of Hara v3, Lemmas 1.7–1.8.
The displacement between the two sites at a cut is kept fixed when the
common translation of the sites is summed. -/

noncomputable section

namespace MSF10.ClassicalLace

open Set
open WP2 (Site)
open scoped Classical ENNReal

open private line triangle incomingTriangle_mass from MSF10.ClassicalLaceDiagrams
open private line_neg bubbleLine bubble_neg bubble_le_plain triangle_chain_le
  parallel B1_le_parallel parallel_triangle bubble_shift from MSF10.ClassicalLaceWeightedCuts
open private line_swap from MSF10.ClassicalLaceComparison
open private beforeBond from MSF10.ClassicalLaceComparison
open private advance advance_block_mass advance_slice_le beforeBond_mass_le block_row_le
  ForwardBounds ladderRatio massAfter massAfter_prepend massAfter_shifted_le prepend
  ratio_le shifted beforeBond_shift ρ from MSF10.ClassicalLaceSecondMoment
open private ReverseBounds from MSF10.ClassicalLaceContinuity
open private weightedLine from MSF10.InputDefinitions
open private econv from MSF10.OdeBlock
open private tau_root tau_nonneg from MSF10.Subcritical
open private critical_tau_not_summable from MSF10.Summability
open private criticalSquareSup from MSF10.Statements
open private square_chain_le tsum_diagram_swap from MSF10.Claim20Closing

private abbrev Sites := Site dd
private abbrev Ends := Sites × Sites
private abbrev Kernel := Ends → Ends → ℝ≥0∞
private abbrev P := BCHSS.plainTriangle pc

private def gap (b : Ends) : Sites := b.2 - b.1

private def sumAtGap (K : Kernel) (a : Ends) (d : Sites) : ℝ≥0∞ :=
  ∑' w : Sites, K a (w, w + d)

private def compose (K L : Kernel) (a b : Ends) : ℝ≥0∞ :=
  ∑' c : Ends, K a c * L c b

private def TranslationInvariant (K : Kernel) : Prop :=
  ∀ (s : Sites) (a b : Ends), K (a.1 + s, a.2 + s) (b.1 + s, b.2 + s) = K a b

private def gapCoordinates : Sites × Sites ≃ Ends where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, gap p)
  left_inv p := by simp [gap]
  right_inv p := by simp [gap]

private theorem sumAtGap_of_translation {K : Kernel} (hK : TranslationInvariant K)
    (a : Ends) (d : Sites) : sumAtGap K a d = sumAtGap K (0, gap a) d := by
  unfold sumAtGap
  rw [← (Equiv.addRight a.1).tsum_eq (fun w : Sites => K a (w, w+d))]
  refine tsum_congr fun w => ?_
  change K a (w+a.1, w+a.1+d) = K (0, gap a) (w,w+d)
  have h := hK a.1 (0, gap a) (w,w+d)
  simpa only [gap, Prod.fst, Prod.snd, zero_add, sub_add_cancel, add_right_comm w d a.1] using h

private theorem sumAtGap_compose (K L : Kernel) (hL : TranslationInvariant L)
    (a : Ends) (d : Sites) :
    sumAtGap (compose K L) a d = ∑' e : Sites, sumAtGap K a e * sumAtGap L (0,e) d := by
  unfold sumAtGap compose
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  change (∑' c : Ends, K a c * sumAtGap L c d) = _
  rw [tsum_congr fun c => congrArg (K a c * ·) (sumAtGap_of_translation hL c d)]
  rw [← gapCoordinates.tsum_eq (fun c : Ends => K a c * sumAtGap L (0, gap c) d)]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  refine tsum_congr fun e => ?_
  change (∑' w : Sites, K a (w,w+e) * sumAtGap L (0, w+e-w) d) = _
  simp only [add_sub_cancel_left, ENNReal.tsum_mul_right]
  rfl

private def parallelLegs (f g : Sites → ℝ≥0∞) (a b : Ends) : ℝ≥0∞ :=
  f (b.1 - a.1) * g (b.2 - a.2)

private def rectangleLegs (f g : Sites → ℝ≥0∞) (a b : Ends) : ℝ≥0∞ :=
  line (gap a) * (f (b.1 - a.2) * g (b.2 - a.1)) * line (gap b)

private def secondTypeLeg (g : Sites → ℝ≥0∞) (a b : Ends) : ℝ≥0∞ :=
  if a.2 = b.1 then
    g (b.2 - a.1) * ∑' z : Sites, line (z - b.1) * line (a.1 - z) * line (b.2 - z)
  else 0

private def EvenLine (f : Sites → ℝ≥0∞) : Prop := ∀ x, f (-x) = f x

private theorem even_weightedLine (β : ℝ) : EvenLine (weightedLine β) := by
  intro x
  simp [weightedLine, tau_even, latticeNorm, Pi.neg_apply]

private theorem parallelLegs_translation (f g : Sites → ℝ≥0∞) :
    TranslationInvariant (parallelLegs f g) := by
  intro s a b
  simp only [parallelLegs, add_sub_add_right_eq_sub]

private theorem rectangleLegs_translation (f g : Sites → ℝ≥0∞) :
    TranslationInvariant (rectangleLegs f g) := by
  intro s a b
  simp only [rectangleLegs, gap, add_sub_add_right_eq_sub]

private theorem secondTypeLeg_translation (g : Sites → ℝ≥0∞) :
    TranslationInvariant (secondTypeLeg g) := by
  intro s a b
  simp only [secondTypeLeg, add_right_cancel_iff, add_sub_add_right_eq_sub]
  split_ifs with h
  · congr 1
    rw [← (Equiv.addRight s).tsum_eq]
    exact tsum_congr fun z => by
      change line (z+s-(b.1+s)) * line (a.1+s-(z+s)) * line (b.2+s-(z+s)) = _
      simp only [add_sub_add_right_eq_sub]
  · rfl

private theorem sum_product_shift (f g : Sites → ℝ≥0∞) (hg : EvenLine g) (a b : Sites) :
    (∑' w : Sites, f (w - a) * g (w - b)) = econv g f (b-a) := by
  rw [← (Equiv.addRight a).tsum_eq (fun w : Sites => f (w-a) * g (w-b))]
  refine tsum_congr fun w => ?_
  change f (w+a-a) * g (w+a-b) = g (b-a-w) * f w
  rw [add_sub_cancel_right, show w+a-b = -(b-a-w) by abel, hg, mul_comm]

private theorem sumAtGap_parallel (f g : Sites → ℝ≥0∞) (hg : EvenLine g) (a : Ends) (d : Sites) :
    sumAtGap (parallelLegs f g) a d = econv g f (gap a - d) := by
  unfold sumAtGap parallelLegs gap
  rw [show a.2-a.1-d = a.2-d-a.1 by abel]
  simpa only [sub_sub_eq_add_sub] using sum_product_shift f g hg a.1 (a.2-d)

private theorem sumAtGap_rectangle (f g : Sites → ℝ≥0∞) (hg : EvenLine g) (a : Ends) (d : Sites) :
    sumAtGap (rectangleLegs f g) a d =
      line (gap a) * econv g f (-(gap a) - d) * line d := by
  unfold sumAtGap rectangleLegs
  simp only [gap, add_sub_cancel_left, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rw [show -(a.2-a.1)-d = a.1-d-a.2 by abel]
  congr 2
  simpa only [sub_sub_eq_add_sub] using sum_product_shift f g hg a.2 (a.1-d)

private theorem sumAtGap_parallel_line (a : Ends) (d : Sites) :
    sumAtGap (parallelLegs line line) a d = bubbleLine (gap a - d) :=
  sumAtGap_parallel line line line_neg a d

private theorem sumAtGap_secondTypeLeg (g : Sites → ℝ≥0∞) (e d : Sites) :
    sumAtGap (secondTypeLeg g) (0,e) d =
      g (e+d) * ∑' z : Sites, line (z-e) * line z * line (e+d-z) := by
  unfold sumAtGap secondTypeLeg
  simp only [sub_zero, zero_sub, line_neg]
  simpa only [eq_comm] using (tsum_ite_eq e (fun w : Sites =>
    g (w+d) * ∑' z : Sites, line (z-w) * line z * line (w+d-z)))

private theorem sum_gap_triangle (a : Ends) :
    (∑' e : Sites, sumAtGap (parallelLegs line line) a e * line e) ≤ P := by
  simp only [sumAtGap_parallel_line, mul_comm (bubbleLine _) (line _)]
  exact triangle_chain_le (gap a)

private theorem sum_gap_triangle' (d : Sites) : (∑' e : Sites, line e * bubbleLine (e-d)) ≤ P := by
  refine (tsum_congr fun e => ?_).le.trans (triangle_chain_le d)
  rw [show e-d = -(d-e) by abel, bubble_neg]

private theorem weighted_bubble_at (β γ : ℝ) (d : Sites) :
    econv (weightedLine γ) (weightedLine β) d ≤ Hara.bubble β γ := by
  unfold Hara.bubble econv
  rw [tsum_congr fun _ => mul_comm _ _]
  exact le_iSup (fun b : Sites => ∑' w : Sites, weightedLine β w * weightedLine γ (b-w)) d

private theorem integrated_hDiagram (β : ℝ) (a b : Sites) :
    (∑' z : Sites, ∑' e : Sites, ∑' x : Sites,
      line z * line (e-z) * line (x-z) * weightedLine β x * bubbleLine (a-e) * bubbleLine (x+b-e)) ≤
      Hara.hDiagram β := by
  unfold Hara.hDiagram
  refine le_iSup_of_le a (le_iSup_of_le b ?_)
  rw [tsum_diagram_swap]
  refine le_of_eq (tsum_congr fun z => tsum_congr fun e => tsum_congr fun x => ?_)
  have hleft := sum_product_shift line line line_neg (0 : Sites) (e-a)
  have hright := sum_product_shift line line line_neg x (e-b)
  simp only [sub_zero, sub_sub_eq_add_sub] at hleft hright
  change (∑' w : Sites, line w * line (w+a-e)) = bubbleLine (e-a) at hleft
  change (∑' w : Sites, line (w-x) * line (w+b-e)) = bubbleLine (e-b-x) at hright
  rw [show e-a = -(a-e) by abel, bubble_neg] at hleft
  rw [show e-b-x = -(x+b-e) by abel, bubble_neg] at hright
  rw [← hleft, ← hright, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun w => ?_
  change _ = line w * line z * line (x-z) * weightedLine β x * line (y-x) * line (e-z) *
    line (w+a-e) * line (y+b-e)
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- [PROVED] The second-type `B2` has an equality constraint on one route. Marking
its other route and using the adjacent parallel factors gives Hara's `H` diagram,
as in Hara v3, Lemma 1.8(ii), §3.4 and (1.17). -/
theorem weightedSecondType_cut (β : ℝ) (a : Ends) (d : Sites) :
    sumAtGap (compose (compose (parallelLegs line line) (secondTypeLeg (weightedLine β)))
      (parallelLegs line line)) a d ≤ Hara.hDiagram β := by
  rw [sumAtGap_compose _ _ (parallelLegs_translation _ _)]
  simp only [sumAtGap_compose _ _ (secondTypeLeg_translation _), sumAtGap_parallel_line,
    sumAtGap_secondTypeLeg, gap, sub_zero]
  let a₀ := gap a
  calc
    _ = ∑' t : Sites, ∑' e : Sites, ∑' z : Sites,
        bubbleLine (a₀-e) * (line (z-e) * line z) * (weightedLine β (e+t) * line (e+t-z)) *
          bubbleLine (t-d) := by
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun t => tsum_congr fun e => tsum_congr fun z => by
        simp only [a₀, gap, mul_assoc, mul_comm, mul_left_comm]
    _ = ∑' e : Sites, ∑' z : Sites, ∑' t : Sites,
        bubbleLine (a₀-e) * (line (z-e) * line z) * (weightedLine β (e+t) * line (e+t-z)) *
          bubbleLine (t-d) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' e : Sites, ∑' z : Sites, ∑' x : Sites,
        line z * line (e-z) * line (x-z) * weightedLine β x * bubbleLine (a₀-e) * bubbleLine (x+(-d)-e) := by
      refine tsum_congr fun e => tsum_congr fun z => ?_
      let f (x : Sites) := line z * line (e-z) * line (x-z) * weightedLine β x * bubbleLine (a₀-e) *
        bubbleLine (x+(-d)-e)
      rw [← (Equiv.addLeft e).tsum_eq f]
      refine tsum_congr fun t => ?_
      change _ = f (e+t)
      simp only [f, line_swap z e, show e+t+(-d)-e = t-d by abel, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ _ := by
      rw [ENNReal.tsum_comm]
      exact integrated_hDiagram β a₀ (-d)

/-- [PROVED] The second-type loop cannot contain two marked segments of positive
length. Its first crossed leg is constrained to have displacement zero. -/
theorem secondType_zero_of_firstLeg_nonzero (a b : Ends) (h : b.1 - a.2 ≠ 0) :
    BCHSS.B2Type pc true a.1 a.2 b.1 b.2 = 0 := by
  have h' : a.2 ≠ b.1 := fun hab => h (sub_eq_zero.mpr hab.symm)
  simp [BCHSS.B2Type, h']

/-- [PROVED] The common-translation sum through two marked parallel legs is bounded by
the weighted bubble. This is the two-mark cut through a single `B1`, with the plain
two-point kernel on each route. -/
theorem markedParallel_sumAtGap (β γ : ℝ) (a : Ends) (d : Sites) :
    sumAtGap (parallelLegs (weightedLine β) (weightedLine γ)) a d ≤ Hara.bubble β γ := by
  rw [sumAtGap_parallel _ _ (even_weightedLine γ)]
  exact weighted_bubble_at β γ _

/-- [PROVED] The cut through a rectangular `B2` with one weight on each crossed leg
costs a weighted bubble and the two plain triangles. At both ends of this cut the
`B1` factors have been replaced by parallel plain lines. -/
theorem markedRectangle_sumAtGap (β γ : ℝ) (a : Ends) (d : Sites) :
    sumAtGap (compose (compose (parallelLegs line line)
      (rectangleLegs (weightedLine β) (weightedLine γ))) (parallelLegs line line)) a d ≤
      Hara.bubble β γ * P ^ 2 := by
  rw [sumAtGap_compose _ _ (parallelLegs_translation _ _)]
  simp only [sumAtGap_compose _ _ (rectangleLegs_translation _ _),
    sumAtGap_rectangle _ _ (even_weightedLine γ), sumAtGap_parallel_line, gap, sub_zero]
  calc
    _ ≤ ∑' e : Sites, (∑' i : Sites, bubbleLine (a.2-a.1-i) *
        (line i * Hara.bubble β γ * line e)) * bubbleLine (e-d) := by
      exact ENNReal.tsum_le_tsum fun e => mul_le_mul' (ENNReal.tsum_le_tsum fun i =>
        mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl (weighted_bubble_at β γ _)) le_rfl)) le_rfl
    _ = Hara.bubble β γ * ((∑' i : Sites, bubbleLine (gap a-i) * line i) *
        ∑' e : Sites, line e * bubbleLine (e-d)) := by
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun _ => tsum_congr fun _ => by simp only [gap]; ac_rfl
    _ ≤ Hara.bubble β γ * P ^ 2 := by
      rw [pow_two]
      have h := sum_gap_triangle a
      simp only [sumAtGap_parallel_line] at h
      exact mul_le_mul' le_rfl (mul_le_mul' h (sum_gap_triangle' d))

private abbrev F₁ (a b : Ends) : ℝ≥0∞ := BCHSS.B1 pc a.1 a.2 b.1 b.2
private abbrev F₂ (a b : Ends) : ℝ≥0∞ := BCHSS.B2 pc a.1 a.2 b.1 b.2

private def powerWeight (β : ℝ) (z : Sites) : ℝ≥0∞ := ENNReal.ofReal (latticeNorm z ^ β)

private theorem powerWeight_mul_line (β : ℝ) (z : Sites) :
    powerWeight β z * line z = weightedLine β z := by
  have h : 0 ≤ latticeNorm z ^ β := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  rw [powerWeight, line, ← ENNReal.ofReal_mul h, weightedLine]

private def twoMarkedBond (β γ : ℝ) (a b : Ends) : ℝ≥0∞ :=
  powerWeight β (b.1-a.1) * powerWeight γ (b.2-a.2) * F₁ a b

private def twoMarkedRectangle (β γ : ℝ) (a b : Ends) : ℝ≥0∞ :=
  powerWeight β (b.1-a.2) * powerWeight γ (b.2-a.1) * BCHSS.B2Type pc false a.1 a.2 b.1 b.2

private theorem twoMarkedBond_le (β γ : ℝ) (a b : Ends) :
    twoMarkedBond β γ a b ≤ 20 * parallelLegs (weightedLine β) (weightedLine γ) a b := by
  refine (mul_le_mul' le_rfl (B1_le_parallel a b)).trans_eq ?_
  simp only [parallel, parallelLegs, ← powerWeight_mul_line]
  ac_rfl

private theorem twoMarkedRectangle_eq (β γ : ℝ) (a b : Ends) :
    twoMarkedRectangle β γ a b = rectangleLegs (weightedLine β) (weightedLine γ) a b := by
  simp only [twoMarkedRectangle, rectangleLegs, gap, BCHSS.B2Type, Bool.false_eq_true, ite_false,
    ← powerWeight_mul_line, line]
  ac_rfl

private theorem twoMarkedBond_slice (β γ : ℝ) (a : Ends) (d : Sites) :
    sumAtGap (twoMarkedBond β γ) a d ≤ 20 * Hara.bubble β γ := by
  exact (ENNReal.tsum_le_tsum fun w => twoMarkedBond_le β γ a (w,w+d)).trans
    (by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl (markedParallel_sumAtGap β γ a d))

private theorem twoMarkedRectangle_slice (β γ : ℝ) (a : Ends) (d : Sites) :
    sumAtGap (compose (compose F₁ (twoMarkedRectangle β γ)) F₁) a d ≤
      20 ^ 2 * (Hara.bubble β γ * P ^ 2) := by
  let R := rectangleLegs (weightedLine β) (weightedLine γ)
  let A := parallelLegs line line
  have hB (a b : Ends) : F₁ a b ≤ 20 * A a b := B1_le_parallel a b
  calc
    _ ≤ sumAtGap (compose (compose (fun a b => 20 * A a b) R) (fun a b => 20 * A a b)) a d := by
      apply ENNReal.tsum_le_tsum
      intro w
      apply ENNReal.tsum_le_tsum
      intro c
      refine mul_le_mul' (ENNReal.tsum_le_tsum fun b => ?_) (hB c (w,w+d))
      rw [twoMarkedRectangle_eq]
      exact mul_le_mul' (hB a b) le_rfl
    _ = 20 ^ 2 * sumAtGap (compose (compose A R) A) a d := by
      simp only [sumAtGap, compose, pow_two, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (markedRectangle_sumAtGap β γ a d)

private def prefixMass : ℕ → Ends → ℝ≥0∞
  | 0 => fun a => triangle 0 a.1 a.2
  | n+1 => advance (advance (prefixMass n) F₁) F₂

private theorem prefixMass_le (hRatio : ladderRatio ≤ 811 / 1000) (hForw : ForwardBounds) (n : ℕ) :
    (∑' a : Ends, prefixMass n a) ≤ P * ρ ^ n := by
  induction n with
  | zero => simpa only [prefixMass, pow_zero, mul_one] using incomingTriangle_mass
  | succ n ih =>
    rw [prefixMass, pow_succ, ← mul_assoc]
    exact (advance_block_mass (prefixMass n) (block_row_le hRatio hForw)).trans (mul_le_mul' ih le_rfl)

private theorem markedCut_mass (K : Kernel) (C : ℝ≥0∞)
    (hK : ∀ a d, sumAtGap K a d ≤ C)
    (hRatio : ladderRatio ≤ 811 / 1000) (hForw : ForwardBounds) (hRev : ReverseBounds) (i j : ℕ) :
    massAfter (prefixMass i) (prepend K (beforeBond j)) ≤ P ^ 2 * C * ρ ^ (i+j) := by
  rw [massAfter_prepend]
  have hShift : beforeBond j = fun b x => beforeBond j (shifted b x) 0 := by
    funext b x
    exact beforeBond_shift j b x
  rw [hShift]
  refine (massAfter_shifted_le _ (fun b => beforeBond j b 0) _ (advance_slice_le (prefixMass i) hK)).trans ?_
  calc
    _ ≤ (P * ρ ^ j) * ((P * ρ ^ i) * C) :=
      mul_le_mul' (beforeBond_mass_le hRatio hRev j) (mul_le_mul' (prefixMass_le hRatio hForw i) le_rfl)
    _ = _ := by rw [pow_add, pow_two]; ac_rfl

/-- [PROVED] The positive mass with both marks in one `B1` is bounded by the
weighted bubble times the certified powers for the two intact runs. -/
theorem twoMarkedBond_mass (β γ : ℝ)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) (i j : ℕ) :
    massAfter (prefixMass i) (prepend (twoMarkedBond β γ) (beforeBond j)) ≤
      P ^ 2 * (20 * Hara.bubble β γ) * ρ ^ (i+j) :=
  markedCut_mass _ _ (twoMarkedBond_slice β γ) (ratio_le hSmall) hForw hRev i j

/-- [PROVED] The positive mass with both marks in one rectangular `B2` is bounded
after using its two adjacent `B1` factors. The intact runs retain the certified ratio. -/
theorem twoMarkedRectangle_mass (β γ : ℝ)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) (i j : ℕ) :
    massAfter (prefixMass i) (prepend (compose (compose F₁ (twoMarkedRectangle β γ)) F₁)
      (beforeBond j)) ≤ P ^ 2 * (20 ^ 2 * (Hara.bubble β γ * P ^ 2)) * ρ ^ (i+j) :=
  markedCut_mass _ _ (twoMarkedRectangle_slice β γ) (ratio_le hSmall) hForw hRev i j

private def twoMarkedEntry (β γ : ℝ) (a : Ends) : ℝ≥0∞ :=
  line (gap a) * (weightedLine β a.1 * weightedLine γ a.2)

private theorem twoMarkedEntry_slice (β γ : ℝ) (d : Sites) :
    (∑' w : Sites, advance (twoMarkedEntry β γ) F₁ (w,w+d)) ≤ 20 * (Hara.bubble β γ * P) := by
  let E : Kernel := fun _ a => twoMarkedEntry β γ a
  let A := parallelLegs line line
  have hEntry (e : Sites) : sumAtGap E (0,0) e ≤ line e * Hara.bubble β γ := by
    simp only [sumAtGap, E, twoMarkedEntry, gap, add_sub_cancel_left, ENNReal.tsum_mul_left]
    apply mul_le_mul' le_rfl
    have h := sum_product_shift (weightedLine β) (weightedLine γ) (even_weightedLine γ) 0 (-e)
    simp only [sub_zero, sub_neg_eq_add] at h
    rw [h]
    exact weighted_bubble_at β γ (-e)
  calc
    _ ≤ 20 * sumAtGap (compose E A) (0,0) d := by
      simp only [advance, sumAtGap, compose, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun w => ENNReal.tsum_le_tsum fun a => ?_
      exact (mul_le_mul' (le_refl (twoMarkedEntry β γ a)) (B1_le_parallel a (w,w+d))).trans_eq
        (by simp only [A, E, parallel, parallelLegs]; ac_rfl)
    _ ≤ _ := by
      rw [sumAtGap_compose _ _ (parallelLegs_translation _ _)]
      apply mul_le_mul' le_rfl
      calc
        _ ≤ ∑' e : Sites, Hara.bubble β γ * (line e * bubbleLine (e-d)) := by
          refine ENNReal.tsum_le_tsum fun e => ?_
          rw [sumAtGap_parallel_line]
          exact (mul_le_mul' (hEntry e) le_rfl).trans_eq (by simp only [gap, sub_zero]; ac_rfl)
        _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl (sum_gap_triangle' d)

/-- [PROVED] Both marks in the incoming triangle cost the weighted bubble and the
plain triangle after including the first `B1`. The remaining run uses the reverse ratio. -/
theorem twoMarkedEntry_mass (β γ : ℝ)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hRev : ReverseBounds) (j : ℕ) :
    massAfter (twoMarkedEntry β γ) (prepend F₁ (beforeBond j)) ≤
      P * (20 * (Hara.bubble β γ * P)) * ρ ^ j := by
  rw [massAfter_prepend]
  have hShift : beforeBond j = fun b x => beforeBond j (shifted b x) 0 := by
    funext b x
    exact beforeBond_shift j b x
  rw [hShift]
  refine (massAfter_shifted_le _ (fun b => beforeBond j b 0) _ (twoMarkedEntry_slice β γ)).trans ?_
  exact (mul_le_mul' (beforeBond_mass_le (ratio_le hSmall) hRev j) (le_refl _)).trans_eq (by ac_rfl)

private theorem parallel_flip (a b : Ends) : parallel a b = parallel b a := by
  simp only [parallel, line_swap b.1 a.1, line_swap b.2 a.2]

private def erasedRectangle (a b : Ends) : ℝ≥0∞ := line (gap a) * line (gap b)

private theorem erasedRectangle_cut (a b : Ends) :
    compose (compose F₁ erasedRectangle) F₁ a b ≤ (20 * P) ^ 2 := by
  have h (c : Ends) : (∑' u : Ends, F₁ c u * line (gap u)) ≤ 20 * P := by
    calc
      _ ≤ ∑' u : Ends, (20 * parallel c u) * line (gap u) :=
        ENNReal.tsum_le_tsum fun u => mul_le_mul' (B1_le_parallel c u) le_rfl
      _ = 20 * ∑' u : Ends, parallel c u * line (gap u) := by
        simp only [mul_assoc, ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul' le_rfl (by
        simpa only [ENNReal.tsum_prod', gap] using parallel_triangle c)
  have h' (c : Ends) : (∑' u : Ends, F₁ u c * line (gap u)) ≤ 20 * P := by
    calc
      _ ≤ ∑' u : Ends, (20 * parallel c u) * line (gap u) :=
        ENNReal.tsum_le_tsum fun u => mul_le_mul' ((B1_le_parallel u c).trans_eq
          (congrArg (20 * ·) (parallel_flip u c))) le_rfl
      _ ≤ _ := by
        simp only [mul_assoc, ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (by simpa only [ENNReal.tsum_prod', gap] using parallel_triangle c)
  calc
    _ = (∑' u : Ends, F₁ a u * line (gap u)) * (∑' v : Ends, F₁ v b * line (gap v)) := by
      simp only [compose, erasedRectangle, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul' (h a) (h' b)

private theorem beforeBond_mass_at (hRatio : ladderRatio ≤ 811 / 1000) (hRev : ReverseBounds)
    (j : ℕ) (x : Sites) : (∑' b : Ends, beforeBond j b x) ≤ P * ρ ^ j := by
  let e : Ends ≃ Ends := Equiv.prodCongr (Equiv.addRight x) (Equiv.addRight x)
  rw [← e.tsum_eq (fun b : Ends => beforeBond j b x)]
  refine (tsum_congr fun b => ?_).le.trans (beforeBond_mass_le hRatio hRev j)
  rw [beforeBond_shift j (e b) x]
  have he : shifted (e b) x = b := by
    change (b.1+x-x, b.2+x-x) = b
    simp
  rw [he]

private theorem pointwiseCut_bound (K : Kernel) (C : ℝ≥0∞) (hK : ∀ a b, K a b ≤ C)
    (hRatio : ladderRatio ≤ 811 / 1000) (hForw : ForwardBounds) (hRev : ReverseBounds)
    (i j : ℕ) (x : Sites) :
    (∑' a : Ends, prefixMass i a * prepend K (beforeBond j) a x) ≤ P ^ 2 * C * ρ ^ (i+j) := by
  calc
    _ ≤ ∑' a : Ends, prefixMass i a * (∑' b : Ends, C * beforeBond j b x) :=
      ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl
        (ENNReal.tsum_le_tsum fun b => mul_le_mul' (hK a b) le_rfl)
    _ = (∑' a : Ends, prefixMass i a) * (C * ∑' b : Ends, beforeBond j b x) := by
      simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ (P * ρ ^ i) * (C * (P * ρ ^ j)) :=
      mul_le_mul' (prefixMass_le hRatio hForw i) (mul_le_mul' le_rfl (beforeBond_mass_at hRatio hRev j x))
    _ = _ := by rw [pow_add, pow_two]; ac_rfl

/-- [PROVED] The pointwise diagram after extracting both legs of one `B1`, with
empty legs represented by the constant one, is bounded by the two intact runs. -/
theorem erasedBond_pointwise
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) (i j : ℕ) (x : Sites) :
    (∑' a : Ends, prefixMass i a * prepend (fun _ _ => 1) (beforeBond j) a x) ≤ P ^ 2 * ρ ^ (i+j) := by
  simpa only [mul_one] using pointwiseCut_bound _ 1 (fun _ _ => le_rfl) (ratio_le hSmall) hForw hRev i j x

/-- [PROVED] After extracting both crossed legs of one rectangular `B2`, the
adjacent `B1` factors and the two rungs give a pair of finite triangles. -/
theorem erasedRectangle_pointwise
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) (i j : ℕ) (x : Sites) :
    (∑' a : Ends, prefixMass i a *
      prepend (compose (compose F₁ erasedRectangle) F₁) (beforeBond j) a x) ≤
      P ^ 2 * (20 * P) ^ 2 * ρ ^ (i+j) :=
  pointwiseCut_bound _ _ erasedRectangle_cut (ratio_le hSmall) hForw hRev i j x

private theorem sum_bubble_sq : (∑' d : Sites, bubbleLine d ^ 2) ≤ criticalSquareSup := by
  calc
    _ = ∑' d : Sites, bubbleLine d * bubbleLine (0-d) := by
      exact tsum_congr fun d => by rw [zero_sub, bubble_neg, pow_two]
    _ = ∑' d : Sites, ∑' u : Sites, line u * line (d-u) * bubbleLine (0-d) := by
      exact tsum_congr fun d => by simp only [bubbleLine, econv, ENNReal.tsum_mul_right, mul_comm (line (d-_))]
    _ = ∑' u : Sites, ∑' d : Sites, line u * line (d-u) * bubbleLine (0-d) := ENNReal.tsum_comm
    _ ≤ _ := square_chain_le (0 : Sites)

private theorem sum_parallel_square (s t : Sites) :
    (∑' u : Sites, ∑' x : Sites, line (u-s) * line (x-t) * bubbleLine (x-u) ^ 2) ≤
      P * criticalSquareSup := by
  calc
    _ = ∑' u : Sites, ∑' d : Sites, line (u-s) * line (u-(t-d)) * bubbleLine d ^ 2 := by
      refine tsum_congr fun u => ?_
      rw [← (Equiv.addLeft u).tsum_eq (fun x : Sites => line (u-s) * line (x-t) * bubbleLine (x-u) ^ 2)]
      exact tsum_congr fun d => by
        change line (u-s) * line (u+d-t) * bubbleLine (u+d-u) ^ 2 = _
        rw [add_sub_cancel_left, sub_sub_eq_add_sub]
    _ = ∑' d : Sites, bubbleLine (t-d-s) * bubbleLine d ^ 2 := by
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_right, bubble_shift]
    _ ≤ _ := by
      refine (ENNReal.tsum_le_tsum fun d => mul_le_mul' (bubble_le_plain _) (le_refl (bubbleLine d ^ 2))).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl sum_bubble_sq

private def bondWithOneLeg (a b : Ends) : ℝ≥0∞ := line (b.1-a.1)

private def rectangle (a b : Ends) : ℝ≥0∞ := BCHSS.B2Type pc false a.1 a.2 b.1 b.2

private theorem consecutiveErasedBonds_rectangle_cut (a b : Ends) :
    compose (compose bondWithOneLeg rectangle) bondWithOneLeg a b ≤ P * criticalSquareSup := by
  have hv (u x y : Sites) :
      (∑' v : Sites, line (u-a.1) * rectangle (u,v) (x,y)) =
        line (u-a.1) * (line (y-u) * line (y-x)) * bubbleLine (x-u) := by
    rw [← bubble_shift u x, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    have hτ : tau pc (x-v) = tau pc (v-x) := by
      rw [show v-x = -(x-v) by abel, tau_even]
    simp only [rectangle, BCHSS.B2Type, Bool.false_eq_true, ite_false, line, hτ, mul_assoc, mul_comm, mul_left_comm]
  have hxy (x u : Sites) :
      (∑' y : Sites, (line (u-a.1) * (line (y-u) * line (y-x)) * bubbleLine (x-u)) * line (b.1-x)) =
        line (u-a.1) * line (x-b.1) * bubbleLine (x-u) ^ 2 := by
    calc
      _ = (line (u-a.1) * line (x-b.1) * bubbleLine (x-u)) *
          (∑' y : Sites, line (y-u) * line (y-x)) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => by simp only [line_swap b.1 x, mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by rw [bubble_shift, pow_two, mul_assoc]
  calc
    _ = ∑' x : Sites, ∑' y : Sites, ∑' u : Sites,
        (line (u-a.1) * (line (y-u) * line (y-x)) * bubbleLine (x-u)) * line (b.1-x) := by
      simp only [compose, ENNReal.tsum_prod', bondWithOneLeg, hv, ENNReal.tsum_mul_right]
    _ = ∑' u : Sites, ∑' x : Sites, line (u-a.1) * line (x-b.1) * bubbleLine (x-u) ^ 2 := by
      rw [ENNReal.tsum_comm (f := fun u x : Sites => line (u-a.1) * line (x-b.1) * bubbleLine (x-u) ^ 2)]
      exact tsum_congr fun x => ENNReal.tsum_comm.trans (tsum_congr fun u => hxy x u)
    _ ≤ _ := sum_parallel_square a.1 b.1

/-- [PROVED] A rectangular `B2` between two adjacent marked `B1` factors pairs the
two retained rungs into squared bubbles. The erased second legs lie on different
routes, since `B2` crosses the two routes. -/
theorem consecutiveErasedBonds_rectangle_pointwise
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hForw : ForwardBounds) (hRev : ReverseBounds) (i j : ℕ) (x : Sites) :
    (∑' a : Ends, prefixMass i a *
      prepend (compose (compose bondWithOneLeg rectangle) bondWithOneLeg) (beforeBond j) a x) ≤
      P ^ 2 * (P * criticalSquareSup) * ρ ^ (i+j) :=
  pointwiseCut_bound _ _ consecutiveErasedBonds_rectangle_cut (ratio_le hSmall) hForw hRev i j x

private theorem line_tsum_top : (∑' x : Sites, line x) = ∞ := by
  by_contra h
  apply critical_tau_not_summable
  simpa only [line, ENNReal.toReal_ofReal (tau_nonneg pc _)] using ENNReal.summable_toReal h

/-- [PROVED] The forward row of `B1 * B2Type false` obtained by erasing the
bond-weighted leg of `B1` has infinite critical mass. The diagonal assignments of
the four endpoints already contain the divergent susceptibility. -/
theorem erasedBond_rectangle_row_eq_top (s : Sites) :
    (∑' u : Sites, ∑' v : Sites, ∑' x : Sites, ∑' y : Sites,
      line (u-s) * BCHSS.B2Type pc false u v x y) = ∞ := by
  apply top_unique
  calc
    ∞ = ∑' u : Sites, line (u-s) := by
      rw [← (Equiv.addRight s).tsum_eq (fun u : Sites => line (u-s))]
      change ∞ = ∑' u : Sites, line ((u+s)-s)
      simp only [add_sub_cancel_right, line_tsum_top]
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro u
      have hDiag : BCHSS.B2Type pc false u u u u = 1 := by
        simp [BCHSS.B2Type, tau_root]
      calc
        line (u-s) = line (u-s) * BCHSS.B2Type pc false u u u u := by rw [hDiag, mul_one]
        _ ≤ ∑' y, line (u-s) * BCHSS.B2Type pc false u u u y :=
          ENNReal.le_tsum (f := fun y : Sites => line (u-s) * BCHSS.B2Type pc false u u u y) u
        _ ≤ ∑' x, ∑' y, line (u-s) * BCHSS.B2Type pc false u u x y :=
          ENNReal.le_tsum (f := fun x : Sites => ∑' y : Sites, line (u-s) * BCHSS.B2Type pc false u u x y) u
        _ ≤ _ := ENNReal.le_tsum (f := fun v : Sites => ∑' x : Sites, ∑' y : Sites,
          line (u-s) * BCHSS.B2Type pc false u v x y) u

/-- [PROVED] The type-two loop with its nontrivial route leg erased has infinite
row mass at a diagonal pair. The equality constraint on the other route is retained. -/
theorem erasedSecondType_row_eq_top (u : Sites) :
    (∑' b : Ends, secondTypeLeg (fun _ => 1) (u,u) b) = ∞ := by
  apply top_unique
  rw [ENNReal.tsum_prod']
  calc
    ∞ = ∑' y : Sites, line (y-u) := by
      rw [← (Equiv.addRight u).tsum_eq (fun y : Sites => line (y-u))]
      change ∞ = ∑' y : Sites, line ((y+u)-u)
      simp only [add_sub_cancel_right, line_tsum_top]
    _ ≤ ∑' y : Sites, secondTypeLeg (fun _ => 1) (u,u) (u,y) := by
      refine ENNReal.tsum_le_tsum fun y => ?_
      simp only [secondTypeLeg, ite_true, one_mul]
      have h := ENNReal.le_tsum (f := fun z : Sites => line (z-u) * line (u-z) * line (y-z)) u
      simpa only [sub_self, line, tau_root, ENNReal.ofReal_one, one_mul] using h
    _ ≤ _ := ENNReal.le_tsum (f := fun v : Sites => ∑' y : Sites,
      secondTypeLeg (fun _ => 1) (u,u) (v,y)) u

end MSF10.ClassicalLace
