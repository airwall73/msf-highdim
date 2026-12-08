import MSF10.ClassicalLaceComparison

/-! Weighted estimates for the factors adjoining cuts of the classical ladder. -/

noncomputable section

namespace MSF10.ClassicalLace

open Set
open WP2 (Site)
open scoped Classical ENNReal

open private line triangle from MSF10.ClassicalLaceDiagrams
open private criticalLastBond_eq line_swap from MSF10.ClassicalLaceComparison
open private criticalProbability from MSF10.ClassicalLaceSeries
open private lastBondKernel from MSF10.ClassicalLaceIdentity
open private adj_sub econv from MSF10.OdeBlock
open private tau_mul_le_of_adj weightedLine_two tsum_diagram_swap from MSF10.Claim20Closing
open private tau_nonneg unitSteps mem_unitSteps card_unitSteps from MSF10.Subcritical
open private normsq_nonneg from MSF10.Continuation
open private weightedLine from MSF10.InputDefinitions

private abbrev Sites := Site dd
private abbrev Ends := Sites × Sites

private abbrev P := BCHSS.plainTriangle pc
private abbrev W := Hara.bubble 2 0
private abbrev weight (x : Sites) := ENNReal.ofReal (normsq x)
private abbrev markedLine (x : Sites) := weight x * line x
private abbrev bubbleLine := econv line line

private theorem line_neg (x : Sites) : line (-x) = line x := congrArg ENNReal.ofReal (tau_even pc x)

private theorem weight_neg (x : Sites) : weight (-x) = weight x := by simp [weight, normsq]

private theorem markedLine_eq (x : Sites) : markedLine x = weightedLine 2 x := by
  rw [weightedLine_two, w2, ENNReal.ofReal_mul (normsq_nonneg x)]

private theorem weighted_bubble (a : Sites) : (∑' u, markedLine u * line (a - u)) ≤ W := by
  simp only [markedLine_eq]
  exact le_iSup_of_le a (by simp only [haraWeightedLine_zero]; rfl)

private theorem weighted_shift (a b : Sites) :
    (∑' u, markedLine (u - a) * line (u - b)) ≤ W := by
  rw [← (Equiv.addRight a).tsum_eq (fun u => markedLine (u - a) * line (u - b))]
  refine (tsum_congr fun u => ?_).le.trans (weighted_bubble (b - a))
  change markedLine (u + a - a) * line (u + a - b) = _
  rw [add_sub_cancel_right, line_swap (u + a) b, sub_add_eq_sub_sub]
  congr 2
  abel

private theorem bubble_shift (a b : Sites) :
    (∑' u, line (u - a) * line (u - b)) = bubbleLine (b - a) := by
  change _ = ∑' u : Sites, line (b - a - u) * line u
  rw [← (Equiv.addRight a).tsum_eq (fun u => line (u - a) * line (u - b))]
  refine tsum_congr fun u => ?_
  change line (u + a - a) * line (u + a - b) = _
  rw [add_sub_cancel_right, line_swap (u + a) b, sub_add_eq_sub_sub, mul_comm]
  congr 2
  abel

private theorem bubble_neg (z : Sites) : bubbleLine (-z) = bubbleLine z := by
  unfold bubbleLine econv
  rw [← (Equiv.neg Sites).tsum_eq (fun u => line (-z - u) * line u)]
  refine tsum_congr fun u => ?_
  change line (-z - -u) * line (-u) = _
  rw [show -z - -u = -(z - u) by abel, line_neg, line_neg]

private theorem bubble_le_plain (a : Sites) : bubbleLine a ≤ P := by
  change _ ≤ BCHSS.plainTriangle pc
  rw [plainTriangle_eq_iSup_econv]
  exact (econv_two_le_three pc a).trans (le_iSup _ a)

private theorem triangle_chain_le (a : Sites) : (∑' d, line d * bubbleLine (a - d)) ≤ P := by
  change _ ≤ BCHSS.plainTriangle pc
  rw [plainTriangle_eq_iSup_econv, show (∑' d, line d * bubbleLine (a - d)) = econv bubbleLine line a by
    simp only [econv, mul_comm]]
  exact le_iSup _ a

private theorem openLine_le (x : Sites) :
    ENNReal.ofReal (20 * pc * conv J (tau pc) x) ≤ 20 * line x := by
  rw [← criticalLastBond_eq, lastBondKernel]
  have h (d : ↥(unitSteps dd)) : ENNReal.ofReal pc * line (x - d.val) ≤ line x := by
    have hd : MSF.Highdim.spreadAdj 1 (x - d.val) x := by
      apply (adj_sub _ _).mpr
      rw [sub_sub_cancel]
      exact mem_unitSteps.mp d.property
    change ENNReal.ofReal pc * ENNReal.ofReal (tau pc (x - d.val)) ≤ ENNReal.ofReal (tau pc x)
    have hp : (0 : ℝ) ≤ pc := criticalProbability.property.1
    rw [← ENNReal.ofReal_mul hp]
    exact ENNReal.ofReal_le_ofReal (tau_mul_le_of_adj criticalProbability.property hd)
  refine (ENNReal.tsum_le_tsum h).trans_eq ?_
  have hCard : Fintype.card ↥(unitSteps dd) = 20 := by rw [Fintype.card_coe, card_unitSteps]; rfl
  simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hCard]
  norm_num

private def parallel (a b : Ends) : ℝ≥0∞ := line (b.1 - a.1) * line (b.2 - a.2)

private def parallelMark (a b : Ends) : ℝ≥0∞ := markedLine (b.1 - a.1) * line (b.2 - a.2)

private theorem B1_le_parallel (a b : Ends) : BCHSS.B1 pc a.1 a.2 b.1 b.2 ≤ 20 * parallel a b := by
  unfold BCHSS.B1 parallel
  exact (mul_le_mul' (openLine_le (b.2 - a.2)) (le_refl (line (b.1 - a.1)))).trans_eq (by ac_rfl)

private theorem parallelMark_slice (a : Ends) (d : Sites) :
    (∑' w : Sites, parallelMark a (w,w + d)) ≤ W := by
  have h := weighted_shift a.1 (a.2 - d)
  simpa only [parallelMark, sub_sub_eq_add_sub] using h

private theorem parallel_slice (a : Ends) (d : Sites) :
    (∑' w : Sites, parallel a (w,w + d)) = bubbleLine (a.2 - d - a.1) := by
  simpa only [parallel, sub_sub_eq_add_sub] using bubble_shift a.1 (a.2 - d)

private def entryMark (a : Ends) : ℝ≥0∞ := weight a.1 * triangle 0 a.1 a.2

private theorem entryMark_slice (d : Sites) :
    (∑' w : Sites, ∑' a : Ends, entryMark a * parallel a (w,w + d)) ≤ W * P := by
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, parallel_slice, ENNReal.tsum_prod']
  have hReindex (s : Sites) :
      (∑' t, entryMark (s,t) * bubbleLine (t - d - s)) =
        ∑' v, markedLine s * line (s + v) * (line v * bubbleLine (v - d)) := by
    rw [← (Equiv.addLeft s).tsum_eq (fun t => entryMark (s,t) * bubbleLine (t - d - s))]
    refine tsum_congr fun v => ?_
    change entryMark (s,s+v) * bubbleLine (s + v - d - s) = _
    simp only [entryMark, triangle, sub_zero, add_sub_cancel_left]
    rw [show s + v - d - s = v - d by abel]
    simp only [markedLine, mul_assoc, mul_left_comm]
  simp only [hReindex]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right]
  calc
    _ ≤ ∑' v : Sites, W * (line v * bubbleLine (v - d)) := by
      refine ENNReal.tsum_le_tsum fun v => mul_le_mul' ?_ le_rfl
      simpa only [sub_zero, sub_neg_eq_add, add_comm] using weighted_shift (0 : Sites) (-v)
    _ ≤ W * P := by
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul' le_rfl ?_
      refine (tsum_congr fun v => ?_).le.trans (triangle_chain_le d)
      congr 1
      rw [show v - d = -(d - v) by abel, bubble_neg]

private theorem parallel_triangle (a : Ends) :
    (∑' u : Sites, ∑' v : Sites, parallel a (u,v) * line (v - u)) ≤ P := by
  have hr (u : Sites) : (∑' v : Sites, parallel a (u,v) * line (v - u)) =
      ∑' r : Sites, parallel a (u,u+r) * line r := by
    rw [← (Equiv.addLeft u).tsum_eq (fun v => parallel a (u,v) * line (v - u))]
    exact tsum_congr fun r => by
      change parallel a (u,u+r) * line (u+r-u) = _
      rw [add_sub_cancel_left]
  simp only [hr]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right, parallel_slice]
  refine (tsum_congr fun r => ?_).le.trans (triangle_chain_le (a.2 - a.1))
  rw [show a.2 - r - a.1 = a.2 - a.1 - r by abel, mul_comm]

private theorem rectangular_cut (a : Ends) (d : Sites) :
    (∑' u : Sites, ∑' v : Sites, ∑' s : Sites, ∑' t : Sites,
      parallel a (u,v) * line (v-u) * line (t-u) * markedLine (s-v) *
        line (t-s) * bubbleLine (t-d-s)) ≤ W * P * P := by
  have hr (u v s : Sites) :
      (∑' t : Sites, parallel a (u,v) * line (v-u) * line (t-u) * markedLine (s-v) *
        line (t-s) * bubbleLine (t-d-s)) =
      ∑' r : Sites, (parallel a (u,v) * line (v-u)) *
        (line r * bubbleLine (r-d)) * (markedLine (s-v) * line (s-(u-r))) := by
    rw [← (Equiv.addLeft s).tsum_eq (fun t => parallel a (u,v) * line (v-u) * line (t-u) * markedLine (s-v) *
      line (t-s) * bubbleLine (t-d-s))]
    refine tsum_congr fun r => ?_
    change parallel a (u,v) * line (v-u) * line (s+r-u) * markedLine (s-v) *
      line (s+r-s) * bubbleLine (s+r-d-s) = _
    rw [add_sub_cancel_left, show s+r-d-s = r-d by abel, show s+r-u = s-(u-r) by abel]
    ac_rfl
  simp only [hr]
  calc
    _ = ∑' u : Sites, ∑' v : Sites, (parallel a (u,v) * line (v-u)) *
        ∑' r : Sites, (line r * bubbleLine (r-d)) * ∑' s : Sites, markedLine (s-v) * line (s-(u-r)) := by
      refine tsum_congr fun u => tsum_congr fun v => ?_
      rw [ENNReal.tsum_comm]
      simp only [← ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ ∑' u : Sites, ∑' v : Sites, (parallel a (u,v) * line (v-u)) *
        ∑' r : Sites, (line r * bubbleLine (r-d)) * W := by
      exact ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v =>
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (weighted_shift v (u-r)))
    _ ≤ W * P * P := by
      simp only [ENNReal.tsum_mul_right]
      have hR : (∑' r : Sites, line r * bubbleLine (r-d)) ≤ P :=
        (tsum_congr fun r => by rw [show r-d = -(d-r) by abel, bubble_neg]).le.trans (triangle_chain_le d)
      calc
        _ = (∑' u : Sites, ∑' v : Sites, parallel a (u,v) * line (v-u)) *
            ((∑' r : Sites, line r * bubbleLine (r-d)) * W) := rfl
        _ ≤ P * (P * W) := mul_le_mul' (parallel_triangle a) (mul_le_mul' hR le_rfl)
        _ = _ := by ac_rfl

private theorem hDiagram_integrated (a b : Sites) :
    (∑' u : Sites, ∑' v : Sites, ∑' x : Sites,
      line u * line (v-u) * line (x-u) * markedLine x * bubbleLine (a-v) * bubbleLine (x+b-v)) ≤
      Hara.hDiagram 2 := by
  unfold Hara.hDiagram
  refine le_iSup_of_le a (le_iSup_of_le b ?_)
  rw [tsum_diagram_swap]
  refine le_of_eq (tsum_congr fun u => tsum_congr fun v => tsum_congr fun x => ?_)
  have hz : (∑' z : Sites, line z * line (z+a-v)) = bubbleLine (a-v) := by
    have h := bubble_shift (0 : Sites) (v-a)
    simp only [sub_zero, sub_sub_eq_add_sub] at h
    rw [h, show v-a = -(a-v) by abel, bubble_neg]
  have hy : (∑' y : Sites, line (y-x) * line (y+b-v)) = bubbleLine (x+b-v) := by
    have h := bubble_shift x (v-b)
    simp only [sub_sub_eq_add_sub] at h
    rw [h, show v-b-x = -(x+b-v) by abel, bubble_neg]
  rw [← hz, ← hy, markedLine_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun z => by simp only [line]; ac_rfl

private theorem triangular_cut (a : Ends) (d : Sites) :
    (∑' u : Sites, ∑' v : Sites, ∑' t : Sites, ∑' j : Sites,
      parallel a (u,v) * line (j-v) * line (u-j) * line (t-j) * markedLine (t-u) *
        bubbleLine (t-d-v)) ≤ Hara.hDiagram 2 := by
  have hr (u : Sites) :
      (∑' v : Sites, ∑' t : Sites, ∑' j : Sites,
        parallel a (u,v) * line (j-v) * line (u-j) * line (t-j) * markedLine (t-u) * bubbleLine (t-d-v)) =
      ∑' k : Sites, ∑' x : Sites, ∑' r : Sites, parallel a (u,u+k) *
        (line r * line (k-r) * line (x-r) * markedLine x * bubbleLine (x+(-d)-k)) := by
    rw [← (Equiv.addLeft u).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [← (Equiv.addLeft u).tsum_eq]
    refine tsum_congr fun x => ?_
    rw [← (Equiv.addLeft u).tsum_eq]
    refine tsum_congr fun r => ?_
    change parallel a (u,u+k) * line (u+r-(u+k)) * line (u-(u+r)) * line (u+x-(u+r)) *
      markedLine (u+x-u) * bubbleLine (u+x-d-(u+k)) = _
    rw [show u+r-(u+k) = -(k-r) by abel, show u-(u+r) = -r by abel, line_neg, line_neg,
      show u+x-(u+r) = x-r by abel, add_sub_cancel_left, show u+x-d-(u+k) = x+(-d)-k by abel]
    ac_rfl
  simp only [hr]
  calc
    _ = ∑' r : Sites, ∑' k : Sites, ∑' x : Sites,
        (∑' u : Sites, parallel a (u,u+k)) *
          (line r * line (k-r) * line (x-r) * markedLine x * bubbleLine (x+(-d)-k)) := by
      rw [ENNReal.tsum_comm]
      refine Eq.trans (tsum_congr fun k => ENNReal.tsum_comm) ?_
      refine Eq.trans (tsum_congr fun k => tsum_congr fun x => ENNReal.tsum_comm) ?_
      refine Eq.trans (tsum_congr fun k => ENNReal.tsum_comm) ?_
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_right]
    _ ≤ _ := by
      simp only [parallel_slice]
      refine (tsum_congr fun r => tsum_congr fun k => tsum_congr fun x => ?_).le.trans
        (hDiagram_integrated (a.2-a.1) (-d))
      rw [show a.2-k-a.1 = a.2-a.1-k by abel]
      ac_rfl

private def bondMark (a b : Ends) : ℝ≥0∞ :=
  (weight (b.1-a.1) + weight (b.2-a.2)) * BCHSS.B1 pc a.1 a.2 b.1 b.2

private def loopMark (a b : Ends) : ℝ≥0∞ :=
  (weight (b.1-a.2) + weight (b.2-a.1)) * BCHSS.B2 pc a.1 a.2 b.1 b.2

private def bothEntryMarks (a : Ends) : ℝ≥0∞ :=
  (weight a.1 + weight a.2) * triangle 0 a.1 a.2

private theorem parallel_swap (a b : Ends) : parallel a.swap b.swap = parallel a b := by
  simp only [parallel, Prod.fst_swap, Prod.snd_swap, mul_comm]

private theorem triangle_swap (s u v : Sites) : triangle s u v = triangle s v u := by
  simp only [triangle, line_swap v u, mul_assoc, mul_comm]

private theorem swap_slice (F : Ends → ℝ≥0∞) (d : Sites) :
    (∑' w : Sites, F (w+d,w)) = ∑' w : Sites, F (w,w-d) := by
  rw [← (Equiv.addRight d).tsum_eq (fun w => F (w,w-d))]
  exact tsum_congr fun w => by
    change F (w+d,w) = F (w+d,w+d-d)
    rw [add_sub_cancel_right]

/-- [PROVED] The marked `B1` cut in BCHSS v1, (4.55)–(4.59), for the squared displacement
on either of the two links. The degree bound absorbs the bond-weighted line. -/
theorem markedBond_slice (a : Ends) (d : Sites) :
    (∑' w : Sites, bondMark a (w,w+d)) ≤ 20 * (W + W) := by
  calc
    _ ≤ ∑' w : Sites, (weight (w-a.1) + weight (w+d-a.2)) * (20 * parallel a (w,w+d)) :=
      ENNReal.tsum_le_tsum fun w => mul_le_mul' le_rfl (B1_le_parallel a (w,w+d))
    _ = 20 * ((∑' w : Sites, parallelMark a (w,w+d)) +
        (∑' w : Sites, parallelMark a.swap (w+d,w))) := by
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine tsum_congr fun w => ?_
      simp only [parallelMark, markedLine, parallel, Prod.fst_swap, Prod.snd_swap, add_mul, mul_add,
        mul_assoc, mul_left_comm, mul_comm]
    _ ≤ _ := by
      rw [swap_slice]
      exact mul_le_mul' le_rfl (add_le_add (parallelMark_slice a d)
        (by simpa only [sub_eq_add_neg] using parallelMark_slice a.swap (-d)))

/-- [PROVED] The squared weight on either incoming triangle leg adjacent to a `B1`
is bounded by the weighted bubble times the plain triangle, as in BCHSS v1, (4.52)–(4.54). -/
theorem markedEntry_slice (d : Sites) :
    (∑' w : Sites, ∑' a : Ends, bothEntryMarks a * BCHSS.B1 pc a.1 a.2 w (w+d)) ≤
      20 * (W * P + W * P) := by
  have hswap (b : Ends) : (∑' a : Ends, (weight a.2 * triangle 0 a.1 a.2) * parallel a b) =
      ∑' a : Ends, entryMark a * parallel a b.swap := by
    rw [← (Equiv.prodComm Sites Sites).tsum_eq (fun a => entryMark a * parallel a b.swap)]
    refine tsum_congr fun a => ?_
    change _ = entryMark a.swap * parallel a.swap b.swap
    rw [parallel_swap]
    simp only [entryMark, Prod.fst_swap, Prod.snd_swap, ← triangle_swap 0 a.1 a.2]
  calc
    _ ≤ ∑' w : Sites, ∑' a : Ends, bothEntryMarks a * (20 * parallel a (w,w+d)) :=
      ENNReal.tsum_le_tsum fun w => ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (B1_le_parallel a (w,w+d))
    _ = 20 * ((∑' w : Sites, ∑' a : Ends, entryMark a * parallel a (w,w+d)) +
        ∑' w : Sites, ∑' a : Ends, entryMark a * parallel a (w+d,w)) := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun w => ?_
      change _ = 20 * ((∑' a : Ends, entryMark a * parallel a (w,w+d)) +
        ∑' a : Ends, entryMark a * parallel a (w,w+d).swap)
      rw [← hswap, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      simp only [bothEntryMarks, entryMark, add_mul, mul_add, mul_assoc, mul_left_comm]
    _ ≤ _ := by
      rw [swap_slice (fun b => ∑' a : Ends, entryMark a * parallel a b)]
      exact mul_le_mul' le_rfl (add_le_add (entryMark_slice d)
        (by simpa only [sub_eq_add_neg] using entryMark_slice (-d)))

private theorem rectangular_cut_other (a : Ends) (d : Sites) :
    (∑' u : Sites, ∑' v : Sites, ∑' s : Sites, ∑' t : Sites,
      parallel a (u,v) * line (v-u) * markedLine (t-u) * line (s-v) *
        line (t-s) * bubbleLine (t-d-s)) ≤ W * P * P := by
  let F (c b : Ends) := parallel a c * line (c.2-c.1) * markedLine (b.2-c.1) * line (b.1-c.2) *
    line (b.2-b.1) * bubbleLine (b.2-d-b.1)
  have hReindex : (∑' c : Ends, ∑' b : Ends, F c b) = ∑' c : Ends, ∑' b : Ends, F c.swap b.swap := by
    rw [← (Equiv.prodComm Sites Sites).tsum_eq (fun c => ∑' b : Ends, F c b)]
    exact tsum_congr fun c => ((Equiv.prodComm Sites Sites).tsum_eq (fun b => F c.swap b)).symm
  have hSwap (c b : Ends) : F c.swap b.swap =
      parallel a.swap c * line (c.2-c.1) * line (b.2-c.1) * markedLine (b.1-c.2) *
        line (b.2-b.1) * bubbleLine (b.2-(-d)-b.1) := by
    simp only [F, Prod.fst_swap, Prod.snd_swap, line_swap c.1 c.2, line_swap b.1 b.2]
    rw [show b.1-d-b.2 = -(b.2-(-d)-b.1) by abel, bubble_neg]
    have h := parallel_swap a c.swap
    rw [Prod.swap_swap] at h
    rw [← h]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h := hReindex.le.trans (le_of_eq (tsum_congr fun c => tsum_congr fun b => hSwap c b))
  simp only [ENNReal.tsum_prod', F] at h
  exact h.trans (rectangular_cut a.swap (-d))

private theorem rectangular_cut_full (a : Ends) (d : Sites) :
    (∑' c : Ends, ∑' b : Ends, parallel a c *
      ((weight (b.1-c.2) + weight (b.2-c.1)) * BCHSS.B2Type pc false c.1 c.2 b.1 b.2) *
      bubbleLine (b.2-d-b.1)) ≤ W * P * P + W * P * P := by
  simp only [ENNReal.tsum_prod', BCHSS.B2Type, Bool.false_eq_true, ite_false,
    add_mul, mul_add, ENNReal.tsum_add]
  apply add_le_add
  · refine (le_of_eq (tsum_congr fun u => tsum_congr fun v => tsum_congr fun s => tsum_congr fun t => ?_)).trans
      (rectangular_cut a d)
    simp only [markedLine, line]; ac_rfl
  · refine (le_of_eq (tsum_congr fun u => tsum_congr fun v => tsum_congr fun s => tsum_congr fun t => ?_)).trans
      (rectangular_cut_other a d)
    simp only [markedLine, line]; ac_rfl

private theorem triangular_cut_full (a : Ends) (d : Sites) :
    (∑' c : Ends, ∑' b : Ends, parallel a c *
      ((weight (b.1-c.2) + weight (b.2-c.1)) * BCHSS.B2Type pc true c.1 c.2 b.1 b.2) *
      bubbleLine (b.2-d-b.1)) ≤ Hara.hDiagram 2 := by
  simp only [ENNReal.tsum_prod']
  refine (le_of_eq (tsum_congr fun u => tsum_congr fun v => ?_)).trans (triangular_cut a d)
  calc
    _ = ∑' s : Sites, if s = v then ∑' t : Sites,
        parallel a (u,v) * (weight (t-u) * ((∑' j, line (j-v) * line (u-j) * line (t-j)) * line (t-u))) *
          bubbleLine (t-d-v) else 0 := by
      refine tsum_congr fun s => ?_
      by_cases hs : s = v
      · subst s
        simp [BCHSS.B2Type, weight, line, normsq]
      · simp [BCHSS.B2Type, hs, Ne.symm hs]
    _ = _ := by
      simp only [tsum_ite_eq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun t => tsum_congr fun j => by simp only [markedLine, mul_assoc, mul_comm, mul_left_comm]

/-- [PROVED] The squared-displacement cut through `B2`, with the two adjacent `B1`
factors, uses the bubble and two triangles for the rectangle and the `H` diagram for
the second type. This is the lattice form of BCHSS v1, (4.60)–(4.63). -/
theorem markedLoop_slice (a : Ends) (d : Sites) :
    (∑' w : Sites, ∑' c : Ends, ∑' b : Ends,
      BCHSS.B1 pc a.1 a.2 c.1 c.2 * loopMark c b * BCHSS.B1 pc b.1 b.2 w (w+d)) ≤
      20 ^ 2 * (W * P * P + W * P * P + Hara.hDiagram 2) := by
  calc
    _ ≤ ∑' w : Sites, ∑' c : Ends, ∑' b : Ends,
        (20 * parallel a c) * loopMark c b * (20 * parallel b (w,w+d)) :=
      ENNReal.tsum_le_tsum fun w => ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun b =>
        mul_le_mul' (mul_le_mul' (B1_le_parallel a c) le_rfl) (B1_le_parallel b (w,w+d))
    _ = 20 ^ 2 * ∑' c : Ends, ∑' b : Ends,
        parallel a c * loopMark c b * bubbleLine (b.2-d-b.1) := by
      simp only [← ENNReal.tsum_mul_left, ← parallel_slice]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun c => ?_
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun b => tsum_congr fun w => by rw [pow_two]; ac_rfl
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      simp only [loopMark, BCHSS.B2, mul_add, add_mul, ENNReal.tsum_add]
      have hR := rectangular_cut_full a d
      have hT := triangular_cut_full a d
      simp only [mul_add, add_mul, ENNReal.tsum_add] at hR hT
      exact add_le_add hR hT

end MSF10.ClassicalLace
