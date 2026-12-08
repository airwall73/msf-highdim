import MSF10.AlphaCompare
import MSF10.TwoBond
import MSF10.RussoIncrement
import MSF10.CriticalPassage
import MSF10.BootstrapContinuity

/-! The arithmetic half of `claim:marked-diagrams` (`claim20`): the two ceilings at the
constants the claim uses, the identification of the lattice triangle with the third
convolution power, and the bound `T' ≤ 1 + B`. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (spreadAdj)
open WP2 (Site)
open private unitSteps mem_unitSteps unitStep_neg card_unitSteps from MSF10.Subcritical
open private tau_nonneg from MSF10.BootstrapContinuity
open private tau_root from MSF10.Subcritical
open private approachCritical approachCritical_mem approachCritical_mono from MSF10.Summability
open private cpow_two from MSF10.AlphaCompare
open private triangleWithLastLeg from MSF10.InputDefinitions
open private source_pc_pos from MSF10.FiniteSource
open private weightedLine line from MSF10.InputDefinitions
open private econv_iSup ofReal_conv_le_econv from MSF10.CriticalPassage
open scoped Classical ENNReal Topology

open private conv_delta_left conv_comm from MSF10.OdeBlock
open private V_deriv_le V_nonneg greenIntegral_origin green_nonneg greenIntegral_cos phase_add fourierReal_tsum_cos integrable_cos_mul integrable_green_power from MSF10.Continuation
open private greenIntegral_eq_cpow G_nonneg Jpow_nonneg econv_ofReal_apply from MSF10.InitialWeightIdentities
open private Jpow_one J_neg J_summable J_nonneg econv econv_assoc econv_comm summable_conv_term cpow_summable from MSF10.OdeBlock
open private greenSeries greenSeries_zero greenSeries_succ cpowG_eq_greenSeries summable_of_econv_ne_top from MSF10.OdeBlock

set_option maxHeartbeats 1200000

/-- The released convolution and the dimension-ten convolution differ only by the order of
their arguments. -/
theorem highdim_conv_eq (f g : Site dd → ℝ) : MSF.Highdim.conv f g = conv g f := rfl

/-- [PROVED] The third convolution power is the triple convolution. -/
theorem cpow_three_eq_conv (f : Site dd → ℝ) : cpow f 3 = conv (conv f f) f := by
  show conv (cpow f 2) f = conv (conv f f) f
  rw [show cpow f 2 = conv f f from by
    show conv (cpow f 1) f = conv f f
    rw [show cpow f 1 = f from conv_delta_left f]]

/-- [PROVED] The barred classical triangle is the supremum of the third convolution power with
the trivial term removed. -/
theorem classicalBarTriangle_eq (f : Site dd → ℝ) :
    classicalBarTriangle f = sSup (Set.range fun x => cpow f 3 x - if x = 0 then 1 else 0) := by
  unfold classicalBarTriangle
  apply congrArg sSup
  apply congrArg Set.range
  funext x
  rw [highdim_conv_eq (MSF.Highdim.conv f f) f, highdim_conv_eq f f,
    conv_comm f (conv f f), ← cpow_three_eq_conv f]

/-- [NUMERICAL] The bar ceiling at the constant used by `claim20`. -/
theorem classicalBarMajorant_lt_claim20 (h : classicalGreenEnclosures) :
    classicalBarMajorant < 384629 / 10 ^ 6 := by
  obtain ⟨hI2, hI3lo, hI3hi, hI3e, hI4⟩ := h
  have hmax : max (alpha ^ 3 * greenIntegral 3 0 0 - 1) (alpha ^ 3 * greenIntegral 3 0 eOne)
      ≤ 2823551 / 10 ^ 7 := by
    refine max_le ?_ ?_
    · have : alpha ^ 3 = 5832 / 6859 := by norm_num [alpha]
      rw [this]; nlinarith only [hI3hi]
    · have : alpha ^ 3 = 5832 / 6859 := by norm_num [alpha]
      rw [this]; nlinarith only [hI3e]
  have hA : ((5 : ℝ) / 4 * alpha) ^ 4 = 4100625 / 2085136 := by norm_num [alpha]
  unfold classicalBarMajorant
  rw [hA]
  nlinarith only [hmax, hI4]

/-- [NUMERICAL] The open ceiling at the constant used by `claim20`. -/
theorem classicalOpenMajorant_lt_claim20 (h : classicalGreenEnclosures) :
    classicalOpenMajorant < 292793 / 10 ^ 6 := by
  obtain ⟨hI2, hI3lo, hI3hi, hI3e, hI4⟩ := h
  have h3 : alpha ^ 3 = 5832 / 6859 := by norm_num [alpha]
  have hA : ((5 : ℝ) / 4 * alpha) ^ 4 = 4100625 / 2085136 := by norm_num [alpha]
  set q : ℝ := 20 * pTwo + 787 / 100000 with hq
  have hq0 : 0 ≤ q := by
    rw [hq]
    have hp : (0 : ℝ) < pTwo := by norm_num [pTwo]
    linarith only [hp]
  have hqle : q ≤ 1062915 / 10 ^ 6 := by
    rw [hq]; norm_num [pTwo]
  set w : ℝ := alpha ^ 3 * greenIntegral 3 0 eOne +
    3 * (787 / 100000) * ((5 : ℝ) / 4 * alpha) ^ 4 *
      (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0) with hw
  have hstep : greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0
      ≤ 3919464 / 10 ^ 7 := by linarith only [hI2, hI3lo, hI4]
  have hc : (0 : ℝ) ≤ 3 * (787 / 100000) * (4100625 / 2085136) := by norm_num
  have hmul := mul_le_mul_of_nonneg_left hstep hc
  have hI3' : (5832 / 6859 : ℝ) * greenIntegral 3 0 eOne ≤
      (5832 / 6859 : ℝ) * (3025669486121618976278745 / 10 ^ 25) :=
    mul_le_mul_of_nonneg_left hI3e (by norm_num)
  have hwle : w ≤ 2754622 / 10 ^ 7 := by
    rw [hw, h3, hA]
    linarith only [hmul, hI3']
  have hq' : q * (2754622 / 10 ^ 7) ≤ (1062915 / 10 ^ 6 : ℝ) * (2754622 / 10 ^ 7) :=
    mul_le_mul_of_nonneg_right hqle (by norm_num)
  have hfinal : q * w ≤ q * (2754622 / 10 ^ 7) := mul_le_mul_of_nonneg_left hwle hq0
  change q * w < 292793 / 10 ^ 6
  linarith only [hfinal, hq']

/-- [PROVED] The arithmetic conjuncts of `claim20`: both ceilings at their stated constants
and the two smallness comparisons. -/
theorem claim20_arithmetic (h : classicalGreenEnclosures) {B T : ℝ}
    (hB0 : 0 ≤ B) (hT0 : 0 ≤ T)
    (hB : B ≤ classicalBarMajorant) (hT : T ≤ classicalOpenMajorant) :
    B < 384629 / 10 ^ 6 ∧ T < 292793 / 10 ^ 6 ∧
      T * (1 + 2 * B) < 519 / 1000 ∧ 2 * T * (1 + B) < 811 / 1000 :=
  ⟨hB.trans_lt (classicalBarMajorant_lt_claim20 h),
   hT.trans_lt (classicalOpenMajorant_lt_claim20 h),
   classicalSmallness h hB0 hT0 hB hT⟩

/-- [PROVED] `claim:marked-diagrams`, line 513: `T' ≤ 1 + B`.

The proof splits on boundedness of the shifted family. If it is unbounded then the range of
`cpow (tau pc) 3` is unbounded too, so both suprema are the junk value zero; otherwise the
pointwise bound `τ^{*3}(x) ≤ (τ^{*3}(x) - δ₀(x)) + 1` bounds the range as well. -/
theorem Tprime_le_one_add_B :
    sSup (Set.range (cpow (tau pc) 3)) ≤ 1 + classicalBarTriangle (tau pc) := by
  rw [classicalBarTriangle_eq]
  by_cases hS : BddAbove (Set.range fun x : Site dd => cpow (tau pc) 3 x - if x = 0 then 1 else 0)
  · have hpt (x : Site dd) : cpow (tau pc) 3 x ≤
        1 + sSup (Set.range fun y : Site dd => cpow (tau pc) 3 y - if y = 0 then 1 else 0) := by
      have hmem : cpow (tau pc) 3 x - (if x = 0 then 1 else 0) ∈
          Set.range fun y : Site dd => cpow (tau pc) 3 y - if y = 0 then 1 else 0 := ⟨x, rfl⟩
      have hle := le_csSup hS hmem
      have h0 : (if x = 0 then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hx0 : x = 0 <;> simp [hx0]
      linarith only [hle, h0]
    exact csSup_le (Set.range_nonempty _) fun v hv => by
      obtain ⟨x, rfl⟩ := hv
      exact hpt x
  · rw [Real.sSup_of_not_bddAbove hS]
    have hT : ¬ BddAbove (Set.range (cpow (tau pc) 3)) := by
      intro hb
      apply hS
      obtain ⟨M, hM⟩ := hb
      refine ⟨M + 1, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hx : cpow (tau pc) 3 x ≤ M := hM (Set.mem_range_self x)
      have h0 : (0 : ℝ) ≤ (if x = 0 then 1 else 0) := by
        by_cases hx0 : x = 0 <;> simp [hx0]
      linarith only [hx, h0]
    rw [Real.sSup_of_not_bddAbove hT]
    norm_num
/-- [PROVED] `claim:marked-diagrams`, line 513: the geometric summability at `2 T (1 + B)`.
The ratio is nonnegative and below `0.811`, and `(r + 1)^m` is dominated by `2^m (r^m + 1)`. -/
theorem claim20_geometric {B T c : ℝ} (hc : c = 2 * T * (1 + B)) (hc0 : 0 ≤ c)
    (hsmall : c < 811 / 1000) (m : ℕ) :
    Summable (fun r : ℕ => ((r : ℝ) + 1) ^ m * c ^ r) := by
  have hc1 : c < 1 := by linarith only [hsmall, show (811:ℝ)/1000 < 1 by norm_num]
  have hpin : Summable (fun r : ℕ => (r : ℝ) ^ m * c ^ r) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by
      rw [Real.norm_eq_abs, abs_of_nonneg hc0]
      exact hc1)
  have hgeo : Summable (fun r : ℕ => c ^ r) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_nonneg hc0]
      exact hc1)
  have hbound (r : ℕ) : ((r : ℝ) + 1) ^ m * c ^ r ≤
      (2 : ℝ) ^ m * ((r : ℝ) ^ m * c ^ r + c ^ r) := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hcr : (0 : ℝ) ≤ c ^ r := pow_nonneg hc0 r
    have h1 : (r : ℝ) + 1 ≤ 2 * max (r : ℝ) 1 := by
      rcases le_total (r : ℝ) 1 with h | h
      · have hm : max (r : ℝ) 1 = 1 := max_eq_right h
        rw [hm]; linarith only [hr, h]
      · have hm : max (r : ℝ) 1 = (r : ℝ) := max_eq_left h
        rw [hm]; linarith only [hr, h]
    have h2 : ((r : ℝ) + 1) ^ m ≤ (2 * max (r : ℝ) 1) ^ m :=
      pow_le_pow_left₀ (by linarith only [hr]) h1 m
    have h3 : max (r : ℝ) 1 ^ m ≤ (r : ℝ) ^ m + 1 := by
      rcases le_total (r : ℝ) 1 with h | h
      · have hm : max (r : ℝ) 1 = 1 := max_eq_right h
        rw [hm]
        have hrp : (0 : ℝ) ≤ (r : ℝ) ^ m := pow_nonneg hr m
        simp only [one_pow]
        exact le_add_of_nonneg_left hrp
      · have hm : max (r : ℝ) 1 = (r : ℝ) := max_eq_left h
        rw [hm]
        exact le_add_of_nonneg_right zero_le_one
    have h4 : (2 * max (r : ℝ) 1) ^ m = (2 : ℝ) ^ m * max (r : ℝ) 1 ^ m := mul_pow (2:ℝ) (max (r : ℝ) 1) m
    have h5 : (2 : ℝ) ^ m * max (r : ℝ) 1 ^ m ≤ (2 : ℝ) ^ m * ((r : ℝ) ^ m + 1) :=
      mul_le_mul_of_nonneg_left h3 (pow_nonneg (by norm_num) m)
    calc ((r : ℝ) + 1) ^ m * c ^ r
        ≤ ((2 : ℝ) ^ m * ((r : ℝ) ^ m + 1)) * c ^ r :=
          mul_le_mul_of_nonneg_right (h2.trans (h4.trans_le h5)) hcr
      _ = (2 : ℝ) ^ m * ((r : ℝ) ^ m * c ^ r + c ^ r) := by ring
  refine Summable.of_nonneg_of_le (fun r => ?_) hbound ((hpin.add hgeo).mul_left _)
  exact mul_nonneg (pow_nonneg (by positivity) m) (pow_nonneg hc0 r)

/-- [PROVED] The bar ceiling follows from the point comparison `τ_{p₂}^{*3} ≤ α³ I₃` together
with the critical increment, the Green shell bound and the smallness of `20(p_c - p₂)`. -/
theorem barCompare_of (hpc : pTwo < pc)
    (hshell : ∀ x : Site dd, x ≠ 0 → greenIntegral 3 0 x ≤ greenIntegral 3 0 eOne)
    (halpha : ∀ x : Site dd, cpow (tau pTwo) 3 x ≤ alpha ^ 3 * greenIntegral 3 0 x)
    (hdelta : 20 * (pc - pTwo) ≤ 787 / 100000)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) :
    classicalBarTriangle (tau pc) ≤ classicalBarMajorant := by
  rw [classicalBarTriangle_eq]
  have hI4 : (0 : ℝ) ≤ ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 := by
    have h1 : (0 : ℝ) ≤ greenIntegral 4 0 0 := by
      rw [greenIntegral_origin (n := 4) (by norm_num) (t := 0)]
      exact integral_nonneg fun k => by
        rw [pow_zero, mul_one]
        exact pow_nonneg (green_nonneg k) 4
    positivity
  set R : ℝ := max (alpha ^ 3 * greenIntegral 3 0 0 - 1) (alpha ^ 3 * greenIntegral 3 0 eOne) +
    3 * (787 / 100000) * ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 with hR
  have hbound (x : Site dd) : cpow (tau pc) 3 x - (if x = 0 then 1 else 0) ≤ R := by
    have hinc := cpow_three_critical_increment hpc hIR hdelta x
    have h0 : (0 : ℝ) ≤ ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 := hI4
    have hα0 : (0 : ℝ) ≤ alpha ^ 3 := by
      have : (0 : ℝ) ≤ alpha := by norm_num [alpha]
      positivity
    have hsup := halpha x
    rw [hR]
    by_cases hx : x = 0
    · have hmax : alpha ^ 3 * greenIntegral 3 0 0 - 1 ≤
          max (alpha ^ 3 * greenIntegral 3 0 0 - 1) (alpha ^ 3 * greenIntegral 3 0 eOne) :=
        le_max_left _ _
      subst hx
      simp only [if_true]
      linarith only [hsup, hinc, hmax]
    · have hmax : alpha ^ 3 * greenIntegral 3 0 eOne ≤
          max (alpha ^ 3 * greenIntegral 3 0 0 - 1) (alpha ^ 3 * greenIntegral 3 0 eOne) :=
        le_max_right _ _
      have hshell' : alpha ^ 3 * greenIntegral 3 0 x ≤ alpha ^ 3 * greenIntegral 3 0 eOne :=
        mul_le_mul_of_nonneg_left (hshell x hx) hα0
      simp only [hx, if_false, sub_zero]
      linarith only [hsup, hinc, hmax, hshell']
  apply csSup_le (Set.range_nonempty _)
  rintro v ⟨x, rfl⟩
  exact hbound x

/-- [PROVED] Two analytic comparisons and one point comparison imply `claim19`: the bar
ceiling from `barCompare_of`, the open ceiling from the residual, and everything else from the
results of the previous parts. -/
theorem claim19_of_comparison (hres : ClassicalTriangleResidual) : claim19 := by
  intro hgr hpc c hc htau hdelta hIR hF3
  have hB0 : 0 ≤ classicalBarTriangle (tau pc) := classicalBarTriangle_nonneg
  have hT0 : 0 ≤ classicalOpenTriangle pc (tau pc) := classicalOpenTriangle_nonneg
  have hbar : classicalBarTriangle (tau pc) ≤ classicalBarMajorant :=
    barCompare_of hpc (fun x hx => greenIntegral_three_shell hx) hres.alphaCompare hdelta hIR
  refine ⟨fun x hx => greenIntegral_three_shell hx, ?_, hbar, classicalBarMajorant_lt hgr,
    hres.openCompare, classicalOpenMajorant_lt hgr, ?_⟩
  · intro p hp
    exact ⟨sSup_V_four_one_le hp (hIR p hp), sSup_V_four_two_le hp (hIR p hp)⟩
  · exact classicalSmallness hgr hB0 hT0 hbar hres.openCompare

/-- [PROVED] The open classical triangle is `20 p_c` times the supremum of the one-step
diagram `V_{3,1}`, since the first-bond kernel is `J` and `2 d = 20`. -/
theorem classicalOpenTriangle_eq :
    classicalOpenTriangle pc (tau pc) = (20 * pc) * sSup (Set.range (V pc 3 1)) := by
  have hstep : (fun x : Site dd => if spreadAdj (d := dd) 1 0 x then 1 / (2 * (dd : ℝ)) else 0)
      = J := by
    funext x
    by_cases hx : spreadAdj (d := dd) 1 0 x
    · simp only [hx, if_true, J, dd]
      norm_num
    · simp only [hx, if_false, J]
  have hL : ∀ x : Site dd, MSF.Highdim.conv J (MSF.Highdim.conv
        (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc)) x
      = conv (conv (conv (tau pc) (tau pc)) (tau pc)) J x := by
    intro x
    rw [highdim_conv_eq J (MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc)),
      highdim_conv_eq (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc),
      highdim_conv_eq (tau pc) (tau pc),
      conv_comm (tau pc) (conv (tau pc) (tau pc))]
  have hV : Set.range (MSF.Highdim.conv J (MSF.Highdim.conv
        (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc))) = Set.range (V pc 3 1) := by
    apply congrArg Set.range
    funext x
    rw [hL x]
    show conv (conv (conv (tau pc) (tau pc)) (tau pc)) J x = conv (cpow (tau pc) 3) (Jpow 1) x
    rw [show Jpow 1 = J from Jpow_one, cpow_three_eq_conv (tau pc)]
  have hbody : classicalOpenTriangle pc (tau pc) =
      (2 * (dd : ℝ) * pc) * sSup (Set.range (MSF.Highdim.conv
        (fun x : Site dd => if spreadAdj (d := dd) 1 0 x then 1 / (2 * (dd : ℝ)) else 0)
        (MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc)))) := rfl
  rw [hbody, hstep, show (2 * (dd : ℝ) * pc) = 20 * pc from by norm_num [dd], hV]

/-- [PROVED] The one-step kernel is supported on the adjacent sites, so a convolution against it
is the finite neighbour sum. -/
theorem conv_J_eq_sum (f : Site dd → ℝ) (x : Site dd) :
    conv f J x = (1 / 20) * ∑ a ∈ unitSteps dd, f (x - a) := by
  rw [conv, tsum_eq_sum (s := unitSteps dd)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : spreadAdj (d := dd) 1 0 a := mem_unitSteps.mp ha
    simp only [J, ha', if_true]
    ring
  · intro y hy
    have hy' : ¬ spreadAdj (d := dd) 1 0 y := fun h => hy (mem_unitSteps.mpr h)
    simp only [J, hy', if_false, mul_zero]

/-- [PROVED] The third convolution power of the Green function is the torus integral of
`(1 - ĵ)^{-3} cos`. -/
theorem cpowG_three_eq_integral (y : Site dd) :
    cpow G 3 y = torusIntegral (fun k => greenSymbol k ^ 3 * Real.cos (phase k y)) := by
  rw [← greenIntegral_eq_cpow (j := 2) (by decide)]
  rw [greenIntegral_cos (n := 3) (by norm_num) (t := 0)]
  simp only [pow_zero, mul_one]

/-- [PROVED] The `J`-weighted sine sum over the unit steps vanishes: the set is stable under
negation, `J` is even there and the sine is odd, so the sum is its own negative. -/
theorem sum_sin_unitSteps_zero (k : Frequency) :
    ∑ a ∈ unitSteps dd, J a * Real.sin (phase k a) = 0 := by
  have he (a : Site dd) : a ∈ unitSteps dd ↔ -a ∈ unitSteps dd :=
    ⟨fun h => mem_unitSteps.mpr (unitStep_neg (mem_unitSteps.mp h)),
     fun h => by
      simpa only [neg_neg] using mem_unitSteps.mpr (unitStep_neg (mem_unitSteps.mp h))⟩
  have hs : (∑ a ∈ unitSteps dd, J a * Real.sin (phase k a))
      = ∑ a ∈ unitSteps dd, -(J a * Real.sin (phase k a)) :=
    Finset.sum_equiv (Equiv.neg (Site dd)) he
      (fun a _ => show J a * Real.sin (phase k a)
          = -(J (-a) * Real.sin (phase k (-a))) by
        rw [J_neg]
        have hp : phase k (-a) = -phase k a := by
          simp [phase, Finset.sum_neg_distrib]
        rw [hp, Real.sin_neg]
        ring)
  rw [Finset.sum_neg_distrib] at hs
  linarith

/-- [PROVED] The neighbour cosine sum reproduces the step symbol: expanding `cos(u - v)` the sine
part vanishes by `sum_sin_unitSteps_zero` and the cosine part is `stepSymbol k`. -/
theorem sum_cos_neighbours (k : Frequency) (x : Site dd) :
    ∑ a ∈ unitSteps dd, J a * Real.cos (phase k (x - a)) =
      stepSymbol k * Real.cos (phase k x) := by
  have hstep : stepSymbol k = ∑ a ∈ unitSteps dd, J a * Real.cos (phase k a) := by
    rw [stepSymbol, fourierReal_tsum_cos (f := J) (by simpa only [abs_of_nonneg (J_nonneg _)] using J_summable) k,
      tsum_eq_sum (s := unitSteps dd) (fun y hy => by
        have h : ¬ spreadAdj (d := dd) 1 0 y := fun hh => hy (mem_unitSteps.mpr hh)
        simp [J, h])]
  have hp (a : Site dd) : phase k (x - a) = phase k x - phase k a := by
    rw [sub_eq_add_neg, phase_add]
    have h : phase k (-a) = -phase k a := by
      simp [phase, Finset.sum_neg_distrib]
    rw [h]
    ring
  calc ∑ a ∈ unitSteps dd, J a * Real.cos (phase k (x - a))
      = ∑ a ∈ unitSteps dd, (Real.cos (phase k x) * (J a * Real.cos (phase k a))
          + Real.sin (phase k x) * (J a * Real.sin (phase k a))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hp a, Real.cos_sub]
        ring
    _ = Real.cos (phase k x) * (∑ a ∈ unitSteps dd, J a * Real.cos (phase k a))
          + Real.sin (phase k x) * (∑ a ∈ unitSteps dd, J a * Real.sin (phase k a)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = stepSymbol k * Real.cos (phase k x) := by
        rw [sum_sin_unitSteps_zero, hstep]
        ring

/-- [PROVED] On the symbol side the step symbol converts the third Green power into the difference
of the third and second powers. At a point where the step symbol equals one the Green symbol
vanishes and both sides are zero. -/
theorem greenCube_mul_stepSymbol (k : Frequency) :
    greenSymbol k ^ 3 * stepSymbol k = greenSymbol k ^ 3 - greenSymbol k ^ 2 := by
  by_cases h : stepSymbol k = 1
  · simp only [greenSymbol, h, sub_self, inv_zero]
    norm_num
  · have hne : (1 : ℝ) - stepSymbol k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hg : greenSymbol k * (1 - stepSymbol k) = 1 := by
      rw [greenSymbol]
      exact inv_mul_cancel₀ hne
    have hs : greenSymbol k * stepSymbol k = greenSymbol k - 1 := by
      nlinarith only [hg]
    calc greenSymbol k ^ 3 * stepSymbol k
        = greenSymbol k ^ 2 * (greenSymbol k * stepSymbol k) := by ring
      _ = greenSymbol k ^ 2 * (greenSymbol k - 1) := by rw [hs]
      _ = greenSymbol k ^ 3 - greenSymbol k ^ 2 := by ring

/-- [PROVED] The neighbour sum against `J` of the Green cube is the torus integral of
`(1 - ĵ)^{-3} ĵ cos`: a finite sum of integrals, so the sum moves inside and the trigonometric
identity `sum_cos_neighbours` applies. -/
theorem conv_cpowG_three_eq_integral (x : Site dd) :
    conv (cpow G 3) J x =
      torusIntegral (fun k => greenSymbol k ^ 3 * (stepSymbol k * Real.cos (phase k x))) := by
  have hweight : (1 / 20) * ∑ a ∈ unitSteps dd, cpow G 3 (x - a)
      = ∑ a ∈ unitSteps dd, J a * cpow G 3 (x - a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : spreadAdj (d := dd) 1 0 a := mem_unitSteps.mp ha
    simp only [J, ha', if_true]
  rw [conv_J_eq_sum, hweight]
  have hstep : ∀ a ∈ unitSteps dd, J a * cpow G 3 (x - a)
      = ∫ k, J a * (greenSymbol k ^ 3 * Real.cos (phase k (x - a))) ∂torusMeasure := by
    intro a _
    rw [cpowG_three_eq_integral (x - a), torusIntegral, integral_const_mul]
  calc ∑ a ∈ unitSteps dd, J a * cpow G 3 (x - a)
      = ∑ a ∈ unitSteps dd,
          ∫ k, J a * (greenSymbol k ^ 3 * Real.cos (phase k (x - a))) ∂torusMeasure :=
        Finset.sum_congr rfl hstep
    _ = ∫ k, ∑ a ∈ unitSteps dd,
          J a * (greenSymbol k ^ 3 * Real.cos (phase k (x - a))) ∂torusMeasure := by
        rw [MeasureTheory.integral_finsetSum]
        intro a _
        exact (integrable_cos_mul (integrable_green_power (n := 3) (by norm_num)) (x - a)).const_mul (J a)
    _ = torusIntegral (fun k => greenSymbol k ^ 3 * (stepSymbol k * Real.cos (phase k x))) := by
        rw [torusIntegral]
        congr 1
        funext k
        rw [← sum_cos_neighbours k x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring

/-- [PROVED] `claim:classical-BT`, the neighbour identity: convolving the third Green power
against the step kernel gives the difference of the third and second Green integrals. -/
theorem conv_cpowG_three_eq_diff (x : Site dd) :
    conv (cpow G 3) J x = greenIntegral 3 0 x - greenIntegral 2 0 x := by
  have h3 : (∫ k, greenSymbol k ^ 3 * Real.cos (phase k x) ∂torusMeasure) = greenIntegral 3 0 x := by
    change torusIntegral (fun k => greenSymbol k ^ 3 * Real.cos (phase k x)) = greenIntegral 3 0 x
    rw [← cpowG_three_eq_integral x]
    exact (congrFun (greenIntegral_eq_cpow (j := 2) (by decide)) x).symm
  have h2 : (∫ k, greenSymbol k ^ 2 * Real.cos (phase k x) ∂torusMeasure) = greenIntegral 2 0 x := by
    change torusIntegral (fun k => greenSymbol k ^ 2 * Real.cos (phase k x)) = greenIntegral 2 0 x
    rw [greenIntegral_cos (n := 2) (by norm_num) (t := 0) (x := x)]
    simp only [pow_zero, mul_one]
  calc conv (cpow G 3) J x
      = torusIntegral (fun k => greenSymbol k ^ 3 * (stepSymbol k * Real.cos (phase k x))) :=
        conv_cpowG_three_eq_integral x
    _ = torusIntegral (fun k => (greenSymbol k ^ 3 - greenSymbol k ^ 2) * Real.cos (phase k x)) := by
        change (∫ k, greenSymbol k ^ 3 * (stepSymbol k * Real.cos (phase k x)) ∂torusMeasure)
          = ∫ k, (greenSymbol k ^ 3 - greenSymbol k ^ 2) * Real.cos (phase k x) ∂torusMeasure
        congr 1
        funext k
        rw [← mul_assoc, greenCube_mul_stepSymbol k]
    _ = torusIntegral (fun k => greenSymbol k ^ 3 * Real.cos (phase k x))
          - torusIntegral (fun k => greenSymbol k ^ 2 * Real.cos (phase k x)) := by
        change (∫ k, (greenSymbol k ^ 3 - greenSymbol k ^ 2) * Real.cos (phase k x) ∂torusMeasure)
          = (∫ k, greenSymbol k ^ 3 * Real.cos (phase k x) ∂torusMeasure)
            - ∫ k, greenSymbol k ^ 2 * Real.cos (phase k x) ∂torusMeasure
        simp only [sub_mul]
        rw [MeasureTheory.integral_sub
          (integrable_cos_mul (integrable_green_power (n := 3) (by norm_num)) x)
          (integrable_cos_mul (integrable_green_power (n := 2) (by norm_num)) x)]
    _ = greenIntegral 3 0 x - greenIntegral 2 0 x := by
        change (∫ k, greenSymbol k ^ 3 * Real.cos (phase k x) ∂torusMeasure)
          - (∫ k, greenSymbol k ^ 2 * Real.cos (phase k x) ∂torusMeasure)
          = greenIntegral 3 0 x - greenIntegral 2 0 x
        rw [h3, h2]

/-- [PROVED] The second Green integral is nonnegative: it is a convolution of the nonnegative
Green kernel with itself. -/
theorem greenIntegral_two_nonneg (x : Site dd) : 0 ≤ greenIntegral 2 0 x := by
  have heq : greenIntegral 2 0 x = conv G G x := by
    rw [congrFun (greenIntegral_eq_cpow (j := 1) (by decide)) x]
    rw [show cpow G 2 = conv (cpow G 1) G from rfl, show cpow G 1 = G from conv_delta_left G]
  rw [heq, conv]
  exact tsum_nonneg fun y => mul_nonneg (G_nonneg (x - y)) (G_nonneg y)

/-- [PROVED] The step kernel applied to the third Green power is bounded by the value at a unit
vector. At the origin every neighbour is a unit vector, so the shell bound applies termwise;
elsewhere the neighbour identity `D * I_3 = I_3 - I_2` and nonnegativity of `I_2` reduce it to the
shell bound again. -/
theorem greenStep_le_unit (x : Site dd) :
    conv (cpow G 3) J x ≤ greenIntegral 3 0 eOne := by
  by_cases hx : x = 0
  · subst hx
    rw [conv_J_eq_sum]
    have hterm : ∀ a ∈ unitSteps dd, cpow G 3 (0 - a) ≤ greenIntegral 3 0 eOne := by
      intro a ha
      have hane : a ≠ 0 := by
        intro h
        rw [h] at ha
        have h' : spreadAdj (d := dd) 1 0 (0 : Site dd) := mem_unitSteps.mp ha
        simp [spreadAdj] at h'
      have hne : (-a : Site dd) ≠ 0 := neg_ne_zero.mpr hane
      rw [zero_sub, ← congrFun (greenIntegral_eq_cpow (j := 2) (by decide)) (-a)]
      exact greenIntegral_three_shell hne
    calc (1 / 20) * ∑ a ∈ unitSteps dd, cpow G 3 ((0 : Site dd) - a)
        ≤ (1 / 20) * ∑ a ∈ unitSteps dd, greenIntegral 3 0 eOne := by
          gcongr with a ha
          exact hterm a ha
      _ = greenIntegral 3 0 eOne := by
          rw [Finset.sum_const, card_unitSteps, nsmul_eq_mul]
          ring
  · rw [conv_cpowG_three_eq_diff]
    have h1 : greenIntegral 3 0 x - greenIntegral 2 0 x ≤ greenIntegral 3 0 x := by
      linarith [greenIntegral_two_nonneg x]
    exact le_trans h1 (greenIntegral_three_shell hx)

/-- [PROVED] The one-step diagram at the critical parameter is bounded by `alpha^3 I_3(e_1)` plus
the increment. The neighbour sum is finite, so the pointwise increment and the point comparison can
be applied termwise, and the Green version of the same sum is `greenStep_le_unit`. -/
theorem V_three_one_le (hpc : pTwo < pc)
    (halpha : ∀ x : Site dd, cpow (tau pTwo) 3 x ≤ alpha ^ 3 * greenIntegral 3 0 x)
    (hdelta : 20 * (pc - pTwo) ≤ 787 / 100000)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (x : Site dd) :
    V pc 3 1 x ≤ alpha ^ 3 * greenIntegral 3 0 eOne +
      3 * (787 / 100000) * ((5 / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
  have hV : V pc 3 1 x = (1 / 20) * ∑ a ∈ unitSteps dd, cpow (tau pc) 3 (x - a) := by
    rw [V, cpow_three_eq_conv, show Jpow 1 = J from Jpow_one, conv_J_eq_sum]
  have hG : (1 / 20) * ∑ a ∈ unitSteps dd, greenIntegral 3 0 (x - a) = conv (cpow G 3) J x := by
    rw [conv_J_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrFun (greenIntegral_eq_cpow (j := 2) (by decide)) (x - a)
  have hC : (0 : ℝ) ≤ 3 * (787 / 100000) * ((5 / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
    have h4 : (0 : ℝ) ≤ greenIntegral 4 0 0 := (greenIntegral_pos (by norm_num) (by norm_num)).le
    have ha : (0 : ℝ) < alpha := by norm_num [alpha]
    positivity
  rw [hV]
  have hterm : ∀ a ∈ unitSteps dd, cpow (tau pc) 3 (x - a) ≤
      alpha ^ 3 * greenIntegral 3 0 (x - a) +
        3 * (787 / 100000) * ((5 / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
    intro a _
    have hinc := cpow_three_critical_increment hpc hIR hdelta (x - a)
    have hal := halpha (x - a)
    linarith only [hinc, hal]
  have hsum : (1 / 20) * ∑ a ∈ unitSteps dd, cpow (tau pc) 3 (x - a)
      ≤ (1 / 20) * ∑ a ∈ unitSteps dd, (alpha ^ 3 * greenIntegral 3 0 (x - a) +
          3 * (787 / 100000) * ((5 / 4 * alpha) ^ 4 * greenIntegral 4 0 0)) := by
    gcongr with a ha
    exact hterm a ha
  have hsplit : (1 / 20) * ∑ a ∈ unitSteps dd, (alpha ^ 3 * greenIntegral 3 0 (x - a) +
        3 * (787 / 100000) * ((5 / 4 * alpha) ^ 4 * greenIntegral 4 0 0))
      = alpha ^ 3 * conv (cpow G 3) J x +
        3 * (787 / 100000) * ((5 / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_unitSteps, nsmul_eq_mul,
      ← hG]
    ring
  have hstep := greenStep_le_unit x
  have ha0 : (0 : ℝ) ≤ alpha ^ 3 := by
    have ha : (0 : ℝ) < alpha := by norm_num [alpha]
    positivity
  rw [hsplit] at hsum
  nlinarith only [hsum, hstep, ha0, hC]

/-- [PROVED] The increment of `D * tau_p^{*3}` between `pTwo` and a subcritical parameter, with
the increment carried through the two-bond diagram: this is the estimate the open ceiling needs,
because `T` carries an extra `D` that the plain cube increment loses. -/
theorem V_three_one_increment {q : ℝ} (hq : q ∈ Ioo pTwo pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) (x : Site dd) :
    V q 3 1 x ≤ V pTwo 3 1 x + 60 * (q - pTwo) *
      (((5 : ℝ) / 4 * alpha) ^ 4 *
        (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0)) := by
  set M : ℝ := 60 * (((5 : ℝ) / 4 * alpha) ^ 4 *
    (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0)) with hM
  obtain ⟨r, hqr, hrpc⟩ := exists_between hq.2
  have hp0 : (0 : ℝ) < pTwo := by norm_num [pTwo]
  have hr : r ∈ Ioo (0 : ℝ) pc := ⟨hp0.trans (hq.1.trans hqr), hrpc⟩
  have hdiff : ∀ s ∈ Icc (pTwo : ℝ) q, DifferentiableAt ℝ (fun t => V t 3 1 x) s := by
    intro s hs
    exact V_three_differentiableAt hr ⟨hp0.trans_le hs.1, lt_of_le_of_lt hs.2 hqr⟩ 3 1 x
  have hderiv : ∀ s ∈ interior (Icc (pTwo : ℝ) q),
      (0 : ℝ) ≤ deriv (fun t => M * t - V t 3 1 x) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs0 : (0 : ℝ) < s := hp0.trans hs.1
    have hsr : s < r := lt_trans hs.2 hqr
    have hdv : DifferentiableAt ℝ (fun t => V t 3 1 x) s :=
      V_three_differentiableAt hr ⟨hs0, hsr⟩ 3 1 x
    have hd : deriv (fun t => M * t - V t 3 1 x) s = M - deriv (fun t => V t 3 1 x) s := by
      have h1 : HasDerivAt (fun t : ℝ => M * t) M s := by
        simpa using (hasDerivAt_id s).const_mul M
      exact (h1.sub hdv.hasDerivAt).deriv
    rw [hd]
    have hb : deriv (fun t => V t 3 1 x) s ≤ M := by
      have hlb := V_deriv_le ⟨hs0, hsr⟩ hr 3 1 x
      norm_num at hlb
      have hsIco : s ∈ Ico pTwo pc := ⟨hs.1.le, hs.2.trans hq.2⟩
      have h42 := V_four_two_le hsIco (hIR s hsIco) x
      have h60 : (0 : ℝ) ≤ 60 := by norm_num
      have hmul : 60 * V s 4 2 x ≤ 60 * (((5 : ℝ) / 4 * alpha) ^ 4 *
          (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0)) :=
        mul_le_mul_of_nonneg_left h42 h60
      rw [hM]
      linarith only [hlb, hmul]
    linarith only [hb]
  have hcont : ContinuousOn (fun t => M * t - V t 3 1 x) (Icc (pTwo : ℝ) q) := by
    intro s hs
    exact ((differentiableAt_id.const_mul M).sub (hdiff s hs)).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ (fun t => M * t - V t 3 1 x)
      (interior (Icc (pTwo : ℝ) q)) := by
    intro s hs
    exact ((differentiableAt_id.const_mul M).sub
      (hdiff s (interior_subset hs))).differentiableWithinAt
  have hmono : MonotoneOn (fun t => M * t - V t 3 1 x) (Icc (pTwo : ℝ) q) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiffOn hderiv
  have hle := hmono (left_mem_Icc.mpr hq.1.le) (right_mem_Icc.mpr hq.1.le) hq.1.le
  change M * pTwo - V pTwo 3 1 x ≤ M * q - V q 3 1 x at hle
  rw [hM] at hle
  nlinarith only [hle]

/-- [PROVED] The critical `l = 1` increment, obtained by passing to `p_c` through the `ENNReal`
power, which is the monotone limit of the subcritical powers. -/
theorem V_three_one_le_critical (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (hdelta : 20 * (pc - pTwo) ≤ 787 / 100000) (x : Site dd) :
    V pc 3 1 x ≤ V pTwo 3 1 x + 3 * (787 / 100000) *
      (((5 : ℝ) / 4 * alpha) ^ 4 *
        (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0)) := by
  set W : ℝ := ((5 : ℝ) / 4 * alpha) ^ 4 *
    (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0) with hW
  have hW0 : (0 : ℝ) ≤ W := by
    have h := V_four_two_le (p := pTwo) ⟨le_rfl, hpc⟩
      (fun k hk hk0 => hIR pTwo ⟨le_rfl, hpc⟩ k hk hk0) 0
    have hv := V_nonneg pTwo 4 2 0
    rw [hW]
    linarith only [h, hv]
  set R : ℝ := V pTwo 3 1 x + 3 * (787 / 100000) * W with hR
  have hR0 : (0 : ℝ) ≤ R := by
    have h1 : (0 : ℝ) ≤ V pTwo 3 1 x := V_nonneg pTwo 3 1 x
    have h2 : (0 : ℝ) ≤ 3 * (787 / 100000) * W := by
      have hd : (0 : ℝ) ≤ (787 / 100000 : ℝ) := by norm_num
      exact mul_nonneg (mul_nonneg (by norm_num) hd) hW0
    rw [hR]
    linarith only [h1, h2]
  have hstep : ∀ i : ℕ, V (approachCritical pTwo i) 3 1 x ≤ R := by
    intro i
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      rw [hR]
      have h0 : approachCritical pTwo 0 = pTwo := by
        simp [approachCritical]
      rw [h0]
      have h2 : (0 : ℝ) ≤ 3 * (787 / 100000) * W := by
        have hd : (0 : ℝ) ≤ (787 / 100000 : ℝ) := by norm_num
        exact mul_nonneg (mul_nonneg (by norm_num) hd) hW0
      linarith only [h2]
    · have hmem := approachCritical_mem hpc i
      have hq : approachCritical pTwo i ∈ Ioo pTwo pc :=
        ⟨approachCritical_gt hpc hi.ne', hmem.2⟩
      have h1 := V_three_one_increment hq hIR x
      have hqle : approachCritical pTwo i - pTwo ≤ pc - pTwo := by linarith only [hmem.2.le]
      have hmul : 60 * (approachCritical pTwo i - pTwo) ≤ 3 * (787 / 100000) := by
        nlinarith only [hqle, hdelta]
      have hstep2 : 60 * (approachCritical pTwo i - pTwo) * W ≤ 3 * (787 / 100000) * W :=
        mul_le_mul_of_nonneg_right hmul hW0
      rw [hW] at hstep2
      rw [hR, hW]
      linarith only [h1, hstep2]
  have hmain : ENNReal.ofReal (V pc 3 1 x) ≤ ENNReal.ofReal R := by
    have hA : ENNReal.ofReal (V pc 3 1 x) ≤
        econv (ENNReal.ofReal ∘ cpow (tau pc) 3) (ENNReal.ofReal ∘ Jpow 1) x := by
      rw [V]
      exact ofReal_conv_le_econv (cpow_nonneg_of_nonneg (tau_nonneg pc) 3) (Jpow_nonneg 1) x
    have hB : econv (ENNReal.ofReal ∘ cpow (tau pc) 3) (ENNReal.ofReal ∘ Jpow 1) x
        ≤ econv (positivePower pc 3) (ENNReal.ofReal ∘ Jpow 1) x :=
      ENNReal.tsum_le_tsum fun y =>
        mul_le_mul' (ofReal_cpow_le_positivePower 3 (x - y)) le_rfl
    have hC : econv (positivePower pc 3) (ENNReal.ofReal ∘ Jpow 1) x
        = ⨆ i, ENNReal.ofReal (V (approachCritical pTwo i) 3 1 x) := by
      rw [positivePower_critical hpc 3]
      have hconst : (⨆ _i : ℕ, (ENNReal.ofReal ∘ Jpow 1)) = (ENNReal.ofReal ∘ Jpow 1) := iSup_const
      rw [← hconst,
        econv_iSup _ _ (fun _ _ hij => positivePower_mono (approachCritical_mono hpc.le hij) 3)
          (fun _ _ _ _ => le_rfl)]
      refine iSup_congr fun i => ?_
      have hmem := approachCritical_mem hpc i
      have hp0 : (0 : ℝ) < pTwo := by norm_num [pTwo]
      have hsum : Summable (tau (approachCritical pTwo i)) :=
        subcritical_tau_summable ⟨hp0.trans_le hmem.1, hmem.2⟩
      have hJ : Summable (Jpow 1) := by rw [Jpow_one]; exact J_summable
      rw [positivePower_of_summable hsum 3,
        econv_ofReal_apply (cpow_nonneg_of_nonneg (tau_nonneg _) 3) (Jpow_nonneg 1) x
          (summable_conv_term (cpow_summable hsum (tau_nonneg _) 3).1 hJ (cpow_nonneg_of_nonneg (tau_nonneg _) 3) (Jpow_nonneg 1) x)]
      rfl
    calc ENNReal.ofReal (V pc 3 1 x)
        ≤ econv (positivePower pc 3) (ENNReal.ofReal ∘ Jpow 1) x := le_trans hA hB
      _ = ⨆ i, ENNReal.ofReal (V (approachCritical pTwo i) 3 1 x) := hC
      _ ≤ ENNReal.ofReal R := iSup_le fun i => ENNReal.ofReal_le_ofReal (hstep i)
  by_contra hcon
  rw [not_le] at hcon
  have hpos : (0 : ℝ) < V pc 3 1 x := lt_of_le_of_lt hR0 hcon
  have hlt : ENNReal.ofReal R < ENNReal.ofReal (V pc 3 1 x) := by
    rw [ENNReal.ofReal_lt_ofReal_iff hpos]
    exact hcon
  exact absurd hmain (not_le.mpr hlt)

/-- [PROVED] The subcritical cube transported through the neighbour sum is bounded by `alpha^3` times
the Green neighbour sum. -/
theorem V_three_one_le_alpha
    (halpha : ∀ x : Site dd, cpow (tau pTwo) 3 x ≤ alpha ^ 3 * greenIntegral 3 0 x)
    (x : Site dd) : V pTwo 3 1 x ≤ alpha ^ 3 * conv (cpow G 3) J x := by
  have hV : V pTwo 3 1 x = (1 / 20) * ∑ a ∈ unitSteps dd, cpow (tau pTwo) 3 (x - a) := by
    rw [V, cpow_three_eq_conv, show Jpow 1 = J from Jpow_one, conv_J_eq_sum]
  have hG : (1 / 20) * ∑ a ∈ unitSteps dd, greenIntegral 3 0 (x - a) = conv (cpow G 3) J x := by
    rw [conv_J_eq_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ =>
      congrFun (greenIntegral_eq_cpow (j := 2) (by decide)) (x - a)
  have ha0 : (0 : ℝ) ≤ alpha ^ 3 := by
    have ha : (0 : ℝ) < alpha := by norm_num [alpha]
    positivity
  have hmono : ∑ a ∈ unitSteps dd, cpow (tau pTwo) 3 (x - a)
      ≤ ∑ a ∈ unitSteps dd, alpha ^ 3 * greenIntegral 3 0 (x - a) :=
    Finset.sum_le_sum (fun a _ => halpha (x - a))
  calc V pTwo 3 1 x = (1 / 20) * ∑ a ∈ unitSteps dd, cpow (tau pTwo) 3 (x - a) := hV
    _ ≤ (1 / 20) * ∑ a ∈ unitSteps dd, alpha ^ 3 * greenIntegral 3 0 (x - a) := by
        exact mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = alpha ^ 3 * ((1 / 20) * ∑ a ∈ unitSteps dd, greenIntegral 3 0 (x - a)) := by
        rw [← Finset.mul_sum]
        ring
    _ = alpha ^ 3 * conv (cpow G 3) J x := by rw [hG]

/-- [PROVED] `claim:classical-BT`, the open triangle ceiling: `T <= classicalOpenMajorant`, from the
point comparison, the critical `l = 1` increment and the Green shell bound. -/
theorem openCompare_proved (hpc : pTwo < pc)
    (halpha : ∀ x : Site dd, cpow (tau pTwo) 3 x ≤ alpha ^ 3 * greenIntegral 3 0 x)
    (hdelta : 20 * (pc - pTwo) ≤ 787 / 100000)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) :
    classicalOpenTriangle pc (tau pc) ≤ classicalOpenMajorant := by
  set W : ℝ := ((5 : ℝ) / 4 * alpha) ^ 4 *
    (greenIntegral 4 0 0 - 2 * greenIntegral 3 0 0 + greenIntegral 2 0 0) with hW
  have hW0 : (0 : ℝ) ≤ W := by
    have h := V_four_two_le (p := pTwo) ⟨le_rfl, hpc⟩
      (fun k hk hk0 => hIR pTwo ⟨le_rfl, hpc⟩ k hk hk0) 0
    have hv := V_nonneg pTwo 4 2 0
    rw [hW]
    linarith only [h, hv]
  have ha0 : (0 : ℝ) ≤ alpha ^ 3 := by
    have ha : (0 : ℝ) < alpha := by norm_num [alpha]
    positivity
  have hb0 : (0 : ℝ) ≤ 3 * (787 / 100000) * W := by
    have hd : (0 : ℝ) ≤ (787 / 100000 : ℝ) := by norm_num
    exact mul_nonneg (mul_nonneg (by norm_num) hd) hW0
  have hbound : ∀ x : Site dd,
      V pc 3 1 x ≤ alpha ^ 3 * greenIntegral 3 0 eOne + 3 * (787 / 100000) * W := by
    intro x
    have h1 := V_three_one_le_critical hpc hIR hdelta x
    have h2 := V_three_one_le_alpha halpha x
    have h3 := greenStep_le_unit x
    have h4 := mul_le_mul_of_nonneg_left h3 ha0
    rw [← hW] at h1
    linarith only [h1, h2, h4]
  have hsup : sSup (Set.range (V pc 3 1)) ≤
      alpha ^ 3 * greenIntegral 3 0 eOne + 3 * (787 / 100000) * W := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro v ⟨x, rfl⟩
    exact hbound x
  have hfac : (0 : ℝ) ≤ alpha ^ 3 * greenIntegral 3 0 eOne + 3 * (787 / 100000) * W :=
    le_trans (V_nonneg pc 3 1 0) (hbound 0)
  have h20 : 20 * pc ≤ 20 * pTwo + 787 / 100000 := by linarith only [hdelta]
  have hpc0 : (0 : ℝ) ≤ 20 * pc := by
    have hp0 : (0 : ℝ) < pTwo := by norm_num [pTwo]
    linarith only [hp0, hpc]
  rw [classicalOpenTriangle_eq]
  calc (20 * pc) * sSup (Set.range (V pc 3 1))
      ≤ (20 * pc) * (alpha ^ 3 * greenIntegral 3 0 eOne + 3 * (787 / 100000) * W) :=
        mul_le_mul_of_nonneg_left hsup hpc0
    _ ≤ (20 * pTwo + 787 / 100000) *
          (alpha ^ 3 * greenIntegral 3 0 eOne + 3 * (787 / 100000) * W) :=
        mul_le_mul_of_nonneg_right h20 hfac
    _ = classicalOpenMajorant := by
        rw [classicalOpenMajorant, hW]
        ring

/-- [PROVED] The `ENNReal` three-fold convolution of the Green kernel is `ofReal` of the third
Green power. This is the finiteness statement that the real series cannot supply directly: it is
built from `greenSeries_succ` and `cpowG_eq_greenSeries`. -/
theorem econv_three_green :
    econv (econv (ENNReal.ofReal ∘ G) (ENNReal.ofReal ∘ G)) (ENNReal.ofReal ∘ G)
      = ENNReal.ofReal ∘ cpow G 3 := by
  have h0 : (ENNReal.ofReal ∘ G) = greenSeries 0 := (greenSeries_zero).symm
  rw [h0, greenSeries_succ 0, greenSeries_succ 1]
  exact (cpowG_eq_greenSeries 2 (by decide)).symm

/-- [PROVED] The two-fold `ENNReal` Green convolution is `ofReal` of the second Green power. -/
theorem econv_two_green :
    econv (ENNReal.ofReal ∘ G) (ENNReal.ofReal ∘ G) = ENNReal.ofReal ∘ cpow G 2 := by
  rw [show (ENNReal.ofReal ∘ G) = greenSeries 0 from (greenSeries_zero).symm, greenSeries_succ 0]
  exact (cpowG_eq_greenSeries 1 (by decide)).symm

/-- [PROVED] `alphaCompare`: the point comparison of the subcritical cube with the third Green
integral. The three-fold real convolution converges because its `ENNReal` counterpart is finite
(`econv_three_green`). -/
theorem alphaCompare_proved (hpc : pTwo < pc)
    (htau : ∀ x : Site dd, tau pTwo x ≤ alpha * G x) (x : Site dd) :
    cpow (tau pTwo) 3 x ≤ alpha ^ 3 * greenIntegral 3 0 x := by
  have hG2 : ∀ z : Site dd, Summable (fun y => G (z - y) * G y) := fun z =>
    green_conv_summable G_nonneg G_nonneg summable_G_square summable_G_square z
  have hG3 : ∀ z : Site dd, Summable (fun y => cpow G 2 (z - y) * G y) := by
    intro z
    refine summable_of_econv_ne_top (cpow_nonneg_of_nonneg G_nonneg 2) G_nonneg ?_
    rw [← econv_two_green, congrFun econv_three_green z]
    exact ENNReal.ofReal_ne_top
  calc cpow (tau pTwo) 3 x ≤ alpha ^ 3 * cpow G 3 x :=
        cpow_three_le_alpha_cpow_G hpc htau hG2 hG3 x
    _ = alpha ^ 3 * greenIntegral 3 0 x := by
        rw [greenIntegral_eq_cpow (j := 2) (by decide)]

/-- [PROVED] `claim19` with no residual: both comparisons are now theorems
(`alphaCompare_proved`, `openCompare_proved`). -/
theorem claim19_proved : claim19 := by
  intro hgr hpc c hc htau hdelta hIR hF3
  have halpha : ∀ x : Site dd, cpow (tau pTwo) 3 x ≤ alpha ^ 3 * greenIntegral 3 0 x :=
    fun x => alphaCompare_proved hpc htau x
  have hopen : classicalOpenTriangle pc (tau pc) ≤ classicalOpenMajorant :=
    openCompare_proved hpc halpha hdelta hIR
  have hB0 : 0 ≤ classicalBarTriangle (tau pc) := classicalBarTriangle_nonneg
  have hT0 : 0 ≤ classicalOpenTriangle pc (tau pc) := classicalOpenTriangle_nonneg
  have hbar : classicalBarTriangle (tau pc) ≤ classicalBarMajorant :=
    barCompare_of hpc (fun x hx => greenIntegral_three_shell hx) halpha hdelta hIR
  refine ⟨fun x hx => greenIntegral_three_shell hx, ?_, hbar, classicalBarMajorant_lt hgr,
    hopen, classicalOpenMajorant_lt hgr, ?_⟩
  · intro p hp
    exact ⟨sSup_V_four_one_le hp (hIR p hp), sSup_V_four_two_le hp (hIR p hp)⟩
  · exact classicalSmallness hgr hB0 hT0 hbar hopen

/-- [PROVED] Translation invariance of a lattice `tsum`. -/
theorem tsum_add_right_eq {g : Site dd → ℝ≥0∞} (x : Site dd) :
    (∑' y : Site dd, g (y + x)) = ∑' y : Site dd, g y :=
  Equiv.tsum_eq (Equiv.addRight x) g

/-- [PROVED] Translation invariance of a lattice `tsum` in the subtrahend. -/
theorem tsum_sub_right_eq {g : Site dd → ℝ≥0∞} (x : Site dd) :
    (∑' y : Site dd, g (y - x)) = ∑' y : Site dd, g y :=
  Equiv.tsum_eq (Equiv.subRight x) g

/-- [PROVED] The inner double sum of `triangleWithLastLeg` is the three-fold `ENNReal`
convolution: the substitution `y -> y - x` matches the index pattern of `econv`. -/
theorem triangle_inner_eq (p : ℝ) (last : Site dd → ℝ≥0∞) (a : Site dd) :
    (∑' x : Site dd, ∑' y : Site dd,
        (ENNReal.ofReal ∘ tau p) x * (ENNReal.ofReal ∘ tau p) (y - x) * last (a - y))
      = econv (econv last (ENNReal.ofReal ∘ tau p)) (ENNReal.ofReal ∘ tau p) a := by
  simp only [econv]
  have hL : (∑' x : Site dd, ∑' y : Site dd,
        (ENNReal.ofReal ∘ tau p) x * (ENNReal.ofReal ∘ tau p) (y - x) * last (a - y))
      = ∑' x : Site dd, (ENNReal.ofReal ∘ tau p) x *
          ∑' y : Site dd, (ENNReal.ofReal ∘ tau p) y * last ((a - x) - y) := by
    refine tsum_congr fun x => ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [← tsum_sub_right_eq (x := x)
      (g := fun y => (ENNReal.ofReal ∘ tau p) y * last ((a - x) - y))]
    refine tsum_congr fun y => ?_
    congr 2
    abel
  have hR : (∑' x : Site dd, (∑' y : Site dd,
        last ((a - x) - y) * (ENNReal.ofReal ∘ tau p) y) * (ENNReal.ofReal ∘ tau p) x)
      = ∑' x : Site dd, (ENNReal.ofReal ∘ tau p) x *
          ∑' y : Site dd, (ENNReal.ofReal ∘ tau p) y * last ((a - x) - y) := by
    refine tsum_congr fun x => ?_
    rw [mul_comm (∑' y : Site dd, last ((a - x) - y) * (ENNReal.ofReal ∘ tau p) y)
      ((ENNReal.ofReal ∘ tau p) x)]
    congr 1
    refine tsum_congr fun y => ?_
    rw [mul_comm (last ((a - x) - y)) ((ENNReal.ofReal ∘ tau p) y)]
  rw [hL, ← hR]

/-- [PROVED] `ofReal` commutes with the lattice supremum: the bridge between the `ENNReal` sup in
`triangleWithLastLeg` and the real `sSup` in `T'`. -/
theorem iSup_ofReal_eq_ofReal_sSup {u : Site dd → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hb : BddAbove (Set.range u)) :
    (⨆ x : Site dd, ENNReal.ofReal (u x)) = ENNReal.ofReal (sSup (Set.range u)) := by
  refine le_antisymm (iSup_le fun x => ENNReal.ofReal_le_ofReal (le_csSup hb ⟨x, rfl⟩)) ?_
  by_cases hS : (⨆ x : Site dd, ENNReal.ofReal (u x)) = ⊤
  · rw [hS]
    exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal hS]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro v ⟨x, rfl⟩
    have h1 : ENNReal.ofReal (u x) ≤ ⨆ x : Site dd, ENNReal.ofReal (u x) :=
      le_iSup (fun x => ENNReal.ofReal (u x)) x
    calc u x = (ENNReal.ofReal (u x)).toReal := (ENNReal.toReal_ofReal (hu x)).symm
      _ ≤ (⨆ x : Site dd, ENNReal.ofReal (u x)).toReal := ENNReal.toReal_mono hS h1

/-- [PROVED] The two-fold `ENNReal` Green convolution is dominated by the three-fold one, because
`tau p 0 = 1`: the term at `x = 0` of the inner sum is exactly the two-fold value. -/
theorem econv_two_le_three (p : ℝ) (y : Site dd) :
    econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p) y
      ≤ econv (econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p))
          (ENNReal.ofReal ∘ tau p) y := by
  have h0 : (ENNReal.ofReal ∘ tau p) 0 = 1 := by
    simp only [Function.comp_apply, tau_root]
    exact ENNReal.ofReal_one
  calc econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p) y
      = econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p) (y - 0)
          * (ENNReal.ofReal ∘ tau p) 0 := by rw [sub_zero, h0, mul_one]
    _ ≤ ∑' (x : Site dd), econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p) (y - x)
          * (ENNReal.ofReal ∘ tau p) x :=
        ENNReal.le_tsum
          (f := fun x : Site dd => econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p) (y - x)
            * (ENNReal.ofReal ∘ tau p) x) 0
    _ = econv (econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p))
          (ENNReal.ofReal ∘ tau p) y := rfl

/-- [PROVED] Where the triple `ENNReal` convolution is finite, the double one is `ofReal` of the
second Green power: finiteness gives the real summability by `summable_of_econv_ne_top`. -/
theorem econv_two_eq_ofReal (p : ℝ) (y : Site dd)
    (h : econv (econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p))
        (ENNReal.ofReal ∘ tau p) y < ⊤) :
    econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p) y
      = ENNReal.ofReal (cpow (tau p) 2 y) := by
  have h2 : econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p) y < ⊤ :=
    lt_of_le_of_lt (econv_two_le_three p y) h
  have hs : Summable (fun z => tau p (y - z) * tau p z) :=
    summable_of_econv_ne_top (tau_nonneg p) (tau_nonneg p) (ne_of_lt h2)
  rw [econv_ofReal_apply (tau_nonneg p) (tau_nonneg p) y hs, ← cpow_two]

/-- [PROVED] Where the triple `ENNReal` convolution is finite at every point, it is `ofReal` of the
third Green power. -/
theorem econv_three_eq_ofReal (p : ℝ)
    (hfin : ∀ y : Site dd, econv (econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p))
        (ENNReal.ofReal ∘ tau p) y < ⊤) (a : Site dd) :
    econv (econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p))
        (ENNReal.ofReal ∘ tau p) a = ENNReal.ofReal (cpow (tau p) 3 a) := by
  have hfun : (econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ tau p))
      = (ENNReal.ofReal ∘ cpow (tau p) 2) := by
    funext y
    exact econv_two_eq_ofReal p y (hfin y)
  have h' : econv (ENNReal.ofReal ∘ cpow (tau p) 2) (ENNReal.ofReal ∘ tau p) a < ⊤ := hfun ▸ hfin a
  rw [hfun, econv_ofReal_apply (cpow_nonneg_of_nonneg (tau_nonneg p) 2) (tau_nonneg p) a
    (summable_of_econv_ne_top (cpow_nonneg_of_nonneg (tau_nonneg p) 2) (tau_nonneg p) (ne_of_lt h')),
    cpow_two, ← cpow_three_eq_conv]

/-- [PROVED] `BCHSS.plainTriangle pc = ofReal T'`: the `ENNReal` triangle is the supremum of the
three-fold `ENNReal` Green convolution (`triangle_inner_eq`), which is `ofReal` of the third real
power wherever finite, and `ofReal` commutes with the supremum
(`iSup_ofReal_eq_ofReal_sSup`). Finiteness is the hypothesis `plainTriangle pc < inf`. -/
theorem plainTriangle_eq_ofReal (hfin : BCHSS.plainTriangle pc < ⊤) :
    BCHSS.plainTriangle pc = ENNReal.ofReal (sSup (Set.range (cpow (tau pc) 3))) := by
  have hu : ∀ x : Site dd, 0 ≤ cpow (tau pc) 3 x := cpow_nonneg_of_nonneg (tau_nonneg pc) 3
  have hplain : BCHSS.plainTriangle pc
      = ⨆ a : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
          (ENNReal.ofReal ∘ tau pc) a := by
    rw [BCHSS.plainTriangle, triangleWithLastLeg]
    exact iSup_congr fun a =>
      triangle_inner_eq pc (fun x => ENNReal.ofReal (tau pc x)) a
  have hsup : (⨆ a : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
      (ENNReal.ofReal ∘ tau pc) a) < ⊤ := hplain ▸ hfin
  have hpoint : ∀ a : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
      (ENNReal.ofReal ∘ tau pc) a < ⊤ :=
    fun a => lt_of_le_of_lt (le_iSup (fun a => econv
      (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
      (ENNReal.ofReal ∘ tau pc) a) a) hsup
  have hb : BddAbove (Set.range (cpow (tau pc) 3)) := by
    refine ⟨(BCHSS.plainTriangle pc).toReal, ?_⟩
    rintro v ⟨a, rfl⟩
    have h1 : ENNReal.ofReal (cpow (tau pc) 3 a) ≤ BCHSS.plainTriangle pc := by
      rw [hplain]
      rw [show ENNReal.ofReal (cpow (tau pc) 3 a)
          = econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
              (ENNReal.ofReal ∘ tau pc) a from (econv_three_eq_ofReal pc hpoint a).symm]
      exact le_iSup (fun a => econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc)) (ENNReal.ofReal ∘ tau pc) a) a
    calc cpow (tau pc) 3 a = (ENNReal.ofReal (cpow (tau pc) 3 a)).toReal :=
          (ENNReal.toReal_ofReal (hu a)).symm
      _ ≤ (BCHSS.plainTriangle pc).toReal := ENNReal.toReal_mono (ne_of_lt hfin) h1
  calc BCHSS.plainTriangle pc
      = ⨆ a : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
          (ENNReal.ofReal ∘ tau pc) a := hplain
    _ = ⨆ a : Site dd, ENNReal.ofReal (cpow (tau pc) 3 a) :=
        iSup_congr fun a => econv_three_eq_ofReal pc hpoint a
    _ = ENNReal.ofReal (sSup (Set.range (cpow (tau pc) 3))) :=
        iSup_ofReal_eq_ofReal_sSup hu hb

/-- [PROVED] The step kernel against the two-point function is a finite neighbour sum, so it needs
no summability of `tau`. -/
theorem conv_J_tau_eq (p : ℝ) (x : Site dd) :
    conv J (tau p) x = (1 / 20) * ∑ a ∈ unitSteps dd, tau p (x - a) := by
  rw [conv_comm]
  exact conv_J_eq_sum (tau p) x

/-- [PROVED] Convolution against the step kernel on the `ENNReal` side is a finite neighbour sum. -/
theorem econv_J_eq (f : Site dd → ℝ≥0∞) (x : Site dd) :
    econv f (ENNReal.ofReal ∘ J) x = (1 / 20) * ∑ a ∈ unitSteps dd, f (x - a) := by
  have hzero : ∀ y ∉ unitSteps dd, f (x - y) * (ENNReal.ofReal ∘ J) y = 0 := by
    intro y hy
    have hy' : ¬ spreadAdj (d := dd) 1 0 y := fun h => hy (mem_unitSteps.mpr h)
    rw [show (ENNReal.ofReal ∘ J) y = 0 from by
      simp only [Function.comp_apply, J, hy', if_false]
      exact ENNReal.ofReal_zero]
    exact mul_zero _
  have hv : ∀ a ∈ unitSteps dd, f (x - a) * (ENNReal.ofReal ∘ J) a = (1 / 20) * f (x - a) := by
    intro a ha
    have ha' : spreadAdj (d := dd) 1 0 a := mem_unitSteps.mp ha
    have hJ : (ENNReal.ofReal ∘ J) a = 1 / 20 := by
      simp only [Function.comp_apply, J, ha', if_true]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 20)]
      norm_num
    rw [hJ]
    ring
  show ∑' y : Site dd, f (x - y) * (ENNReal.ofReal ∘ J) y = (1 / 20) * ∑ a ∈ unitSteps dd, f (x - a)
  rw [tsum_eq_sum (s := unitSteps dd) hzero, Finset.mul_sum]
  exact Finset.sum_congr rfl hv

/-- [PROVED] The last leg of `openTriangle` in `ENNReal` form: `ofReal (20 p conv J tau)` is
`ofReal (20 p)` times the `ENNReal` neighbour convolution of `tau`. -/
theorem openLast_eq (p : ℝ) (hp : 0 ≤ p) (x : Site dd) :
    ENNReal.ofReal (20 * p * conv J (tau p) x)
      = ENNReal.ofReal (20 * p) * econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ J) x := by
  have hnn : (0 : ℝ) ≤ conv J (tau p) x := by
    rw [conv_J_tau_eq]
    have h : (0 : ℝ) ≤ ∑ a ∈ unitSteps dd, tau p (x - a) :=
      Finset.sum_nonneg fun a _ => tau_nonneg p (x - a)
    linarith only [h]
  have he : econv (ENNReal.ofReal ∘ tau p) (ENNReal.ofReal ∘ J) x
      = ENNReal.ofReal (conv J (tau p) x) := by
    rw [econv_J_eq, conv_J_tau_eq]
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 20),
      show ENNReal.ofReal (1 / 20 : ℝ) = 1 / 20 from by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 20)]
        norm_num,
      ENNReal.ofReal_sum_of_nonneg (fun a _ => tau_nonneg p (x - a))]
  rw [he, ENNReal.ofReal_mul (by linarith only [hp] : (0 : ℝ) ≤ 20 * p)]

/-- [PROVED] Homogeneity of the `ENNReal` convolution in its first argument. -/
theorem econv_const_mul_left (c : ℝ≥0∞) (g h : Site dd → ℝ≥0∞) :
    econv (fun x => c * g x) h = fun a => c * econv g h a := by
  funext a
  simp only [econv, mul_assoc, ENNReal.tsum_mul_left]

/-- [PROVED] At `β = 0` Hara's weighted line is the unweighted one, since `|x|^0 = 1`. This is the
identification that turns `Hara.triangle 0 0` into the deleted-term three-fold supremum. -/
theorem haraWeightedLine_zero : weightedLine 0 = line := by
  funext x
  simp only [weightedLine, line, Real.rpow_zero, one_mul]

/-- [PROVED] Pushing the step kernel outwards: convolving with `econv g (ofReal o J)` is the same as
convolving with `g` and then applying the finite neighbour sum. This is `econv_assoc` together with
`econv_J_eq`, and it is the rearrangement the `openTriangle` identity needs. -/
theorem econv_econv_J_eq (F g : Site dd → ℝ≥0∞) (a : Site dd) :
    econv F (econv g (ENNReal.ofReal ∘ J)) a
      = (1 / 20) * ∑ b ∈ unitSteps dd, econv F g (a - b) := by
  rw [← econv_assoc, econv_J_eq]

/-- [PROVED] Reassociating the three-fold convolution: `(F * g) * g = (g * g) * F`. -/
theorem econv_three_step (F g : Site dd → ℝ≥0∞) :
    econv (econv F g) g = econv (econv g g) F := by
  rw [econv_assoc]
  exact econv_comm _ _

/-- [PROVED] The per-point form of the open triangle identity: the inner double sum of
`triangleWithLastLeg` with the open last leg is `ofReal` of `20 p_c` times the one-step diagram. -/
theorem openTriangle_inner_eq (hfin : BCHSS.plainTriangle pc < ⊤) (a : Site dd) :
    (∑' x : Site dd, ∑' y : Site dd,
        (ENNReal.ofReal ∘ tau pc) x * (ENNReal.ofReal ∘ tau pc) (y - x)
          * ENNReal.ofReal (20 * pc * conv J (tau pc) (a - y)))
      = ENNReal.ofReal (20 * pc * V pc 3 1 a) := by
  have hpc0 : (0 : ℝ) < pc := source_pc_pos
  have hpoint : ∀ y : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
      (ENNReal.ofReal ∘ tau pc) y < ⊤ := by
    have hplain : BCHSS.plainTriangle pc
        = ⨆ a : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
            (ENNReal.ofReal ∘ tau pc) a := by
      rw [BCHSS.plainTriangle, triangleWithLastLeg]
      exact iSup_congr fun a =>
        triangle_inner_eq pc (fun x => ENNReal.ofReal (tau pc x)) a
    intro y
    refine lt_of_le_of_lt ?_ (hplain ▸ hfin)
    exact le_iSup (fun a => econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
      (ENNReal.ofReal ∘ tau pc) a) y
  refine (triangle_inner_eq pc (fun z => ENNReal.ofReal (20 * pc * conv J (tau pc) z)) a).trans ?_
  have hlast : (fun x => ENNReal.ofReal (20 * pc * conv J (tau pc) x))
      = fun x => ENNReal.ofReal (20 * pc) *
          (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ J)) x := by
    funext x
    exact openLast_eq pc hpc0.le x
  rw [hlast, econv_const_mul_left, econv_const_mul_left]
  beta_reduce
  rw [econv_three_step, econv_econv_J_eq, Finset.mul_sum]
  rw [show (∑ i ∈ unitSteps dd, (1 / 20 : ℝ≥0∞) * econv (econv (ENNReal.ofReal ∘ tau pc)
        (ENNReal.ofReal ∘ tau pc)) (ENNReal.ofReal ∘ tau pc) (a - i))
      = ∑ i ∈ unitSteps dd, (1 / 20 : ℝ≥0∞) *
          ENNReal.ofReal (cpow (tau pc) 3 (a - i)) from
    Finset.sum_congr rfl fun b _ => by rw [econv_three_eq_ofReal pc hpoint (a - b)]]
  rw [← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg
      (fun b _ => cpow_nonneg_of_nonneg (tau_nonneg pc) 3 (a - b))]
  have hV : V pc 3 1 a = (1 / 20) * ∑ b ∈ unitSteps dd, cpow (tau pc) 3 (a - b) := by
    rw [V, show Jpow 1 = J from Jpow_one, conv_J_eq_sum]
  rw [hV]
  have h120 : (1 / 20 : ℝ≥0∞) = ENNReal.ofReal (1 / 20 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 20)]
    norm_num
  rw [h120, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 20),
    ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 20 * pc)]

/-- [PROVED] `claim20`'s second identity: the `ENNReal` open triangle is `ofReal` of the real one. -/
theorem openTriangle_eq_ofReal (hfin : BCHSS.plainTriangle pc < ⊤)
    (hopen : BCHSS.openTriangle pc < ⊤) :
    BCHSS.openTriangle pc = ENNReal.ofReal (classicalOpenTriangle pc (tau pc)) := by
  have hpc0 : (0 : ℝ) < pc := source_pc_pos
  have hstep : ∀ a : Site dd, (∑' x : Site dd, ∑' y : Site dd,
        (ENNReal.ofReal ∘ tau pc) x * (ENNReal.ofReal ∘ tau pc) (y - x)
          * ENNReal.ofReal (20 * pc * conv J (tau pc) (a - y)))
      = ENNReal.ofReal (20 * pc * V pc 3 1 a) := fun a => openTriangle_inner_eq hfin a
  have hplain : BCHSS.openTriangle pc
      = ⨆ a : Site dd, ENNReal.ofReal (20 * pc * V pc 3 1 a) := by
    rw [BCHSS.openTriangle, triangleWithLastLeg]
    simp only [Function.comp_def]
    exact iSup_congr hstep
  have hfac : ∀ a : Site dd, ENNReal.ofReal (20 * pc * V pc 3 1 a)
      = ENNReal.ofReal (20 * pc) * ENNReal.ofReal (V pc 3 1 a) := fun a =>
    ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 20 * pc)
  have hscaled : ∀ a : Site dd, ENNReal.ofReal (20 * pc * V pc 3 1 a) ≤ BCHSS.openTriangle pc := by
    intro a
    rw [hplain]
    exact le_iSup (fun a : Site dd => ENNReal.ofReal (20 * pc * V pc 3 1 a)) a
  have hbV : BddAbove (Set.range (V pc 3 1)) := by
    refine ⟨(BCHSS.openTriangle pc).toReal / (20 * pc), ?_⟩
    rintro v ⟨a, rfl⟩
    have h1 := hscaled a
    have hnn : (0 : ℝ) ≤ 20 * pc * V pc 3 1 a :=
      mul_nonneg (by linarith : (0 : ℝ) ≤ 20 * pc) (V_nonneg pc 3 1 a)
    have h2 : 20 * pc * V pc 3 1 a ≤ (BCHSS.openTriangle pc).toReal := by
      calc 20 * pc * V pc 3 1 a = (ENNReal.ofReal (20 * pc * V pc 3 1 a)).toReal :=
            (ENNReal.toReal_ofReal hnn).symm
        _ ≤ (BCHSS.openTriangle pc).toReal := ENNReal.toReal_mono (ne_of_lt hopen) h1
    have hpos : (0 : ℝ) < 20 * pc := by linarith
    rw [le_div_iff₀ hpos]
    simpa only [mul_comm] using h2
  rw [hplain]
  simp only [hfac]
  rw [← ENNReal.mul_iSup,
    iSup_ofReal_eq_ofReal_sSup (fun a => V_nonneg pc 3 1 a) hbV,
    ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 20 * pc),
    classicalOpenTriangle_eq]

/-- [PROVED] `claim20`'s third identity: `triangleProduct pc <= ofReal (T (1 + B))`, from the two
equalities and `T' <= 1 + B`. -/
theorem triangleProduct_le_ofReal (hfin : BCHSS.plainTriangle pc < ⊤)
    (hopen : BCHSS.openTriangle pc < ⊤)
    (hT' : sSup (Set.range (cpow (tau pc) 3)) ≤ 1 + classicalBarTriangle (tau pc)) :
    BCHSS.triangleProduct pc ≤ ENNReal.ofReal (classicalOpenTriangle pc (tau pc) *
      (1 + classicalBarTriangle (tau pc))) := by
  have hT0 : (0 : ℝ) ≤ classicalOpenTriangle pc (tau pc) := classicalOpenTriangle_nonneg
  have hTp0 : (0 : ℝ) ≤ sSup (Set.range (cpow (tau pc) 3)) := by
    by_cases hb : BddAbove (Set.range (cpow (tau pc) 3))
    · have h1 := le_csSup hb (show cpow (tau pc) 3 (0 : Site dd) ∈ Set.range (cpow (tau pc) 3)
        from ⟨0, rfl⟩)
      have h2 := cpow_nonneg_of_nonneg (tau_nonneg pc) 3 (0 : Site dd)
      linarith only [h1, h2]
    · rw [Real.sSup_of_not_bddAbove hb]
  calc BCHSS.triangleProduct pc
      = BCHSS.openTriangle pc * BCHSS.plainTriangle pc := rfl
    _ = ENNReal.ofReal (classicalOpenTriangle pc (tau pc)) *
          ENNReal.ofReal (sSup (Set.range (cpow (tau pc) 3))) := by
        rw [plainTriangle_eq_ofReal hfin, openTriangle_eq_ofReal hfin hopen]
    _ = ENNReal.ofReal (classicalOpenTriangle pc (tau pc) *
          sSup (Set.range (cpow (tau pc) 3))) :=
        by rw [← ENNReal.ofReal_mul hT0]
    _ ≤ ENNReal.ofReal (classicalOpenTriangle pc (tau pc) *
          (1 + classicalBarTriangle (tau pc))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT' hT0)

/-- [PROVED] `Hara.triangle 0 0` unfolded: it is the supremum of the three-fold convolution with the
single term at the origin deleted, because at `β = 0` the weighted lines are the unweighted one. -/
theorem haraTriangle_zero :
    Hara.triangle (0 : ℝ) 0 = ⨆ a : Site dd, ∑' x : Site dd, ∑' y : Site dd,
      (if x = 0 ∧ y = 0 ∧ a = 0 then 0 else
        (ENNReal.ofReal ∘ tau pc) x * (ENNReal.ofReal ∘ tau pc) (y - x)
          * (ENNReal.ofReal ∘ tau pc) (a - y)) := by
  rw [Hara.triangle]
  simp only [haraWeightedLine_zero]
  rfl

/-- [PROVED] Removing a single term from an `ENNReal` tsum, when that term is finite. -/
theorem tsum_ite_zero_eq (h : Site dd → ℝ≥0∞) (x : Site dd) (hx : h x ≠ ⊤) :
    (∑' y : Site dd, if y = x then 0 else h y) = (∑' y : Site dd, h y) - h x := by
  rw [ENNReal.tsum_eq_add_tsum_ite (f := h) x, ENNReal.add_sub_cancel_left hx]
  exact tsum_congr fun y => by by_cases hy : y = x <;> simp [hy]

/-- [PROVED] The tsum split at one point, in the shape used below. The library statement of
`ENNReal.tsum_eq_add_tsum_ite` fixes a `Classical` decidable instance, so the conditional is
transported pointwise here. -/
theorem tsum_ite_split (F : Site dd → ℝ≥0∞) (b : Site dd) :
    (∑' x : Site dd, F x) = F b + ∑' x : Site dd, (if x = b then 0 else F x) := by
  have h := ENNReal.tsum_eq_add_tsum_ite (f := F) b
  rw [h]
  congr 1
  exact tsum_congr fun x => by by_cases hx : x = b <;> simp [hx]

/-- [PROVED] Deleting the origin term from an iterated double `ENNReal` sum, when that term is
finite. Both levels use `tsum_ite_zero_eq`; the two halves are then glued with
`ENNReal.sub_add_eq_add_sub`, whose side condition is the term bound at the origin. -/
theorem tsum_tsum_delete_origin_eq (g : Site dd → Site dd → ℝ≥0∞) (hg : g 0 0 ≠ ⊤) :
    (∑' x : Site dd, ∑' y : Site dd, (if x = 0 ∧ y = 0 then 0 else g x y))
      = (∑' x : Site dd, ∑' y : Site dd, g x y) - g 0 0 := by
  have hle : g 0 0 ≤ ∑' y : Site dd, g 0 y := ENNReal.le_tsum (f := fun y => g 0 y) 0
  set F : Site dd → ℝ≥0∞ :=
    fun x => if x = 0 then ((∑' y : Site dd, g x y) - g x 0) else ∑' y : Site dd, g x y with hF
  have hF0 : F 0 = (∑' y : Site dd, g 0 y) - g 0 0 := by
    rw [hF]
    beta_reduce
    exact if_pos rfl
  have hrow : (∑' x : Site dd, ∑' y : Site dd, (if x = 0 ∧ y = 0 then 0 else g x y))
      = ∑' x : Site dd, F x := by
    refine tsum_congr fun x => ?_
    rw [hF]
    beta_reduce
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl]
      simpa only [eq_self_iff_true, true_and] using tsum_ite_zero_eq (fun y => g 0 y) 0 hg
    · rw [if_neg hx]
      simp only [hx, false_and, ite_false]
  have hsplit : (∑' x : Site dd, F x) = F 0 + ∑' x : Site dd, (if x = 0 then 0 else F x) :=
    tsum_ite_split F 0
  have hR : (∑' x : Site dd, (if x = 0 then 0 else F x))
      = ∑' x : Site dd, (if x = 0 then 0 else ∑' y : Site dd, g x y) := by
    refine tsum_congr fun x => ?_
    rw [hF]
    beta_reduce
    by_cases hx : x = 0 <;> simp [hx]
  have hsub : F 0 + ∑' x : Site dd, (if x = 0 then 0 else ∑' y : Site dd, g x y)
      = ((∑' y : Site dd, g 0 y) + ∑' x : Site dd, (if x = 0 then 0 else ∑' y : Site dd, g x y))
          - g 0 0 := by
    rw [hF0, ENNReal.sub_add_eq_add_sub hle hg]
  have htotal : (∑' y : Site dd, g 0 y) + ∑' x : Site dd, (if x = 0 then 0 else ∑' y : Site dd, g x y)
      = ∑' x : Site dd, ∑' y : Site dd, g x y := by
    have h := ENNReal.tsum_eq_add_tsum_ite (f := fun x : Site dd => ∑' y : Site dd, g x y) 0
    rw [h]
    congr 1
    exact tsum_congr fun x => by by_cases hx : x = 0 <;> simp [hx]
  rw [hrow, hsplit, hR, hsub, htotal]

/-- [PROVED] The same deletion in the `a`-dependent shape that `Hara.triangle` uses: for `a ≠ 0`
the conditional is false everywhere and nothing is removed. -/
theorem tsum_tsum_ite_delete (g : Site dd → Site dd → ℝ≥0∞) (a : Site dd) (hg : g 0 0 ≠ ⊤) :
    (∑' x : Site dd, ∑' y : Site dd, (if x = 0 ∧ y = 0 ∧ a = 0 then 0 else g x y))
      = (∑' x : Site dd, ∑' y : Site dd, g x y) - (if a = 0 then g 0 0 else 0) := by
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl]
    simpa only [eq_self_iff_true, and_true] using tsum_tsum_delete_origin_eq g hg
  · have hf : ∀ x y : Site dd, ¬ (x = 0 ∧ y = 0 ∧ a = 0) := by
      rintro x y ⟨-, -, h⟩
      exact ha h
    rw [if_neg ha, tsub_zero]
    refine tsum_congr fun x => tsum_congr fun y => ?_
    rw [if_neg (hf x y)]

/-- [PROVED] `claim20`'s fourth identity: Hara's triangle at `(0,0)` is `ofReal` of the barred
classical triangle. The `ENNReal` supremum with the origin term deleted is `ofReal` of the real
supremum with the origin term subtracted (`classicalBarTriangle_eq`); the deletion is
`tsum_tsum_ite_delete`, the value at the origin is `tau_root`, and the bridge to the real side is
`econv_three_eq_ofReal` together with `ENNReal.ofReal_sub`. -/
theorem haraTriangle_eq_ofReal (hfin : BCHSS.plainTriangle pc < ⊤) :
    Hara.triangle (0 : ℝ) 0 = ENNReal.ofReal (classicalBarTriangle (tau pc)) := by
  have hf0 : (ENNReal.ofReal ∘ tau pc) 0 = 1 := by
    simp only [Function.comp_apply, tau_root]
    exact ENNReal.ofReal_one
  have hplain : BCHSS.plainTriangle pc
      = ⨆ a : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
          (ENNReal.ofReal ∘ tau pc) a := by
    rw [BCHSS.plainTriangle, triangleWithLastLeg]
    exact iSup_congr fun a =>
      triangle_inner_eq pc (fun x => ENNReal.ofReal (tau pc x)) a
  have hpoint : ∀ a : Site dd, econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
      (ENNReal.ofReal ∘ tau pc) a < ⊤ :=
    fun a => lt_of_le_of_lt (le_iSup (fun a => econv
      (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
      (ENNReal.ofReal ∘ tau pc) a) a) (hplain ▸ hfin)
  have hcp0 : (1 : ℝ) ≤ cpow (tau pc) 3 0 := by
    have h2 : (1 : ℝ≥0∞) ≤ econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc) 0 := by
      have h1 := ENNReal.le_tsum (f := fun y : Site dd =>
        (ENNReal.ofReal ∘ tau pc) (0 - y) * (ENNReal.ofReal ∘ tau pc) y) 0
      simpa [econv, Function.comp_apply, tau_root, sub_zero] using h1
    have h3 : (1 : ℝ≥0∞) ≤ econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
        (ENNReal.ofReal ∘ tau pc) 0 := by
      have h1 := ENNReal.le_tsum (f := fun y : Site dd =>
        econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc) (0 - y)
          * (ENNReal.ofReal ∘ tau pc) y) 0
      have h2' : econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc) 0
          ≤ econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
              (ENNReal.ofReal ∘ tau pc) 0 := by
        simpa [econv, Function.comp_apply, tau_root, sub_zero] using h1
      exact le_trans h2 h2'
    have h4 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal (cpow (tau pc) 3 0) := by
      rw [← econv_three_eq_ofReal pc hpoint 0]
      simpa only [ENNReal.ofReal_one] using h3
    exact (ENNReal.ofReal_le_ofReal_iff (cpow_nonneg_of_nonneg (tau_nonneg pc) 3 0)).mp
      (by simpa using h4)
  have hstep : ∀ a : Site dd,
      (∑' x : Site dd, ∑' y : Site dd,
        (if x = 0 ∧ y = 0 ∧ a = 0 then 0 else
          (ENNReal.ofReal ∘ tau pc) x * (ENNReal.ofReal ∘ tau pc) (y - x)
            * (ENNReal.ofReal ∘ tau pc) (a - y)))
        = ENNReal.ofReal (cpow (tau pc) 3 a - (if a = 0 then 1 else 0)) := by
    intro a
    rw [tsum_tsum_ite_delete (fun x y => (ENNReal.ofReal ∘ tau pc) x
      * (ENNReal.ofReal ∘ tau pc) (y - x) * (ENNReal.ofReal ∘ tau pc) (a - y)) a
      (by simp only [Function.comp_apply]
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
    have hbase : (∑' x : Site dd, ∑' y : Site dd,
        (ENNReal.ofReal ∘ tau pc) x * (ENNReal.ofReal ∘ tau pc) (y - x)
          * (ENNReal.ofReal ∘ tau pc) (a - y))
        = econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
            (ENNReal.ofReal ∘ tau pc) a :=
      triangle_inner_eq pc (fun x => ENNReal.ofReal (tau pc x)) a
    rw [hbase, econv_three_eq_ofReal pc hpoint a]
    have hg00 : (ENNReal.ofReal ∘ tau pc) 0 * (ENNReal.ofReal ∘ tau pc) (0 - 0)
        * (ENNReal.ofReal ∘ tau pc) (a - 0) = (ENNReal.ofReal ∘ tau pc) a := by
      have h0 : ENNReal.ofReal (tau pc 0) = 1 := by simpa using hf0
      simp only [Function.comp_apply, sub_zero]
      rw [h0, one_mul, one_mul]
    rw [hg00]
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl, if_pos rfl, hf0]
      simpa using (ENNReal.ofReal_sub (cpow (tau pc) 3 0) (by norm_num : (0 : ℝ) ≤ 1)).symm
    · rw [if_neg ha, if_neg ha, tsub_zero, sub_zero]
  have hu : ∀ a : Site dd, 0 ≤ cpow (tau pc) 3 a - (if a = 0 then 1 else 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl]
      linarith only [hcp0]
    · rw [if_neg ha, sub_zero]
      exact cpow_nonneg_of_nonneg (tau_nonneg pc) 3 a
  have hb : BddAbove (Set.range fun a : Site dd => cpow (tau pc) 3 a - (if a = 0 then 1 else 0)) := by
    refine ⟨(BCHSS.plainTriangle pc).toReal, ?_⟩
    rintro v ⟨a, rfl⟩
    have h1 : ENNReal.ofReal (cpow (tau pc) 3 a) ≤ BCHSS.plainTriangle pc := by
      rw [hplain]
      rw [show ENNReal.ofReal (cpow (tau pc) 3 a)
          = econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
              (ENNReal.ofReal ∘ tau pc) a from (econv_three_eq_ofReal pc hpoint a).symm]
      exact le_iSup (fun a => econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
        (ENNReal.ofReal ∘ tau pc) a) a
    have hcp : cpow (tau pc) 3 a ≤ (BCHSS.plainTriangle pc).toReal := by
      calc cpow (tau pc) 3 a = (ENNReal.ofReal (cpow (tau pc) 3 a)).toReal :=
            (ENNReal.toReal_ofReal (cpow_nonneg_of_nonneg (tau_nonneg pc) 3 a)).symm
        _ ≤ (BCHSS.plainTriangle pc).toReal := ENNReal.toReal_mono (ne_of_lt hfin) h1
    have hsub : cpow (tau pc) 3 a - (if a = 0 then 1 else 0) ≤ cpow (tau pc) 3 a := by
      by_cases ha : a = 0
      · subst ha
        rw [if_pos rfl]
        linarith only [cpow_nonneg_of_nonneg (tau_nonneg pc) 3 0]
      · rw [if_neg ha, sub_zero]
    exact le_trans hsub hcp
  rw [haraTriangle_zero]
  rw [show (⨆ a : Site dd, ∑' x : Site dd, ∑' y : Site dd,
        (if x = 0 ∧ y = 0 ∧ a = 0 then 0 else
          (ENNReal.ofReal ∘ tau pc) x * (ENNReal.ofReal ∘ tau pc) (y - x)
            * (ENNReal.ofReal ∘ tau pc) (a - y)))
      = ⨆ a : Site dd, ENNReal.ofReal (cpow (tau pc) 3 a - (if a = 0 then 1 else 0)) from
    iSup_congr hstep]
  rw [iSup_ofReal_eq_ofReal_sSup hu hb, classicalBarTriangle_eq]

end MSF10