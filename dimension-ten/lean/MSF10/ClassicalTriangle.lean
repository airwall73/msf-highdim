import MSF10.SubcriticalPower

/-! The arithmetic and diagram part of `claim19`: the two classical triangle ceilings
of `claim:classical-BT`, lines 458–508, the two smallness comparisons, and the two
diagram bounds of lines 479–482. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (spreadAdj)
open WP2 (Site)
open scoped Classical ENNReal Topology

open private J_nonneg J_summable J_sum Jpow_one cpow_summable from MSF10.OdeBlock
open private tau_nonneg tau_param_mono from MSF10.Subcritical
open private green_nonneg integrable_green_power greenIntegral_origin
  from MSF10.Continuation

/-- [PROVED] The two ceilings of `claim:classical-BT` hold with room to spare. The bar
ceiling is `0.3846289` against `0.38464`, the open ceiling `0.2927928` against `0.29280`;
both use the tight Green enclosures, since the coarser `green_I…` fields of the
certificate put the bar ceiling at `0.38465`. -/
theorem classicalBarMajorant_lt (h : classicalGreenEnclosures) :
    classicalBarMajorant < 38464 / 100000 := by
  obtain ⟨hI2, hI3lo, hI3hi, hI3e, hI4⟩ := h
  have hmax : max (alpha ^ 3 * greenIntegral 3 0 0 - 1) (alpha ^ 3 * greenIntegral 3 0 eOne)
      ≤ 2823551 / 10 ^ 7 := by
    refine max_le ?_ ?_
    · have : alpha ^ 3 = 5832 / 6859 := by norm_num [alpha]
      rw [this]; nlinarith only [hI3hi]
    · have : alpha ^ 3 = 5832 / 6859 := by norm_num [alpha]
      rw [this]; nlinarith only [hI3e]
  have hA : ((5 : ℝ) / 4 * alpha) ^ 4 = 4100625 / 2085136 := by
    norm_num [alpha]
  unfold classicalBarMajorant
  rw [hA]
  nlinarith only [hmax, hI4]

/-- [PROVED] The open triangle ceiling of `claim:classical-BT` with the same enclosures. -/
theorem classicalOpenMajorant_lt (h : classicalGreenEnclosures) :
    classicalOpenMajorant < 29280 / 100000 := by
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
  change q * w < 29280 / 100000
  linarith only [hfinal, hq']

/-- [PROVED] `claim:classical-BT`, line 479: the one-bond diagram is bounded by `A ^ 4 I_4(0)`.
The estimate is pointwise in the parameter. -/
theorem V_four_one_le {p : ℝ} (hp : p ∈ Ico pTwo pc)
    (hIR : ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) (x : Site dd) :
    V p 4 1 x ≤ ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 := by
  have hp' : p ∈ Ioo (0 : ℝ) pc := ⟨(by norm_num [pTwo] : (0 : ℝ) < pTwo).trans_le hp.1, hp.2⟩
  have hτ : Summable (tau p) := subcritical_tau_summable hp'
  have hC0 : (0 : ℝ) ≤ torusIntegral (fun k => greenSymbol k ^ 4) :=
    integral_nonneg fun k => pow_nonneg (green_nonneg k) _
  have hb (y : Site dd) : cpow (tau p) 4 (x - y) ≤ ((5 : ℝ) / 4 * alpha) ^ 4 *
      torusIntegral (fun k => greenSymbol k ^ 4) :=
    subcritical_power_le hτ (by norm_num) hIR (x - y)
  have hn (y : Site dd) : 0 ≤ cpow (tau p) 4 (x - y) :=
    (cpow_summable hτ (tau_nonneg p) 4).2 (x - y)
  have hV : V p 4 1 x = ∑' y, cpow (tau p) 4 (x - y) * J y := by
    simp only [V, Jpow_one, conv]
  rw [hV]
  have hle (y : Site dd) : cpow (tau p) 4 (x - y) * J y ≤
      (((5 : ℝ) / 4 * alpha) ^ 4 * torusIntegral (fun k => greenSymbol k ^ 4)) * J y :=
    mul_le_mul_of_nonneg_right (hb y) (J_nonneg y)
  have hsumL : Summable (fun y => cpow (tau p) 4 (x - y) * J y) :=
    (J_summable.mul_left (((5 : ℝ) / 4 * alpha) ^ 4 *
      torusIntegral (fun k => greenSymbol k ^ 4))).of_nonneg_of_le
      (fun y => mul_nonneg (hn y) (J_nonneg y)) hle
  have hsumR : Summable (fun y => (((5 : ℝ) / 4 * alpha) ^ 4 *
      torusIntegral (fun k => greenSymbol k ^ 4)) * J y) :=
    J_summable.mul_left _
  calc ∑' y, cpow (tau p) 4 (x - y) * J y
      ≤ ∑' y, (((5 : ℝ) / 4 * alpha) ^ 4 *
          torusIntegral (fun k => greenSymbol k ^ 4)) * J y := hsumL.tsum_le_tsum hle hsumR
    _ = (((5 : ℝ) / 4 * alpha) ^ 4 * torusIntegral (fun k => greenSymbol k ^ 4)) *
          (∑' y, J y) := tsum_mul_left
    _ = ((5 : ℝ) / 4 * alpha) ^ 4 * torusIntegral (fun k => greenSymbol k ^ 4) := by
        rw [J_sum, mul_one]
    _ = ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 := by
        have hCeq : torusIntegral (fun k => greenSymbol k ^ 4) = greenIntegral 4 0 0 := by
          rw [greenIntegral_origin (n := 4) (by norm_num) (t := 0)]
          simp
        rw [hCeq]

/-- [PROVED] The spatial supremum form of the single-bond diagram bound, line 459. -/
theorem sSup_V_four_one_le {p : ℝ} (hp : p ∈ Ico pTwo pc)
    (hIR : ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) :
    sSup (Set.range (V p 4 1)) ≤ ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact V_four_one_le hp hIR x

/-! ## Assembling `claim19` from the four analytic comparisons -/

section Assembly

/-- The released convolution of two nonnegative kernels is nonnegative. -/
private theorem highdimConv_nonneg {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : Site dd) : 0 ≤ MSF.Highdim.conv f g x := by
  unfold MSF.Highdim.conv WP2.latticeConv
  exact tsum_nonneg fun y => mul_nonneg (hg (x - y)) (hf y)

private theorem eOne_ne_zero : (eOne : Site dd) ≠ 0 := by
  intro h
  have h0 : (eOne : Site dd) 0 = (1 : ℤ) := by simp [eOne, basisSite]
  rw [h] at h0
  simpa using h0

/-- [PROVED] The barred classical triangle is nonnegative: it is the supremum of a set
that contains the value at `e₁`, where the trivial term is absent. -/
theorem classicalBarTriangle_nonneg : 0 ≤ classicalBarTriangle (tau pc) := by
  unfold classicalBarTriangle
  by_cases hb : BddAbove (Set.range fun x : Site dd =>
    MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc) x - if x = 0 then 1 else 0)
  · have hmem : (fun x : Site dd =>
        MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc) x -
          if x = 0 then 1 else 0) eOne ∈ Set.range (fun x : Site dd =>
        MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc) x -
          if x = 0 then 1 else 0) := Set.mem_range_self eOne
    have hval : 0 ≤ MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc) eOne -
        if (eOne : Site dd) = 0 then 1 else 0 := by
      have hne : (eOne : Site dd) ≠ 0 := eOne_ne_zero
      simp only [hne, if_false, sub_zero]
      exact highdimConv_nonneg
        (fun z => highdimConv_nonneg (tau_nonneg pc) (tau_nonneg pc) z) (tau_nonneg pc) eOne
    exact hval.trans (le_csSup hb hmem)
  · rw [Real.sSup_of_not_bddAbove hb]

/-- [PROVED] The open classical triangle is nonnegative. -/
theorem classicalOpenTriangle_nonneg : 0 ≤ classicalOpenTriangle pc (tau pc) := by
  let step : Site dd → ℝ := fun y => if spreadAdj 1 0 y then 1 / (2 * (dd : ℝ)) else 0
  have hstep : ∀ x, 0 ≤ step x := by
    intro x
    have : (0 : ℝ) ≤ 1 / (2 * (dd : ℝ)) := by norm_num
    simp only [step]
    split <;> [exact this; exact le_refl 0]
  have hcone : ∀ x, 0 ≤ MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc) x :=
    fun x => highdimConv_nonneg
      (fun z => highdimConv_nonneg (tau_nonneg pc) (tau_nonneg pc) z) (tau_nonneg pc) x
  have hconv : ∀ x, 0 ≤ MSF.Highdim.conv step
      (MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc)) x :=
    fun x => highdimConv_nonneg hstep hcone x
  have hsup : 0 ≤ sSup (Set.range (MSF.Highdim.conv step
      (MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc)))) := by
    by_cases hb : BddAbove (Set.range (MSF.Highdim.conv step
      (MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc))))
    · exact (hconv 0).trans (le_csSup hb (Set.mem_range_self 0))
    · rw [Real.sSup_of_not_bddAbove hb]
  have hpc : (0 : ℝ) ≤ pc := (MSF.Highdim.spreadPc dd 1).property.1
  show 0 ≤ (2 * (dd : ℝ) * pc) * sSup (Set.range (MSF.Highdim.conv step
    (MSF.Highdim.conv (MSF.Highdim.conv (tau pc) (tau pc)) (tau pc))))
  have hfac : (0 : ℝ) ≤ 2 * (dd : ℝ) * pc := by
    have : (0 : ℝ) ≤ (dd : ℝ) := by norm_num
    nlinarith only [hpc, this]
  exact mul_nonneg hfac hsup
end Assembly
/-! ## The smallness comparisons and the reduction of `claim19` -/

/-- [PROVED] The two smallness comparisons of `claim:classical-BT`, lines 498–503, are
arithmetic: the two ceilings and the two comparison hypotheses give them. -/
theorem classicalSmallness (hgr : classicalGreenEnclosures) {B T : ℝ}
    (hB0 : 0 ≤ B) (hT0 : 0 ≤ T)
    (hB : B ≤ classicalBarMajorant) (hT : T ≤ classicalOpenMajorant) :
    T * (1 + 2 * B) < 519 / 1000 ∧ 2 * T * (1 + B) < 811 / 1000 := by
  have hbar : classicalBarMajorant < 38464 / 100000 := classicalBarMajorant_lt hgr
  have hopen : classicalOpenMajorant < 29280 / 100000 := classicalOpenMajorant_lt hgr
  have hbar0 : (0 : ℝ) ≤ classicalBarMajorant := hB0.trans hB
  have hT' : (0 : ℝ) ≤ T := hT0
  constructor
  · have h1 : T * (1 + 2 * B) ≤ T * (1 + 2 * classicalBarMajorant) :=
      mul_le_mul_of_nonneg_left (by linarith) hT'
    have h2 : T * (1 + 2 * classicalBarMajorant) ≤
        classicalOpenMajorant * (1 + 2 * classicalBarMajorant) :=
      mul_le_mul_of_nonneg_right hT (by linarith)
    have h3 : classicalOpenMajorant * (1 + 2 * classicalBarMajorant) <
        (29280 / 100000 : ℝ) * (1 + 2 * (38464 / 100000)) :=
      mul_lt_mul hopen (by linarith) (by linarith) (by norm_num)
    have h4 : (29280 / 100000 : ℝ) * (1 + 2 * (38464 / 100000)) < 519 / 1000 := by
      norm_num
    linarith only [h1, h2, h3, h4]
  · have h1 : T * (1 + B) ≤ T * (1 + classicalBarMajorant) :=
      mul_le_mul_of_nonneg_left (by linarith) hT'
    have h2 : T * (1 + classicalBarMajorant) ≤
        classicalOpenMajorant * (1 + classicalBarMajorant) :=
      mul_le_mul_of_nonneg_right hT (by linarith)
    have h3 : classicalOpenMajorant * (1 + classicalBarMajorant) <
        (29280 / 100000 : ℝ) * (1 + 38464 / 100000) :=
      mul_lt_mul hopen (by linarith) (by linarith) (by norm_num)
    have h4 : 2 * ((29280 / 100000 : ℝ) * (1 + 38464 / 100000)) < 811 / 1000 := by
      norm_num
    linarith only [h1, h2, h3, h4]

open private IsSymmetric greenIntegral_symmetric from MSF10.Continuation

/-- [PROVED] `claim:classical-BT`, line 490: at every nonzero site the third Green integral
is at most its value at a unit vector. The Green kernel is symmetric under signed coordinate
permutations and decreases when any absolute coordinate grows, so a site with a nonzero
coordinate can be moved to the first axis and compared with `e₁`. -/
theorem greenIntegral_three_shell {x : Site dd} (hx : x ≠ 0) :
    greenIntegral 3 0 x ≤ greenIntegral 3 0 eOne := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext fun i => by simpa using h i)
  let σ : Equiv.Perm (Fin dd) := Equiv.swap 0 j
  let y : Site dd := signedPermutation x σ (fun _ => false)
  have hy0 : y 0 = x j := by
    simp only [y, signedPermutation, σ, Bool.false_eq_true, if_false, Equiv.swap_apply_left]
  have hsym : greenIntegral 3 0 y = greenIntegral 3 0 x :=
    greenIntegral_symmetric (n := 3) (by norm_num) x σ (fun _ => false)
  rw [← hsym]
  refine continuation_green_coordinate_mono (n := 3) (by norm_num) (x := eOne) (y := y) ?_
  intro i
  by_cases hi : i = 0
  · subst hi
    have he : eOne 0 = (1 : ℤ) := by simp [eOne, basisSite]
    have hy : y 0 ≠ 0 := by rw [hy0]; exact hj
    rw [he]
    have hpos : 0 < (y 0).natAbs := Int.natAbs_pos.mpr hy
    omega
  · have he : eOne i = 0 := by
      simp [eOne, basisSite, hi]
    rw [he]
    simp

end MSF10