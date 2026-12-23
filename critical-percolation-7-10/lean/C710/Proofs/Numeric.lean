module

public import C710.Numeric
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-! Rational certificates and their applications under the paper's diagram bounds. -/

namespace C710.Numeric

open scoped ENNReal

/-- N03, line 547. The harmonic mean of the two decoration factors gives p₂. -/
theorem pTwo_harmonic :
    pTwo = q * 2 * L1 0 * L2 0 / (L1 0 + L2 0) := by
  norm_num [pTwo, q, L1, L2, decorationFactor, K1, K2, v, H]

/-- B00, line 919. The first decoration factor alone gives p_*. -/
theorem pStar_eq : pStar = q * L1 0 := by
  norm_num [pStar, q, L1, decorationFactor, K1, v, H]

/-- B03, lines 919 and 935. The smaller probability is strictly below p₂. -/
theorem pStar_lt_pTwo : pStar < pTwo := by
  norm_num [pStar, pTwo]

/-- B03, line 935. The three-state determinant at p₂ exceeds 0.000222. -/
theorem delta_pTwo_gt : 222 / 10 ^ 6 < delta pTwo := by
  norm_num [delta, pTwo]

/-- E05, lines 534 and 543. The detour factor with multiplier 1.00262 is below one. -/
theorem detour_factor_lt_one :
    (100262 / 100000 : ℝ) * (1 - pTwo ^ 3) ^ 18 < 1 := by
  norm_num [pTwo]

/-- E05, line 543. Under E04, the 1.00262 term is strictly smaller than p. -/
theorem scaled_mu_lt (p : unitInterval) (hp : pTwo ≤ (p : ℝ))
    (hE04 : mu p ≤ (p : ℝ) * (1 - pTwo ^ 3) ^ 18) :
    cMu * mu p < (p : ℝ) := by
  have hpos : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num [pTwo] : 0 < pTwo) hp
  calc
    cMu * mu p ≤ cMu * ((p : ℝ) * (1 - pTwo ^ 3) ^ 18) :=
      mul_le_mul_of_nonneg_left hE04 (by norm_num [cMu])
    _ = (p : ℝ) * (cMu * (1 - pTwo ^ 3) ^ 18) := mul_left_comm _ _ _
    _ < (p : ℝ) := mul_lt_of_lt_one_right hpos detour_factor_lt_one

/-- E05, line 543. The first bootstrap function equals 19p on the detour range. -/
theorem F1_eq (p : unitInterval) (hp : pTwo ≤ (p : ℝ))
    (hE04 : mu p ≤ (p : ℝ) * (1 - pTwo ^ 3) ^ 18) :
    F1 p = 19 * (p : ℝ) := by
  rw [F1, max_eq_left (scaled_mu_lt p hp hE04).le]

/-- R17, lines 610–613. Both ratios in the endpoint maximum coincide. -/
theorem lossRatio_endpoints : lossRatio 36 = 130015 / 129979 := by
  norm_num [lossRatio, L1, L2, decorationFactor, K1, K2, v, H, max_def]

/-- R17, lines 610–613. Both ratios at the other affected vertices coincide. -/
theorem lossRatio_others : lossRatio 2 = 129981 / 129979 := by
  norm_num [lossRatio, L1, L2, decorationFactor, K1, K2, v, H, max_def]

/-- R17, lines 612–619. The combined loss A is strictly below 1.00111. -/
theorem decorationLoss_lt : decorationLoss < 100111 / 100000 := by
  rw [decorationLoss, lossRatio_endpoints, lossRatio_others]
  norm_num

/-- NB, line 848. The product 2 · 0.29280 · (1 + 0.38464) is below 0.811. -/
theorem nn_product_lt :
    2 * (29280 / 100000 : ℝ) * (1 + 38464 / 100000) < 811 / 1000 := by
  norm_num

/-- NB, line 848. The uniform ceiling 0.811 is strictly less than one. -/
theorem nnCeiling_lt_one : nnCeiling < 1 := by
  rw [nnCeiling, ENNReal.ofReal_lt_one]
  norm_num

/-- Transfer real majorants to (3) without converting either diagram back to a real. -/
theorem blockBound_of_bounds {d : ℕ} {S : Set (Site d)} {p : unitInterval}
    {a b r : ℝ} (ha : 0 ≤ a) (hv : vDiagram S p ≤ ENNReal.ofReal a)
    (ht : tDiagram S p ≤ ENNReal.ofReal b) (hr : 2 * a * b ≤ r) :
    blockBound S p (ENNReal.ofReal r) := by
  unfold blockBound
  calc
    2 * vDiagram S p * tDiagram S p ≤ 2 * ENNReal.ofReal a * ENNReal.ofReal b :=
      mul_le_mul' (mul_le_mul' le_rfl hv) ht
    _ = ENNReal.ofReal (2 * a * b) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * a),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hr

/-- NB, lines 846–850. NB6 and NB7 imply (3) with the same 0.811 at every p ≤ p_c. -/
theorem nn_blockBound
    (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000))
    (hNB7 : ∀ p ≤ pc nnSteps, vDiagram nnSteps p ≤ openTriangle ∧
      tDiagram nnSteps p ≤ 1 + barTriangle) :
    ∀ p ≤ pc nnSteps, blockBound nnSteps p nnCeiling := by
  intro p hp
  obtain ⟨hv, ht⟩ := hNB7 p hp
  apply blockBound_of_bounds (by norm_num) (hv.trans hV.le) _ nn_product_lt.le
  rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one]
  exact ht.trans (add_le_add_right hB.le 1)

/-! ## Further tests for the starting point and the bootstrap interval -/

/-- B02, lines 929–934. Direct substitution in the three-state recursion. -/
theorem stateWeights_solve (p : ℝ) (h : 0 < delta p) :
    (1 - p • extensionMatrix).mulVec (stateWeights p) = fun _ => 1 := by
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, extensionMatrix,
      Matrix.one_apply, stateWeights] <;>
    field_simp <;> unfold delta <;> ring

/-- B23, line 1038. The rejection coefficient at the ceiling 0.010087186 is positive. -/
theorem rejectionCoeff_pos : 0 < rejectionCoeff budgetCeiling := by
  norm_num [rejectionCoeff, pStar, budgetCeiling]

/-- B23, line 1038. The upper-bound version of B11 and B22 give χ(p_*) > 153.59. -/
theorem susceptibility_gt {χ budget : ℝ}
    (hB11 : ∀ b ≥ budget, 20 * pStar - b ≤ rejectionCoeff b * (χ - 1))
    (hB22 : budget < budgetCeiling) : 15359 / 100 < χ := by
  have h := hB11 budgetCeiling hB22.le
  norm_num [rejectionCoeff, pStar, budgetCeiling] at h
  linarith

/-- Lines 625–635. It suffices to test the upper Fourier ceiling and the integral bound 0.405. -/
theorem lengthTest_of {c y : ℝ} (hp : pTwo + y / 20 < 54 / 1000)
    (ht : reciprocalBound c (405 / 1000) y < 0) : lengthTest c y := by
  refine ⟨hp, ?_⟩
  intro g i hg hgc hi
  have hgi : (alpha * g) ^ 4 * i ≤ (alpha * c) ^ 4 * (405 / 1000) := by
    refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (alpha * g) ^ 4)).trans ?_
    unfold alpha
    gcongr
  apply lt_of_le_of_lt _ ht
  dsimp only [reciprocalBound]
  linarith only [mul_le_mul_of_nonneg_right hgi (sq_nonneg (y / 20))]

/-- R21, lines 629–636. The test at 0.00787 for Γ₂ ≤ 1.25. -/
theorem lengthTest_125 : lengthTest (125 / 100) width := by
  apply lengthTest_of <;> norm_num [pTwo, reciprocalBound, width, alpha]

/-- R22, lines 629–636. The test at 0.00790 for Γ₂ ≤ 1.30. -/
theorem lengthTest_130 : lengthTest (130 / 100) (790 / 100000) := by
  apply lengthTest_of <;> norm_num [pTwo, reciprocalBound, alpha]

/-- R22, lines 629–636. The test at 0.00793 for Γ₂ ≤ 1.40. -/
theorem lengthTest_140 : lengthTest (140 / 100) (793 / 100000) := by
  apply lengthTest_of <;> norm_num [pTwo, reciprocalBound, alpha]

/-- P00, lines 756–760. The normalized difference of successive endpoints is 0.001574. -/
theorem endpoint_increment (j : ℕ) : 20 * (endpoint (j + 1) - endpoint j) = 1574 / 10 ^ 6 := by
  simp only [endpoint, width, Nat.cast_add, Nat.cast_one]
  ring

/-- P03, lines 776–780. The endpoints satisfy the column from 1.0037880 to 1.0097692. -/
theorem endpoint_lt (i : Fin 5) : 19 * endpoint (i.val + 1) < firstCeiling i := by
  fin_cases i <;> norm_num [firstCeiling, endpoint, pTwo, width]

/-- P03, lines 764–765. Each right-endpoint test bounds F₁ up to that endpoint. -/
theorem F1_lt (i : Fin 5) (p : unitInterval) (hp : pTwo ≤ (p : ℝ))
    (hu : (p : ℝ) ≤ endpoint (i.val + 1))
    (hE04 : mu p ≤ (p : ℝ) * (1 - pTwo ^ 3) ^ 18) : F1 p < firstCeiling i := by
  rw [F1_eq p hp hE04]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by norm_num)) (endpoint_lt i)

/-- P18, line 809. The integrated ceiling is below 0.083. -/
theorem deletedCeiling_lt : deletedCeiling < 83 / 1000 := by
  norm_num [deletedCeiling, width, alpha]

/-- P18, line 809. Use the integrated deleted-triangle estimate and DELS to bound χ′. -/
theorem deleted_and_derivative {p initial t g i χ χ' : ℝ}
    (hl : pTwo ≤ p) (hu : p ≤ pTwo + width / 20)
    (hg : 0 ≤ g) (hgc : g ≤ 125 / 100) (hi : i ≤ 405 / 1000)
    (hR18 : initial < 63 / 1000)
    (hDELT : t ≤ initial + 3 * (20 * (p - pTwo)) * (g * alpha) ^ 4 * i)
    (hDELS : 20 * (1 / (1 + p) ^ 2 - t) ≤ χ' / χ ^ 2) :
    t < deletedCeiling ∧ t < 83 / 1000 ∧ 15 * χ ^ 2 ≤ χ' := by
  have hw : 20 * (p - pTwo) ≤ width := by linarith
  have h0 : 0 ≤ p - pTwo := sub_nonneg.mpr hl
  have ht : t < deletedCeiling := by
    refine hDELT.trans_lt (add_lt_add_of_lt_of_le hR18 ?_)
    unfold alpha
    have hw0 : 0 ≤ width := by norm_num [width]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    gcongr
  have ht' := ht.trans deletedCeiling_lt
  refine ⟨ht, ht', ?_⟩
  have hp : 0 < p := lt_of_lt_of_le (by norm_num [pTwo]) hl
  have hp' : 1 + p ≤ 1054 / 1000 := by
    norm_num [pTwo, width] at hu
    linarith
  have hrec : (1 : ℝ) / (1054 / 1000) ^ 2 ≤ 1 / (1 + p) ^ 2 := by gcongr
  have hr : 15 < χ' / χ ^ 2 := by linarith
  by_cases hχ : χ = 0
  · norm_num [hχ] at hr
  exact ((lt_div_iff₀ (sq_pos_of_ne_zero hχ)).mp hr).le

/-- P18, lines 597–602 and 809. Apply DELT on [p₂,p] before using the 0.083 test and DELS. -/
theorem deleted_of_derivative (T χ : ℝ → ℝ) {p gamma i : ℝ}
    (hl : pTwo ≤ p) (hu : p ≤ pTwo + width / 20)
    (hg : 0 ≤ gamma) (hgc : gamma ≤ 125 / 100) (hi : i ≤ 405 / 1000)
    (hR18 : T pTwo < 63 / 1000)
    (hc : ContinuousOn T (Set.Icc pTwo p)) (hd : DifferentiableOn ℝ T (Set.Ioo pTwo p))
    (hDELT : ∀ x ∈ Set.Ioo pTwo p, deriv T x ≤ 3 * 20 * (gamma * alpha) ^ 4 * i)
    (hDELS : 20 * (1 / (1 + p) ^ 2 - T p) ≤ deriv χ p / χ p ^ 2) :
    T p < deletedCeiling ∧ T p < 83 / 1000 ∧ 15 * χ p ^ 2 ≤ deriv χ p := by
  apply deleted_and_derivative hl hu hg hgc hi hR18 _ hDELS
  have h := (convex_Icc pTwo p).image_sub_le_mul_sub_of_deriv_le hc
    (by rwa [interior_Icc]) (C := 3 * 20 * (gamma * alpha) ^ 4 * i)
    (by rwa [interior_Icc]) pTwo (Set.left_mem_Icc.mpr hl) p (Set.right_mem_Icc.mpr hl) hl
  linarith only [h]

/-- NB6, lines 833–844. Upper Green bounds give B < 0.38464. -/
theorem barBound_lt :
    barBound (150818 / 100000) (30257 / 100000) (220269 / 100000) < 38464 / 100000 := by
  norm_num [barBound, max_def, alpha, width]

/-- NB6, lines 833–844. Use 1.50817 for the subtracted term to get V < 0.29280. -/
theorem openBound_lt :
    openBound (120561 / 100000) (150817 / 100000) (30257 / 100000) (220269 / 100000)
      < 29280 / 100000 := by
  norm_num [openBound, alpha, width, pTwo]

/-- NB6, lines 833–844. Transfer the Green enclosures to the two critical diagrams. -/
theorem critical_bounds {i2 i3 ie i4 : ℝ}
    (hB : barTriangle ≤ ENNReal.ofReal (barBound i3 ie i4))
    (hV : openTriangle ≤ ENNReal.ofReal (openBound i2 i3 ie i4))
    (h2 : i2 < 120561 / 100000) (h3l : 150817 / 100000 < i3)
    (h3u : i3 < 150818 / 100000) (he : ie < 30257 / 100000)
    (h4 : i4 < 220269 / 100000) :
    barTriangle < ENNReal.ofReal (38464 / 100000) ∧
      openTriangle < ENNReal.ofReal (29280 / 100000) := by
  constructor
  · apply hB.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    apply lt_of_le_of_lt _ barBound_lt
    unfold barBound alpha width
    gcongr
  · apply hV.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
    apply lt_of_le_of_lt _ openBound_lt
    unfold openBound alpha width pTwo
    gcongr

/-! ## The finite-range rows -/

/-- S18, lines 430–432. Ball ceilings 0.0142, 0.0216 and 0.0129. -/
theorem ball_rows :
    spreadRow 2240 592 934 3559 (142 / 10000) ∧
    spreadRow 832 1475 2035 3884 (216 / 10000) ∧
    spreadRow 1158 1016 1291 2077 (129 / 10000) := by
  norm_num [spreadRow, spreadMajorant]

/-- S19, lines 434–437. Cube ceilings 0.0160, 0.0030, 0.0008 and 0.0003. -/
theorem cube_rows :
    spreadRow 2186 625 1071 3601 (160 / 10000) ∧
    spreadRow 6560 192 276 543 (30 / 10000) ∧
    spreadRow 19682 60 78 119 (8 / 10000) ∧
    spreadRow 59048 20 23 31 (3 / 10000) := by
  norm_num [spreadRow, spreadMajorant]

/-- S18–S19, lines 515–520. Apply a certified row to the bounds of S17. -/
theorem spread_blockBound {d : ℕ} {S : Set (Site d)} {p : unitInterval}
    {m x y w r e1 e2 e3 : ℝ} (row : spreadRow m x y w r)
    (hm : m ≤ degree S) (hm0 : 0 < m)
    (h1 : e1 ≤ x / 10 ^ 6) (h2 : e2 ≤ y / 10 ^ 6) (h3 : e3 ≤ w / 10 ^ 6)
    (hv : vDiagram S p ≤ ENNReal.ofReal (spreadMajorant (degree S) e1 e2 e3))
    (ht : tDiagram S p ≤ 1 + 3 * vDiagram S p) :
    blockBound S p (ENNReal.ofReal r) ∧ ENNReal.ofReal r < 1 := by
  obtain ⟨ha, hr, hr1⟩ := row
  have hv' : vDiagram S p ≤
      ENNReal.ofReal (spreadMajorant m (x / 10 ^ 6) (y / 10 ^ 6) (w / 10 ^ 6)) := by
    apply hv.trans
    apply ENNReal.ofReal_le_ofReal
    dsimp only [spreadMajorant]
    gcongr
  refine ⟨blockBound_of_bounds ha hv' ?_ hr.le, ENNReal.ofReal_lt_one.mpr hr1⟩
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  exact ht.trans (add_le_add_right (mul_le_mul' le_rfl hv') 1)

/-! ## Appendix E.1 -/

/-- Q06, line 1619. Central binomial coefficient for the 48-point rule. -/
theorem choose_96 : Nat.choose 96 48 = 6435067013866298908421603100 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 48 ≤ 96)]
  norm_num

/-- Q06, lines 1631–1632. The three errors total less than 3.1 · 10⁻²⁴ for n = 1,…,4. -/
theorem quadratureCost_lt (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) :
    quadratureCost n Real.pi (Real.exp 1) < 31 / 10 ^ 25 := by
  have hpi : Real.pi ≤ 22 / 7 := Real.pi_lt_d4.le.trans (by norm_num)
  have he := Real.exp_one_lt_three.le
  have hd : 0 ≤ (1 : ℝ) - 1 / 2 ^ (5 - n) := by interval_cases n <;> norm_num
  apply lt_of_le_of_lt (b := quadratureCost n (22 / 7) 3)
  · dsimp only [quadratureCost]
    gcongr
  · interval_cases n <;> norm_num [quadratureCost, choose_96]

/-! ## Small balls and minimality for comparison (11) -/

theorem coord_le_l1 {d : ℕ} (x : Site d) (j : Fin d) : (x j).natAbs ≤ l1 x :=
  Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem l1_eq_zero {d : ℕ} {x : Site d} : l1 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext j
    have hj := coord_le_l1 x j
    change x j = 0
    omega
  · rintro rfl
    simp [l1]

theorem fullBall_finite (d R : ℕ) : (fullBall d R).Finite := by
  refine (Set.finite_Icc (fun _ : Fin d => -(R : ℤ)) (fun _ => (R : ℤ))).subset ?_
  intro x hx
  change l1 x ≤ R at hx
  constructor <;> intro j <;> have hj := coord_le_l1 x j <;> dsimp <;> omega

theorem degree_eq_count (d R : ℕ) : degree (ballSteps d R) = (fullBall d R).ncard - 1 := by
  have h : ballSteps d R = fullBall d R \ {0} := by
    ext x
    simp only [ballSteps, fullBall, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
      Nat.pos_iff_ne_zero, ne_eq, l1_eq_zero, and_comm]
  rw [degree, h, Set.ncard_sdiff_singleton_of_mem]
  exact show l1 (0 : Site d) ≤ R by simp [l1]

/-- Count disjoint first-coordinate slices by deleting their first coordinate. -/
theorem fullBall_slices (d R : ℕ) (s : Finset ℤ) (hs : ∀ a : ℤ, a ∈ s ↔ a.natAbs ≤ R) :
    (fullBall (d + 1) R).ncard = ∑ a ∈ s, (fullBall d (R - a.natAbs)).ncard := by
  classical
  let t := (fullBall_finite (d + 1) R).toFinset
  have ht (y : Site (d + 1)) : y ∈ t ↔ l1 y ≤ R := Set.Finite.mem_toFinset _
  have hmap : Set.MapsTo (fun x : Site (d + 1) => x 0) (t : Set _) (s : Set ℤ) := by
    intro x hx
    exact (hs _).mpr ((coord_le_l1 x 0).trans ((ht x).mp hx))
  rw [Set.ncard_eq_toFinset_card _ (fullBall_finite _ _), Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hR := (hs a).mp ha
  let push : Site d → Site (d + 1) := fun x => Fin.cons a x
  have inj : Function.Injective push := by
    intro x y hxy
    funext j
    simpa [push] using congrFun hxy j.succ
  have split (x : Site (d + 1)) : l1 x = (x 0).natAbs + l1 (Fin.tail x) :=
    Fin.sum_univ_succ _
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ inj]
  congr 1
  ext x
  simp only [Finset.mem_coe, Finset.mem_filter, ht, Set.mem_image, fullBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨Fin.tail x, ?_, ?_⟩
    · rw [split, he] at hx
      omega
    · unfold push
      rw [← he]
      exact Fin.cons_self_tail x
  · rintro ⟨y, hy, rfl⟩
    rw [split]
    simp only [push, Fin.cons_zero, Fin.tail_cons, and_true]
    omega

theorem fullBall_zero (d : ℕ) : (fullBall d 0).ncard = 1 := by
  have h : fullBall d 0 = {0} := by ext x; simp [fullBall, l1_eq_zero]
  rw [h, Set.ncard_singleton]

theorem dim_zero_count (R : ℕ) : (fullBall 0 R).ncard = 1 := by
  have h : fullBall 0 R = {0} := by
    ext x
    simp [fullBall, l1, Subsingleton.elim x 0]
  rw [h, Set.ncard_singleton]

theorem radius_one_count (d : ℕ) : (fullBall d 1).ncard = 1 + 2 * d := by
  induction d with
  | zero => exact dim_zero_count 1
  | succ d ih =>
    rw [fullBall_slices d 1 {0, 1, -1} (by intro a; simp; omega)]
    norm_num [ih, fullBall_zero]
    omega

theorem radius_two_count (d : ℕ) : (fullBall d 2).ncard = 1 + 2 * d * (d + 1) := by
  induction d with
  | zero => exact dim_zero_count 2
  | succ d ih =>
    rw [fullBall_slices d 2 {0, 1, -1, 2, -2} (by intro a; simp; omega)]
    norm_num [ih, radius_one_count, fullBall_zero]
    ring

/-- A12, line 896. The degree at radius two follows by counting the slices directly. -/
theorem degree_two (d : ℕ) : degree (ballSteps d 2) = 2 * d * (d + 1) := by
  rw [degree_eq_count, radius_two_count]
  omega

/-- A13, line 896. All three radius-two degrees. -/
theorem degree_two_values :
    degree (ballSteps 7 2) = 112 ∧ degree (ballSteps 8 2) = 144 ∧
      degree (ballSteps 9 2) = 180 := by
  norm_num [degree_two]

/-- A13, line 896. At both positive radii through two, η exceeds 1/512. -/
theorem small_eta_gt {d R : ℕ} (hd : 7 ≤ d) (hd' : d ≤ 9) (hr : 1 ≤ R) (hr' : R ≤ 2) :
    (1 : ℝ) / 512 < 1 / (degree (ballSteps d R) : ℝ) := by
  interval_cases R <;> interval_cases d <;>
    norm_num [degree_eq_count, radius_two_count, radius_one_count]

/-- G11, lines 87 and 896–900. Minimality uses (11) at the candidates and A14 at (7,3). -/
theorem first_comparisons (h7 : ballComparison 7 4) (h8 : ballComparison 8 3)
    (h9 : ballComparison 9 3)
    (hA14 : 28617 / 10 ^ 7 < walkIntegral (ballSteps 7 3) 2) :
    IsLeast {R : ℕ | 0 < R ∧ ballComparison 7 R} 4 ∧
    IsLeast {R : ℕ | 0 < R ∧ ballComparison 8 R} 3 ∧
    IsLeast {R : ℕ | 0 < R ∧ ballComparison 9 R} 3 := by
  have low {d R : ℕ} (hd : 7 ≤ d) (hd' : d ≤ 9) (hr : 0 < R) (hc : ballComparison d R) :
      3 ≤ R := by
    by_contra! h
    exact (small_eta_gt hd hd' hr (by omega)).not_ge hc.1
  refine ⟨⟨⟨by decide, h7⟩, ?_⟩, ⟨⟨by decide, h8⟩, ?_⟩, ⟨⟨by decide, h9⟩, ?_⟩⟩
  · rintro R ⟨hr, hc⟩
    have h := low (by decide) (by decide) hr hc
    by_contra! h'
    obtain rfl : R = 3 := by omega
    exact (show (2678 : ℝ) / 10 ^ 6 < 28617 / 10 ^ 7 by norm_num).asymm
      (hA14.trans hc.2.2.1)
  · rintro R ⟨hr, hc⟩
    exact low (by decide) (by decide) hr hc
  · rintro R ⟨hr, hc⟩
    exact low (by decide) (by decide) hr hc

/-! ## Geometry and consequences in the introduction -/

/-- G08, line 79. Every BCC direction is a cube step and a single-axis step is extra. -/
theorem bcc_ssubset_cube {d : ℕ} (hd : 2 ≤ d) : bccSteps d ⊂ cubeSteps d := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hji : j ≠ i := by simp [j, i]
  constructor
  · intro x hx
    refine ⟨?_, fun k => (hx k).le⟩
    intro h
    have := hx i
    simp [h] at this
  · intro h
    have hm : Pi.single i (1 : ℤ) ∈ cubeSteps d := by
      constructor
      · intro he
        simpa using congrFun he i
      · intro k
        by_cases hk : k = i <;> simp [hk]
    have := h hm j
    simp [hji] at this

open Filter
open scoped Topology

/-- G10, line 87. A positive asymptotic amplitude implies the exponent-only statement. -/
theorem exponent_of_asymptotic {d : ℕ} {S : Set (Site d)} (h : criticalAsymptotic S) :
    exponentDecay S := by
  obtain ⟨A, hA, hlim⟩ := h
  intro x hx
  specialize hlim x hx
  have hx' := hx.eventually (eventually_gt_atTop 1)
  have hp : ∀ᶠ n in atTop, 0 < tau S (pc S) (x n) := by
    filter_upwards [hx', hlim.eventually_const_lt zero_lt_one] with n hn hq
    have hpos : 0 < euclidean (x n) := zero_lt_one.trans hn
    exact (div_pos_iff_of_pos_right (by positivity : 0 < A * euclidean (x n) ^ (2 - (d : ℝ)))).mp hq
  refine ⟨hp, ?_⟩
  have hlog := ((hlim.log one_ne_zero).add_const (Real.log A)).div_atTop
    (Real.tendsto_log_atTop.comp hx)
  have hsum := hlog.add_const (2 - (d : ℝ))
  rw [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hp, hx'] with n hn hx1
  have hx0 : 0 < euclidean (x n) := zero_lt_one.trans hx1
  have hr := Real.rpow_pos_of_pos hx0 (2 - (d : ℝ))
  have hne := (Real.log_pos hx1).ne'
  simp only [Function.comp_apply, Real.log_div hn.ne' (mul_pos hA hr).ne',
    Real.log_mul hA.ne' hr.ne', Real.log_rpow hx0]
  field_simp
  ring

/-- A success at R yields an attained least positive radius between 1 and R. -/
theorem radius_bounds {d R : ℕ} {P : Set (Site d) → Prop}
    (hr : 0 < R) (h : P (ballSteps d R)) :
    1 ≤ leastRadius d P ∧ leastRadius d P ≤ R ∧ P (ballSteps d (leastRadius d P)) := by
  have hm : R ∈ {r : ℕ | 0 < r ∧ P (ballSteps d r)} := ⟨hr, h⟩
  have hmin := Nat.sInf_mem (Set.nonempty_of_mem hm)
  exact ⟨hmin.1, Nat.sInf_le hm, hmin.2⟩

/-- G10, lines 81–87. Both least radii obey the stated bounds under Theorem 1.1. -/
theorem least_radii (h : claim_main) :
    (1 ≤ leastRadius 7 criticalAsymptotic ∧ leastRadius 7 criticalAsymptotic ≤ 4) ∧
    (1 ≤ leastRadius 8 criticalAsymptotic ∧ leastRadius 8 criticalAsymptotic ≤ 3) ∧
    (1 ≤ leastRadius 9 criticalAsymptotic ∧ leastRadius 9 criticalAsymptotic ≤ 3) ∧
    leastRadius 10 criticalAsymptotic = 1 ∧
    (1 ≤ leastRadius 7 exponentDecay ∧ leastRadius 7 exponentDecay ≤ 4) ∧
    (1 ≤ leastRadius 8 exponentDecay ∧ leastRadius 8 exponentDecay ≤ 3) ∧
    (1 ≤ leastRadius 9 exponentDecay ∧ leastRadius 9 exponentDecay ≤ 3) ∧
    leastRadius 10 exponentDecay = 1 := by
  obtain ⟨h7, h8, h9, h10, _⟩ := h
  have both {d R : ℕ} (hr : 0 < R) (ha : criticalAsymptotic (ballSteps d R)) :
      (1 ≤ leastRadius d criticalAsymptotic ∧ leastRadius d criticalAsymptotic ≤ R) ∧
      (1 ≤ leastRadius d exponentDecay ∧ leastRadius d exponentDecay ≤ R) := by
    have a := radius_bounds hr ha
    have e := radius_bounds hr (exponent_of_asymptotic ha)
    exact ⟨⟨a.1, a.2.1⟩, ⟨e.1, e.2.1⟩⟩
  obtain ⟨a7, e7⟩ := both (by decide) h7
  obtain ⟨a8, e8⟩ := both (by decide) h8
  obtain ⟨a9, e9⟩ := both (by decide) h9
  obtain ⟨a10, e10⟩ := both (by decide) h10
  exact ⟨a7, a8, a9, le_antisymm a10.2 a10.1, e7, e8, e9, le_antisymm e10.2 e10.1⟩

/-! ## Appendix E.2. The missing entry counts trails to one specified vertex. -/

/-- A nearest-neighbour increment with value 1 in coordinate j is that positive unit vector. -/
theorem step_of_coord_one {x : Site 10} (hx : x ∈ nnSteps) {j : Fin 10} (hj : x j = 1) :
    x = Pi.single j 1 := by
  have h := hx.2
  unfold l1 at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj] at h
  funext k
  by_cases hk : k = j
  · simp [hk, hj]
  have hle := Finset.single_le_sum (f := fun i => (x i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  rw [Pi.single_eq_of_ne hk]
  omega

theorem axisWord_injective : Function.Injective axisWord := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hv := congrFun (congrFun h i) (σ i).castSucc
  simpa [axisWord, Pi.single_apply] using hv

/-- Distinct positive axes cannot traverse the same unordered pair of vertices. -/
theorem axisWord_trail (σ : Equiv.Perm (Fin 9)) : Function.Injective (wordBond (axisWord σ)) := by
  intro i j hij
  by_contra hn
  have hne : (σ i).castSucc ≠ (σ j).castSucc :=
    fun h => hn (σ.injective (Fin.castSucc_injective _ h))
  dsimp only [wordBond] at hij
  rcases Sym2.eq_iff.mp hij with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    have ha := congrFun h (σ i).castSucc <;>
    have hb := congrFun h' (σ i).castSucc <;>
    simp only [Pi.add_apply, axisWord, Pi.single_eq_same, Pi.single_eq_of_ne hne] at ha hb <;>
    omega

theorem axisWord_mem (σ : Equiv.Perm (Fin 9)) : axisWord σ ∈ nineTrails := by
  refine ⟨?_, ?_, axisWord_trail σ⟩
  · intro i
    have h : l1 (axisWord σ i) = 1 := by
      simp [l1, axisWord, Pi.single_apply, apply_ite Int.natAbs]
    exact ⟨by rw [h]; decide, h.le⟩
  · unfold axisWord
    rw [Equiv.sum_comp σ (fun j : Fin 9 => (Pi.single j.castSucc 1 : Site 10))]
    funext j
    induction j using Fin.lastCases with
    | last =>
      simp [Finset.sum_apply, Pi.single_apply, nineTarget]
      exact fun {j} => (Fin.castSucc_ne_last j).symm
    | cast j =>
      simp [Finset.sum_apply, Pi.single_apply, nineTarget]
      exact Fin.castSucc_ne_last j

/-- The endpoint forces each positive direction, even without assuming the trail condition. -/
theorem forced_axes {w : NineWord} (hw : ∀ i, w i ∈ nnSteps) (he : ∑ i, w i = nineTarget) :
    ∃ σ, axisWord σ = w := by
  have hits (j : Fin 9) : ∃ i, w i j.castSucc = 1 := by
    by_contra! hn
    have hs := congrFun he j.castSucc
    simp only [Finset.sum_apply, nineTarget, ite_eq_right (Fin.castSucc_ne_last j)] at hs
    have hu : ∑ i, w i j.castSucc ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      have h := (coord_le_l1 (w i) j.castSucc).trans (hw i).2
      have := hn i
      omega
    omega
  choose f hf using hits
  have hu (j : Fin 9) : w (f j) = Pi.single j.castSucc 1 := step_of_coord_one (hw _) (hf j)
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hn
    have hval := hf i
    rw [h, hu, Pi.single_eq_of_ne (fun heq => hn (Fin.castSucc_injective _ heq))] at hval
    omega
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e.symm, ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [axisWord, Equiv.symm_apply_apply]
  exact (hu j).symm

/-- Q09A, lines 1647–1649. The nine-step bond-avoiding count at the fixed target is 9!. -/
theorem nineTrails_count : nineTrails.ncard = Nat.factorial 9 := by
  have h : nineTrails = axisWord '' Set.univ := by
    ext w
    constructor
    · intro hw
      obtain ⟨σ, rfl⟩ := forced_axes hw.1 hw.2.1
      exact ⟨σ, Set.mem_univ _, rfl⟩
    · rintro ⟨σ, _, rfl⟩
      exact axisWord_mem σ
  rw [h, Set.ncard_image_of_injective _ axisWord_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-! ## HHS Definition 1.1 for the punctured ball -/

open MeasureTheory

theorem continuous_real_l1 (d : ℕ) :
    Continuous (fun x : Frequency d => ∑ i, |x i|) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).abs

theorem continuumBall_measurable (d : ℕ) : MeasurableSet (continuumBall d) :=
  (isOpen_lt continuous_const (continuous_real_l1 d)).measurableSet.inter
    (isClosed_le (continuous_real_l1 d) continuous_const).measurableSet

theorem continuumBall_subset (d : ℕ) :
    continuumBall d ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
  intro x hx
  have h (j : Fin d) : -1 ≤ x j ∧ x j ≤ 1 := by
    apply abs_le.mp
    exact (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans hx.2
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem continuumBall_volume_pos {d : ℕ} (hd : 0 < d) :
    0 < volume.real (continuumBall d) := by
  have hfin : volume (continuumBall d) < ⊤ :=
    (measure_mono (continuumBall_subset d)).trans_lt isCompact_Icc.measure_lt_top
  let U : Set (Frequency d) := {x | 0 < ∑ i, |x i| ∧ ∑ i, |x i| < 1}
  have ho : IsOpen U := (isOpen_lt continuous_const (continuous_real_l1 d)).inter
    (isOpen_lt (continuous_real_l1 d) continuous_const)
  have hne : U.Nonempty := by
    refine ⟨Pi.single ⟨0, hd⟩ (1 / 2 : ℝ), ?_⟩
    norm_num [U, Pi.single_apply, apply_ite abs]
  have hsub : U ⊆ continuumBall d := fun _ h => ⟨h.1, h.2.le⟩
  exact ENNReal.toReal_pos ((ho.measure_pos volume hne).trans_le (measure_mono hsub)).ne' hfin.ne

theorem real_l1_sublevel_convex (d : ℕ) (r : ℝ) :
    Convex ℝ {x : Frequency d | ∑ i, |x i| ≤ r} := by
  intro x hx y hy a b ha hb hab
  change ∑ i, |(a • x + b • y) i| ≤ r
  calc
    _ ≤ ∑ i, (a * |x i| + b * |y i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        (abs_add_le (a * x i) (b * y i))
    _ = a * (∑ i, |x i|) + b * (∑ i, |y i|) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- The two constant pieces of h have a null interface, including the deleted origin. -/
theorem continuumBall_frontier_null (d : ℕ) : volume (frontier (continuumBall d)) = 0 := by
  let C := fun r : ℝ => {x : Frequency d | ∑ i, |x i| ≤ r}
  have h : continuumBall d = C 1 ∩ (C 0)ᶜ := by
    ext x
    simp [C, continuumBall, and_comm]
  rw [h]
  have hsub : frontier (C 1 ∩ (C 0)ᶜ) ⊆ frontier (C 1) ∪ frontier (C 0) := by
    intro x hx
    rcases frontier_inter_subset (C 1) (C 0)ᶜ hx with h1 | h0
    · exact Or.inl h1.1
    · exact Or.inr (by simpa only [frontier_compl] using h0.2)
  exact measure_mono_null hsub (measure_union_null
    ((real_l1_sublevel_convex d 1).addHaar_frontier volume)
    ((real_l1_sublevel_convex d 0).addHaar_frontier volume))

/-- G07, line 79. The two pieces are continuous and h is bounded and supported in the unit box. -/
theorem ballDensity_pieces (d : ℕ) :
    ContinuousOn (ballDensity d) (continuumBall d) ∧
    ContinuousOn (ballDensity d) (continuumBall d)ᶜ ∧
    (∀ x, 0 ≤ ballDensity d x ∧ ballDensity d x ≤ (volume.real (continuumBall d))⁻¹) ∧
    Function.support (ballDensity d) ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
  have hc : 0 ≤ (volume.real (continuumBall d))⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  refine ⟨continuousOn_const.congr (fun x hx => Set.indicator_of_mem hx _),
    continuousOn_const.congr (fun x hx => Set.indicator_of_notMem hx _), ?_, ?_⟩
  · intro x
    by_cases h : x ∈ continuumBall d <;> simp [ballDensity, h, hc]
  · intro x hx
    apply continuumBall_subset d
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)

/-- G07, line 79. The normalization in HHS Definition 1.1 is the integral over the unit box. -/
theorem ballDensity_integral {d : ℕ} (hd : 0 < d) :
    (∫ x in Set.Icc (fun _ => -1) (fun _ => 1), ballDensity d x) = 1 := by
  rw [ballDensity, setIntegral_indicator (continuumBall_measurable d),
    Set.inter_eq_self_of_subset_right (continuumBall_subset d), setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ (continuumBall_volume_pos hd).ne']

/-- G07, line 79. Invariance under arbitrary permutations and independent changes of sign. -/
theorem ballDensity_invariant {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool)
    (x : Frequency d) :
    ballDensity d (fun i => if ε i then -x (σ i) else x (σ i)) = ballDensity d x := by
  have h : (∑ i, |if ε i then -x (σ i) else x (σ i)|) = ∑ i, |x i| := by
    simpa [apply_ite abs] using Equiv.sum_comp σ (fun i => |x i|)
  have hm : (fun i => if ε i then -x (σ i) else x (σ i)) ∈ continuumBall d ↔
      x ∈ continuumBall d := by simp only [continuumBall, Set.mem_ofPred_eq, h]
  unfold ballDensity
  by_cases hx : x ∈ continuumBall d
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hm.mp hx)]

theorem sample_mem {d R : ℕ} (hr : 0 < R) (x : Site d) :
    (fun j => (x j : ℝ) / R) ∈ continuumBall d ↔ x ∈ ballSteps d R := by
  have hr' : 0 < (R : ℝ) := by exact_mod_cast hr
  have hcast (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    cases z with
    | ofNat n => simp
    | negSucc n =>
      simp
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      ring
  have hsum : ∑ i, |(x i : ℝ) / R| = (l1 x : ℝ) / R := by
    simp only [l1, Nat.cast_sum, Finset.sum_div, abs_div, abs_of_pos hr', hcast]
  simp only [continuumBall, Set.mem_ofPred_eq, hsum, div_pos_iff_of_pos_right hr',
    div_le_iff₀ hr', one_mul, ballSteps]
  norm_cast

theorem sample_sum {d R : ℕ} (hr : 0 < R) :
    (∑' y : Site d, ballDensity d (fun j => (y j : ℝ) / R)) =
    (degree (ballSteps d R) : ℝ) * (volume.real (continuumBall d))⁻¹ := by
  have hf : (ballSteps d R).Finite := (fullBall_finite d R).subset (fun _ h => h.2)
  rw [tsum_eq_sum (s := hf.toFinset)]
  · rw [degree, Set.ncard_eq_toFinset_card _ hf, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro y hy
    exact Set.indicator_of_mem ((sample_mem hr y).mpr (hf.mem_toFinset.mp hy)) _
  · intro y hy
    exact Set.indicator_of_notMem (fun h => hy (hf.mem_toFinset.mpr ((sample_mem hr y).mp h))) _

/-- G07, line 79. The sample denominator is positive and HHS (1.3) gives the uniform ball. -/
theorem sampledKernel_ball {d R : ℕ} (hd : 0 < d) (hr : 0 < R) :
    (0 < ∑' y : Site d, ballDensity d (fun j => (y j : ℝ) / R)) ∧
    sampledKernel (ballDensity d) R = stepKernel (ballSteps d R) := by
  have hv := inv_pos.mpr (continuumBall_volume_pos hd)
  constructor
  · have hf : (ballSteps d R).Finite := (fullBall_finite d R).subset (fun _ h => h.2)
    have hdeg : 0 < degree (ballSteps d R) := by
      apply (Set.ncard_pos hf).mpr
      let x : Site d := Pi.single ⟨0, hd⟩ 1
      have h : l1 x = 1 := by simp [x, l1, Pi.single_apply, apply_ite Int.natAbs]
      exact ⟨x, by change 0 < l1 x ∧ l1 x ≤ R; rw [h]; exact ⟨Nat.zero_lt_one, hr⟩⟩
    rw [sample_sum hr]
    positivity
  · funext x
    rw [sampledKernel, sample_sum hr, stepKernel, ballDensity]
    by_cases hx : x ∈ ballSteps d R
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((sample_mem hr x).mpr hx)]
      rw [div_mul_eq_div_div_swap, div_self hv.ne', one_div]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (sample_mem hr x).mp hx),
        zero_div]

end C710.Numeric
