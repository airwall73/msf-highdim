import MSF10.Summability

/-! The spatial estimates in `claim21`, using Hara v3, Lemmas 1.7–1.9 and (1.62). -/

noncomputable section

namespace MSF10

open MeasureTheory Set
open WP2 (Site)
open scoped ENNReal

open private nonOdd from MSF10.InputDefinitions
open private tau_nonneg from MSF10.Subcritical
open private spreadLaw_probability from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

/-- [PROVED] The continuation hypotheses of `claim17` give critical square summability.
Apply the existing summability result at `q = 21/16` and use `0 ≤ tau pc x ≤ 1`. -/
theorem critical_tau_square_summable_of_continuation
    (coefficients : ℝ → QuotientData) (majorants : QuotientMajorants) {m : ℝ} (hm : 0 < m)
    (hcoeff : ∀ p ∈ Ico pTwo pc, (coefficients p).ValidAt majorants p ∧
      ∀ k ∈ torusBox, m ≤ (coefficients p).Φ k)
    (hode : ∀ p ∈ Ico pTwo pc, 15 * chi p ^ 2 ≤ deriv chi p) :
    Summable (fun x : Site dd => tau pc x ^ 2) := by
  have hs := critical_tau_summable_of_continuation coefficients majorants hm hcoeff hode
    (q := 21 / 16) (by norm_num) (by norm_num)
  refine hs.of_nonneg_of_le (fun x => sq_nonneg (tau pc x)) fun x => ?_
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge' (tau_nonneg pc x) measureReal_le_one
    (by norm_num) (by norm_num)

/-- [PROVED] The second moment in the critical expansion is the initial moment of (1.62).
It is the moment in Hara v3, Proposition 1.3, (1.24). -/
private theorem moment_two_of_expansion {lace : Site dd → ℝ} (h : Hara.CriticalExpansion lace) :
    Hara.Moment lace 2 := by
  have hWeight (x : Site dd) : latticeNorm x ^ (2 : ℝ) = normsq x := by
    rw [Real.rpow_two]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i : ℝ))
  simpa only [Hara.Moment, hWeight] using h.2.1

private theorem nonOdd_sub_half (m : ℤ) : nonOdd ((m : ℝ) - 1 / 2) := by
  intro n hn
  have h : 2 * m = 4 * (n : ℤ) + 3 := by
    exact_mod_cast (show 2 * (m : ℝ) = 4 * (n : ℝ) + 3 by linarith only [hn])
  omega

/-- [PROVED] One application of Hara v3, (1.62), with `ε = 1/2` and `2 ≤ ⌊φ⌋ ≤ 4`.
Lemma 1.9, (1.55)–(1.56), gives the bubble and triangle for Lemma 1.8(ii), (1.51). -/
private theorem momentUpdate_half (hara : HaraInput) {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace) (hMarked : Hara.MarkedEstimates lace)
    (hH : Hara.hDiagram 2 < ∞) {φ : ℝ} (hφ : 2 ≤ φ) (hFloor : ⌊φ⌋ ≤ 4)
    (hMoment : Hara.Moment lace φ) : Hara.Moment lace ((⌊φ⌋ : ℝ) + 3 / 2) := by
  have hFloor₂ : (2 : ℤ) ≤ ⌊φ⌋ := Int.le_floor.mpr (by exact_mod_cast hφ)
  have h₂ : (2 : ℝ) ≤ (⌊φ⌋ : ℝ) := by exact_mod_cast hFloor₂
  have h₄ : (⌊φ⌋ : ℝ) ≤ 4 := by exact_mod_cast hFloor
  let γ : ℝ := (⌊φ⌋ : ℝ) - 1 / 2
  have hγ₀ : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_le : γ ≤ (⌊φ⌋ : ℝ) := by dsimp [γ]; linarith
  have hγ_lt : γ < 4 := by dsimp [γ]; linarith
  have hγ_floor : ⌊γ⌋ = ⌊φ⌋ - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    dsimp [γ]
    constructor <;> linarith
  have hγ_frac : γ - (⌊γ⌋ : ℝ) = 1 / 2 := by
    rw [hγ_floor]
    push_cast
    dsimp [γ]
    ring
  have allowed (β : ℕ) (hβ : β ≤ 2) (hEven : Even β) : Hara.AllowedWeights φ β γ := by
    have hβ₂ : (β : ℝ) ≤ 2 := by exact_mod_cast hβ
    refine ⟨Nat.cast_nonneg β, hγ₀, ?_, nonOdd_sub_half _, hβ₂.trans h₂, hγ_le, ?_⟩
    · obtain ⟨m, hm⟩ := hEven
      intro n hn
      have h : β = 2 * n + 1 := by exact_mod_cast hn
      omega
    · rw [Int.floor_natCast, Int.cast_natCast, sub_self, zero_add, hγ_frac]
      norm_num
  have hDiagrams := (hara.weightedDiagrams lace φ hExpansion (by linarith) hMoment).2.1
  have hBubble : Hara.bubble 2 γ < ∞ :=
    (hDiagrams 2 γ (allowed 2 (by decide) ⟨1, rfl⟩)).1 (by linarith)
  have hTriangleWeights : Hara.AllowedWeights φ 0 γ :=
    by simpa only [Nat.cast_zero] using allowed 0 (by decide) ⟨0, rfl⟩
  have hTriangle : Hara.triangle 0 γ < ∞ :=
    (hDiagrams 0 γ hTriangleWeights).2 (by simpa using hγ_lt)
  have hUpdate := hara.momentUpdate lace φ (1 / 2) hExpansion hφ
    (by norm_num) (by norm_num) hMoment
  simp only [min_eq_right h₄, min_eq_right (show (⌊φ⌋ : ℝ) + 2 ≤ 6 by linarith)] at hUpdate
  have hNext := hUpdate (fun _ _ _ => hMarked.2 2 γ (by norm_num) hγ₀ hBubble hTriangle hH) hH
  convert hNext using 1
  ring

/-- [PROVED] Hara v3, (1.62), at the three successive triangle weights `3/2`, `5/2`, `7/2`. -/
theorem claim21_moment_iteration (hara : HaraInput) {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace) (hMarked : Hara.MarkedEstimates lace)
    (hH : Hara.hDiagram 2 < ∞) :
    Hara.Moment lace (7 / 2) ∧ Hara.Moment lace (9 / 2) ∧ Hara.Moment lace (11 / 2) := by
  have hSeven : Hara.Moment lace (7 / 2) := by
    convert momentUpdate_half hara hExpansion hMarked hH le_rfl (by norm_num)
      (moment_two_of_expansion hExpansion) using 1
    norm_num
  have hFloorSeven : ⌊(7 / 2 : ℝ)⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num)
  have hNine : Hara.Moment lace (9 / 2) := by
    convert momentUpdate_half hara hExpansion hMarked hH (by norm_num) (by norm_num [hFloorSeven])
      hSeven using 1
    norm_num [hFloorSeven]
  have hFloorNine : ⌊(9 / 2 : ℝ)⌋ = 4 := Int.floor_eq_iff.mpr (by norm_num)
  refine ⟨hSeven, hNine, ?_⟩
  convert momentUpdate_half hara hExpansion hMarked hH (by norm_num) (by norm_num [hFloorNine])
    hNine using 1
  norm_num [hFloorNine]

private theorem one_add_latticeNorm_le_two_mul_max (x : Site dd) :
    1 + latticeNorm x ≤ 2 * max 1 (latticeNorm x) := by
  linarith only [le_max_left 1 (latticeNorm x), le_max_right 1 (latticeNorm x)]

/-- [PROVED] An absolute spatial moment of order `a` gives summability with weight `(1 + |x|)^a`. -/
private theorem summable_add_one_rpow_of_moment {lace : Site dd → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hAbs : Summable (fun x => |lace x|)) (hMoment : Hara.Moment lace a) :
    Summable (fun x => (1 + latticeNorm x) ^ a * |lace x|) := by
  unfold Hara.Moment at hMoment
  have hnorm (x : Site dd) : 0 ≤ latticeNorm x := Real.sqrt_nonneg _
  refine ((hAbs.add hMoment).mul_left ((2 : ℝ) ^ a)).of_nonneg_of_le
    (fun x => mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (hnorm x)) a) (abs_nonneg _)) ?_
  intro x
  have hmax : max 1 (latticeNorm x) ^ a ≤ 1 + latticeNorm x ^ a := by
    rcases le_total (1 : ℝ) (latticeNorm x) with hx | hx
    · rw [max_eq_right hx]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left hx, Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (hnorm x) a)
  have hWeight : (1 + latticeNorm x) ^ a ≤ (2 : ℝ) ^ a * (1 + latticeNorm x ^ a) := by
    calc
      _ ≤ (2 * max 1 (latticeNorm x)) ^ a :=
        Real.rpow_le_rpow (add_nonneg zero_le_one (hnorm x)) (one_add_latticeNorm_le_two_mul_max x) ha
      _ = (2 : ℝ) ^ a * max 1 (latticeNorm x) ^ a :=
        Real.mul_rpow (by norm_num) (zero_le_one.trans (le_max_left _ _))
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
  calc
    _ ≤ ((2 : ℝ) ^ a * (1 + latticeNorm x ^ a)) * |lace x| :=
      mul_le_mul_of_nonneg_right hWeight (abs_nonneg _)
    _ = _ := by ring

/-- [PROVED] The real pointwise bound given by a finite weighted line. -/
private theorem tau_decay_of_lineSup {a : ℝ} (h : Hara.lineSup a < ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, tau pc x ≤ C * max 1 (latticeNorm x) ^ (-a) := by
  let C := max 1 (Hara.lineSup a).toReal
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  by_cases hx : 1 ≤ latticeNorm x
  · have hnorm : 0 < latticeNorm x := zero_lt_one.trans_le hx
    have hline : ENNReal.ofReal (latticeNorm x ^ a * tau pc x) ≤ Hara.lineSup a :=
      le_iSup (fun y : Site dd => ENNReal.ofReal (latticeNorm y ^ a * tau pc y)) x
    have hreal := ENNReal.toReal_mono h.ne hline
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hnorm.le _) (tau_nonneg pc x)),
      mul_comm] at hreal
    rw [max_eq_right hx, Real.rpow_neg hnorm.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hnorm a)).mpr (hreal.trans (le_max_right _ _))
  · rw [max_eq_left (le_of_not_ge hx), Real.one_rpow, mul_one]
    exact (measureReal_le_one : tau pc x ≤ 1).trans (le_max_left _ _)

private theorem mul_rpow_neg_le_add_one {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (x : Site dd) :
    C * max 1 (latticeNorm x) ^ (-a) ≤ (C * (2 : ℝ) ^ a) * (1 + latticeNorm x) ^ (-a) := by
  have hnorm : 0 ≤ latticeNorm x := Real.sqrt_nonneg _
  have hr : 0 < 1 + latticeNorm x := by positivity
  have hmax : 0 < max 1 (latticeNorm x) := zero_lt_one.trans_le (le_max_left _ _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [Real.rpow_neg hmax.le, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hr a)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hmax a)).mpr
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hmax.le]
  exact Real.rpow_le_rpow hr.le (one_add_latticeNorm_le_two_mul_max x) ha

/-- [PROVED] The `11/2` moment gives the two-point bound by Hara v3, Lemma 1.9, (1.54).
The coefficient bound then follows by Lemma 1.7, (1.46). -/
theorem claim21_pointwise_decay (hara : HaraInput) {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace) (hMarked : Hara.MarkedEstimates lace)
    (hMoment : Hara.Moment lace (11 / 2)) :
    let r := fun x => 1 + latticeNorm x
    ∃ C : ℝ, 0 < C ∧ ∀ x, tau pc x ≤ C * r x ^ (-11 / 2 : ℝ) ∧
      |lace x| ≤ C / r x ^ 11 := by
  dsimp only
  have hNonOdd : nonOdd (11 / 2) := by
    convert nonOdd_sub_half 6 using 1
    norm_num
  have hLine := (hara.weightedDiagrams lace (11 / 2) hExpansion (by norm_num) hMoment).1
    (11 / 2) (by norm_num) hNonOdd le_rfl (by norm_num)
  obtain ⟨A, hA, hTau⟩ := tau_decay_of_lineSup hLine
  obtain ⟨B, hB, hLace⟩ := hMarked.1 (11 / 2) (by norm_num) (by norm_num) ⟨A, hA, hTau⟩
  let tauConstant := A * (2 : ℝ) ^ (11 / 2 : ℝ)
  let laceConstant := B * (2 : ℝ) ^ (11 : ℝ)
  let C := max tauConstant (max laceConstant |lace 0|)
  have hTauConstant : tauConstant ≤ C := le_max_left _ _
  have hLaceConstant : laceConstant ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hOrigin : |lace 0| ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (mul_pos hA (by positivity)).trans_le hTauConstant, ?_⟩
  intro x
  have hr : 0 < 1 + latticeNorm x := add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
  constructor
  · have h := (hTau x).trans (mul_rpow_neg_le_add_one (by norm_num : (0 : ℝ) ≤ 11 / 2) hA.le x)
    rw [neg_div]
    exact h.trans (mul_le_mul_of_nonneg_right hTauConstant (Real.rpow_nonneg hr.le _))
  · by_cases hx : x = 0
    · subst x
      simpa [latticeNorm] using hOrigin
    have hxLace := hLace x hx
    rw [show (-2 * (11 / 2) : ℝ) = -(11 : ℝ) by norm_num] at hxLace
    have h := hxLace.trans (mul_rpow_neg_le_add_one (by norm_num : (0 : ℝ) ≤ 11) hB.le x)
    have hPower : (1 + latticeNorm x) ^ (11 : ℝ) = (1 + latticeNorm x) ^ 11 := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + latticeNorm x) 11
    rw [Real.rpow_neg hr.le, hPower, ← div_eq_mul_inv] at h
    exact h.trans (div_le_div_of_nonneg_right hLaceConstant (pow_nonneg hr.le 11))

/-- [PROVED] The first five conjuncts of `claim21`, through the weighted square summability
of the lace coefficient. -/
theorem claim21_moments (hara : HaraInput) {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace) (hMarked : Hara.MarkedEstimates lace)
    (hH : Hara.hDiagram 2 < ∞) :
    let r := fun x => 1 + latticeNorm x
    Hara.Moment lace (7 / 2) ∧ Hara.Moment lace (9 / 2) ∧
    Summable (fun x => r x ^ (11 / 2 : ℝ) * |lace x|) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x, tau pc x ≤ C * r x ^ (-11 / 2 : ℝ) ∧
      |lace x| ≤ C / r x ^ 11) ∧
    Summable (fun x => r x ^ 12 * |lace x| ^ 2) := by
  dsimp only
  obtain ⟨hSeven, hNine, hEleven⟩ := claim21_moment_iteration hara hExpansion hMarked hH
  have hSum := summable_add_one_rpow_of_moment (by norm_num) hExpansion.1 hEleven
  obtain ⟨C, hC, hDecay⟩ := claim21_pointwise_decay hara hExpansion hMarked hEleven
  refine ⟨hSeven, hNine, hSum, ⟨C, hC, hDecay⟩, ?_⟩
  refine (hSum.mul_left C).of_nonneg_of_le (fun x => ?_) ?_
  · exact mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _) (sq_nonneg _)
  intro x
  let r := 1 + latticeNorm x
  have hr : 1 ≤ r := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hBound : |lace x| * r ^ 11 ≤ C := (le_div_iff₀ (pow_pos hr₀ 11)).mp (hDecay x).2
  have hWeight : r ≤ r ^ (11 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1 : ℝ) ≤ 11 / 2)
  change r ^ 12 * |lace x| ^ 2 ≤ C * (r ^ (11 / 2 : ℝ) * |lace x|)
  calc
    _ = (|lace x| * r ^ 11) * (r * |lace x|) := by ring
    _ ≤ _ := mul_le_mul hBound (mul_le_mul_of_nonneg_right hWeight (abs_nonneg _)) (by positivity) hC.le

end MSF10
