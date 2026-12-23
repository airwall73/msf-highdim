module

public import C710.Proofs.BallCount
public import C710.Proofs.Cube

@[expose] public section


/-! The comparisons in (11) and the tighter inputs on line 497. -/

noncomputable section
namespace C710.Comparison

open Numeric Geometry
open scoped ENNReal

/-- Lines 426–437. The three integral entries of one row, in millionths. -/
def Row {d : ℕ} (S : Set (Site d)) (x y w : ℝ) : Prop :=
  walkIntegral S 1 ≤ x / 10 ^ 6 ∧ walkIntegral S 2 ≤ y / 10 ^ 6 ∧
    walkIntegral S 3 ≤ w / 10 ^ 6

/-- Lines 430–434 and 916. Inputs from BALL7–BALL9, A20 and the uniform part
of A21. The bounds on the series costs still require the Appendix A verification. -/
structure WalkEstimates : Prop where
  ball7 : Row (ballSteps 7 4) 592 934 3559
  ball8 : Row (ballSteps 8 3) 1475 2035 3884
  ball9 : Row (ballSteps 9 3) 1016 1291 2077
  series : ∀ d ≥ 7, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → Cube.PositiveEstimate d j
  first : Cube.uniformCost 1 ≤ ENNReal.ofReal (625 / 10 ^ 6)
  second : Cube.uniformCost 2 ≤ ENNReal.ofReal (1071 / 10 ^ 6)
  third : Cube.uniformCost 3 ≤ ENNReal.ofReal (3601 / 10 ^ 6)

/-- A22 and U07, lines 434 and 916. Transfer the three d = 7 bounds to all d ≥ 7. -/
theorem cube_row (h : WalkEstimates) (d : ℕ) (hd : 7 ≤ d) : Row (cubeSteps d) 625 1071 3601 := by
  have he (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 3) :=
    Cube.integral_le hd hl hu (h.series d hd j hl hu)
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((he 1 (by decide) (by decide)).trans h.first),
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((he 2 (by decide) (by decide)).trans h.second),
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((he 3 (by decide) (by decide)).trans h.third)⟩

/-- S11, line 497. The five common bounds, in the printed order. -/
def Tight (e1 e2 e3 η n0 n1 : ℝ) : Prop :=
  e1 ≤ 1476 / 10 ^ 6 ∧ e2 ≤ 2037 / 10 ^ 6 ∧ e3 ≤ 3885 / 10 ^ 6 ∧
    η ≤ 1203 / 10 ^ 6 ∧ max n0 n1 ≤ 1850 / 10 ^ 6

/-- Lines 486–490. The four strict and non-strict tests of (11). -/
def Tests (e1 e2 e3 η n0 n1 : ℝ) : Prop :=
  η ≤ 1 / 512 ∧ max (max e1 n0) n1 < 2144 / 10 ^ 6 ∧
    e2 < 2678 / 10 ^ 6 ∧ e3 < 4148 / 10 ^ 6

/-- Lines 458–481. Evaluate a comparison with the ball-specific n₀ and n₁. -/
def ballInputs (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (d R : ℕ) : Prop :=
  let m : ℝ := degree (ballSteps d R)
  let η := 1 / m
  let e := walkIntegral (ballSteps d R)
  let h2 := (m - 1 - BallCount.size (d - 1) R) / m ^ 2
  let h3 := (3 * m + 1) / m ^ 3
  let k1 : ℝ := 101 / 100
  let k2 : ℝ := 109 / 100
  let n0 := e 1 + h2 + h3
  let n1 := (k1 * η + k1 ^ 2 * h2 + k1 ^ 3 * h3 + k1 ^ 4 * k2 * (e 1 - η)) / (k1 * k2)
  P (e 1) (e 2) (e 3) η n0 n1

/-- Line 485. The cube uses n₀ = η + e₁ and n₁ = η/K₂ + K₁e₁. -/
def cubeInputs (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) (d : ℕ) : Prop :=
  let η := 1 / (degree (cubeSteps d) : ℝ)
  let e := walkIntegral (cubeSteps d)
  P (e 1) (e 2) (e 3) η (η + e 1) (η / (109 / 100) + (101 / 100) * e 1)

/-- S11, lines 495–498. Substitute the graph degrees and the integral ceilings,
retaining the subtraction of η inside the ball formula. -/
theorem common_bounds (h : WalkEstimates) :
    ballInputs Tight 7 4 ∧ ballInputs Tight 8 3 ∧ ballInputs Tight 9 3 ∧
      ∀ d ≥ 7, cubeInputs Tight d := by
  obtain ⟨hm7, hm8, hm9⟩ := BallCount.degrees
  have hb7 : BallCount.size (7 - 1) 4 = 1289 := by rw [BallCount.size_formula]; decide
  have hb8 : BallCount.size (8 - 1) 3 = 575 := by rw [BallCount.size_formula]; decide
  have hb9 : BallCount.size (9 - 1) 3 = 833 := by rw [BallCount.size_formula]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.ball7
    dsimp only [ballInputs, Tight]
    rw [hm7, hb7, max_le_iff]
    norm_num
    exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h1], by linarith only [h1]⟩
  · obtain ⟨h1, h2, h3⟩ := h.ball8
    dsimp only [ballInputs, Tight]
    rw [hm8, hb8, max_le_iff]
    norm_num
    exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h1], by linarith only [h1]⟩
  · obtain ⟨h1, h2, h3⟩ := h.ball9
    dsimp only [ballInputs, Tight]
    rw [hm9, hb9, max_le_iff]
    norm_num
    exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h1], by linarith only [h1]⟩
  · intro d hd
    obtain ⟨h1, h2, h3⟩ := cube_row h d hd
    have he := (Cube.degree_bounds hd).2
    norm_num at he
    dsimp only [cubeInputs, Tight]
    rw [max_le_iff]
    norm_num
    exact ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [he], by linarith only [he, h1], by linarith only [he, h1]⟩

theorem tests_of_tight {a b c e n m : ℝ} (h : Tight a b c e n m) : Tests a b c e n m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [max_le_iff] at h5
  unfold Tests
  rw [max_lt_iff, max_lt_iff]
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;> linarith

/-- COMP, lines 485–491. All three balls and every cube pass the four tests of (11). -/
theorem all_comparisons (h : WalkEstimates) :
    ballComparison 7 4 ∧ ballComparison 8 3 ∧ ballComparison 9 3 ∧
      ∀ d ≥ 7, cubeInputs Tests d := by
  obtain ⟨h7, h8, h9, hc⟩ := common_bounds h
  exact ⟨tests_of_tight h7, tests_of_tight h8, tests_of_tight h9,
    fun d hd => tests_of_tight (hc d hd)⟩

end C710.Comparison
