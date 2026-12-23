module

public import C710.Proofs.Comparison
public import C710.Proofs.PathCount
public import C710.Proofs.Spread

@[expose] public section


/-! Conditional assembly of the two estimates of Proposition 1.2. -/

namespace C710.Main

open Numeric Geometry Comparison
open scoped ENNReal

/-- Lines 63–76. The three spread-out balls and the entire family of cubes. -/
def AllSpread (P : ∀ {d : ℕ}, Set (Site d) → Prop) : Prop :=
  P (ballSteps 7 4) ∧ P (ballSteps 8 3) ∧ P (ballSteps 9 3) ∧
    ∀ d ≥ 7, P (cubeSteps d)

/-- IF, lines 114–120. The uniform Fourier estimates on a left neighbourhood. -/
def FourierInput {d : ℕ} (S : Set (Site d)) : Prop :=
  ∃ z₀ C : ℝ, z₀ < zc S ∧ 0 < C ∧ ∀ p : unitInterval,
    z₀ < z S p → z S p < zc S → fourierBound S p C

/-- IB, lines 114–120. The uniform block estimate on a left neighbourhood. -/
def BlockInput {d : ℕ} (S : Set (Site d)) : Prop :=
  ∃ (z₀ : ℝ) (ρ : ℝ≥0∞), z₀ < zc S ∧ ρ < 1 ∧ ∀ p : unitInterval,
    z₀ < z S p → z S p < zc S → blockBound S p ρ

/-- S13 and S16, lines 506–520. The scalar bootstrap ceiling and the two
comparison inequalities are the outstanding analytic inputs to SB. -/
def SpreadInput {d : ℕ} (S : Set (Site d)) : Prop :=
  ∀ p : unitInterval, 1 ≤ z S p → z S p < zc S →
    z S p ≤ 101 / 100 ∧ Spread.Comparison S p

/-- SB, lines 515–520. A certified row supplies a uniform block constant on 1 < z < z_c. -/
theorem block_of_row {d : ℕ} {S : Set (Site d)} (hs : Admissible S)
    {m : ℕ} {x y w r : ℝ} (hm : 2 < m) (hd : m ≤ degree S)
    (hrow : Row S x y w) (hr : spreadRow m x y w r) (h : SpreadInput S) :
    1 < zc S ∧ ENNReal.ofReal r < 1 ∧
      ∀ p : unitInterval, 1 < z S p → z S p < zc S → blockBound S p (ENNReal.ofReal r) := by
  have hdeg := hm.trans_le hd
  have hne : S.Nonempty := (Set.ncard_pos hs.finite).mp ((by decide : 0 < 2).trans hdeg)
  refine ⟨PathCount.zc_gt_one hs hdeg, ENNReal.ofReal_lt_one.mpr hr.2.2, ?_⟩
  intro p hp hp'
  obtain ⟨hz, hc⟩ := h p hp.le hp'
  have hpos : 0 < (m : ℝ) := by exact_mod_cast ((by decide : 0 < 2).trans hm)
  exact (spread_blockBound hr (Nat.cast_le.mpr hd) hpos hrow.1 hrow.2.1 hrow.2.2
    (Spread.v_le hs.finite hne hz hc) (Spread.t_le hc.first)).1

/-- SB, lines 426–439 and 519–520. The dimension-seven row works for every cube.
The other three constants apply to the three individual spread-out balls. -/
theorem spread_blocks (hWalk : WalkEstimates) (hS : AllSpread SpreadInput) :
    AllSpread BlockInput := by
  obtain ⟨h7, h8, h9, hc⟩ := hS
  obtain ⟨hd7, hd8, hd9⟩ := BallCount.degrees
  obtain ⟨hr7, hr8, hr9⟩ := ball_rows
  have b7 := block_of_row (r := 142 / 10000) (ball_admissible 7 4 (by decide)) (by decide)
    hd7.ge hWalk.ball7 (by simpa using hr7) h7
  have b8 := block_of_row (r := 216 / 10000) (ball_admissible 8 3 (by decide)) (by decide)
    hd8.ge hWalk.ball8 (by simpa using hr8) h8
  have b9 := block_of_row (r := 129 / 10000) (ball_admissible 9 3 (by decide)) (by decide)
    hd9.ge hWalk.ball9 (by simpa using hr9) h9
  refine ⟨⟨1, _, b7⟩, ⟨1, _, b8⟩, ⟨1, _, b9⟩, ?_⟩
  intro d hd
  exact ⟨1, _, block_of_row (r := 160 / 10000) (cube_admissible d) (by decide)
    (Cube.degree_bounds hd).1 (cube_row hWalk d hd) (by simpa using cube_rows.1) (hc d hd)⟩

/-- NB, lines 846–850. NB6 gives IB with the uniform constant 0.811. -/
theorem nn_blocks (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000)) : BlockInput nnSteps := by
  have hm : degree nnSteps = 20 := by rw [nnSteps, degree_eq_count, radius_one_count]
  refine ⟨1, nnCeiling, PathCount.zc_gt_one (S := nnSteps) (ball_admissible 10 1 (by decide))
    (by rw [hm]; decide), nnCeiling_lt_one, ?_⟩
  intro p _ hp
  apply Diagrams.nn_block_of_critical hB hV
  exact le_of_not_gt fun h => hp.not_ge
    (mul_le_mul_of_nonneg_left (show (pc nnSteps : ℝ) ≤ (p : ℝ) from h.le)
      (Nat.cast_nonneg _))

/-- Lines 114–122. Use the larger lower endpoint to satisfy IF and IB simultaneously. -/
theorem apply_criterion (hcrit : claim_spatialCriterion) {d : ℕ} {S : Set (Site d)}
    (hd : 7 ≤ d) (hs : Admissible S) (hf : FourierInput S) (hb : BlockInput S) :
    criticalAsymptotic S := by
  obtain ⟨a, C, ha, hC, hf⟩ := hf
  obtain ⟨b, ρ, hb, hρ, ht⟩ := hb
  refine hcrit d S hd hs ⟨max a b, C, ρ, max_lt ha hb, hC, hρ, ?_⟩
  intro p hp hu
  obtain ⟨ha', hb'⟩ := max_lt_iff.mp hp
  exact ⟨hf p ha' hu, ht p hb' hu⟩

/-- THM, lines 57–77 and 850. Conditional reduction of the exact four-family theorem
to CRIT, SF, SB, NF and the two NB6 ceilings. G14 and NB7 are discharged here. -/
theorem main_of_estimates (hcrit : claim_spatialCriterion) (hSF : AllSpread FourierInput)
    (hSB : AllSpread BlockInput) (hNF : FourierInput nnSteps)
    (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000)) : claim_main := by
  obtain ⟨f7, f8, f9, fc⟩ := hSF
  obtain ⟨b7, b8, b9, bc⟩ := hSB
  exact ⟨apply_criterion hcrit (by decide) (ball_admissible 7 4 (by decide)) f7 b7,
    apply_criterion hcrit (by decide) (ball_admissible 8 3 (by decide)) f8 b8,
    apply_criterion hcrit (by decide) (ball_admissible 9 3 (by decide)) f9 b9,
    apply_criterion hcrit (by decide) (ball_admissible 10 1 (by decide)) hNF (nn_blocks hB hV),
    fun d hd => apply_criterion hcrit hd (cube_admissible d) (fc d hd) (bc d hd)⟩

end C710.Main
