module

public import C710.Proofs.CubePrices
public import C710.Proofs.HKSBootstrap

@[expose] public section


/-! The cube contribution to the spread-out bootstrap. -/
noncomputable section
namespace C710.Cube.Certificate

open Numeric Geometry Comparison
open scoped ENNReal

variable {d : ℕ}

/-- A22 and U07, lines 434 and 916. The verified positive series
majorizes the walk integrals of every cube in dimension at least seven. -/
theorem uniform_row (hd : 7 ≤ d) : Row (cubeSteps d) 625 1071 3601 := by
  have h (j : ℕ) (hl : 1 ≤ j) (hu : j ≤ 3) :=
    (integral_le hd hl hu (drop_negative hd (expansion hd hl (by omega)))).trans
      (uniform_le decay hl hu)
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((h 1 (by decide) (by decide)).trans row7.1),
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((h 2 (by decide) (by decide)).trans row7.2.1),
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
      ((h 3 (by decide) (by decide)).trans row7.2.2)⟩

/-- S11 and COMP, lines 485–498. The uniform cube estimates meet
both the common and the tighter HKS input ceilings. -/
theorem comparisons (hd : 7 ≤ d) : cubeInputs Tight d ∧ cubeInputs Tests d := by
  have hh : cubeInputs Tight d := by
    obtain ⟨h1,h2,h3⟩ := uniform_row hd
    have he := (degree_bounds hd).2
    norm_num at he
    dsimp only [cubeInputs,Tight]
    rw [max_le_iff]
    norm_num
    exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3],
      by linarith only [he],by linarith only [he,h1],by linarith only [he,h1]⟩
  exact ⟨hh,tests_of_tight hh⟩

/-- SB, lines 519–520. The cube block ceiling 0.016 follows from
the two HKS tests, subcritical summability and BK alone. -/
theorem cube_block (hd : 7 ≤ d) (ht : HKS.Tests (cubeSteps d))
    (hb : ∀ q, Tails.ConnectionBK (cubeSteps d) q)
    (hs : Marked.SubcriticalSum (cubeSteps d)) :
    1 < zc (cubeSteps d) ∧ ENNReal.ofReal (160/10000) < 1 ∧
    ∀ p, 1 < z (cubeSteps d) p → z (cubeSteps d) p < zc (cubeSteps d) →
      blockBound (cubeSteps d) p (ENNReal.ofReal (160/10000)) := by
  have h := cube_admissible d
  have hi := HKS.subcritical (by omega : 0 < d) h ⟨_,has_unit ⟨0,by omega⟩⟩ ht hb hs
  exact Main.block_of_row h (by decide) (degree_bounds hd).1 (uniform_row hd)
    (by simpa using cube_rows.1) (Inversion.spread_input hd h has_unit hi.1 hi.2)

end C710.Cube.Certificate
