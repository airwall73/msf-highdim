import MSF10.Subcritical

/-! The subcritical starting parameter and the initial weighted Green diagrams. -/

noncomputable section

namespace MSF10

open Set
open WP2 (Site)

/-- [PROVED] The insertion comparison and susceptibility lower bound in
`claim:p2-comparison`, lines 76–80. -/
theorem claim04_proved : claim04 := by
  obtain ⟨hp, hmono, hlower⟩ := subcrit10_proved
  refine ⟨?_, subcrit06_proved.1, hp, hlower, hmono⟩
  change pTwo = (1 / 19 : ℝ) * (2 * Subcritical.L₁ * Subcritical.L₂) /
    (Subcritical.L₁ + Subcritical.L₂)
  rw [subcrit05_proved.1]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- [PROVED] The three-state restricted-path bound gives finite susceptibility on the
probability interval wherever the subcritical determinant is positive. -/
theorem summable_tau_of_subcriticalPolynomial {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hΔ : 0 < subcriticalPolynomial p) : Summable (tau p) := by
  rw [← subcrit03_proved.1] at hΔ
  obtain ⟨_, _, bound⟩ := subcrit03_proved.2.2 p hp
  obtain ⟨_, _, _, _, hτ, _⟩ := bound hΔ
  exact hτ

/-- [PROVED] The determinant criterion, its strict margin at `pTwo`, and strict
subcriticality in `claim:p2-subcritical`, lines 81–84. -/
theorem claim05_proved : claim05 :=
  ⟨fun _ hp hΔ => summable_tau_of_subcriticalPolynomial hp hΔ,
    subcrit06_proved.2.1, subcrit06_proved.2.2.2⟩

private theorem conv_Jpow_zero_left (f : Site dd → ℝ) : conv (Jpow 0) f = f := by
  funext x
  rw [conv, tsum_eq_single x]
  · simp [Jpow]
  · intro y hy
    simp [Jpow, sub_eq_zero, Ne.symm hy]

/-- [PROVED] The first unshifted Green identity in `claim:initial-weights`, lines 85–89. -/
theorem greenWeighted_zero_zero (x : Site dd) :
    greenWeighted 0 0 x = normsq x * G x := by
  change conv (conv (Jpow 0) (Jpow 0)) (fun y => normsq y * G y) x = _
  simp only [conv_Jpow_zero_left]

end MSF10
