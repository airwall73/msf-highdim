import MSF10.Claim20Arithmetic

/-! `claim25`'s layer recurrence for the Green integrals:
`greenIntegral n (l+1) x = greenIntegral n l x - greenIntegral (n-1) l x` for `1 <= n <= 4`.

The symbols satisfy it pointwise off the origin (`(1-j)^{-n} j^{l+1} = (1-j)^{-n} j^l - (1-j)^{-(n-1)} j^l`
because `j = 1 - (1 - j)`), and the origin is null under `torusMeasure`, so the integrals agree. -/

noncomputable section

namespace MSF10

open MeasureTheory
open WP2 (Site)
open scoped Classical ENNReal Topology

open private greenIntegral_cos mul_green_power_integrable from MSF10.Continuation
open private abs_stepSymbol_ae_lt_one abs_stepSymbol_le_one stepSymbol_continuous from MSF10.OdeBlock

set_option maxHeartbeats 800000

/-- [PROVED] `(1-j)^{-1} - 1 = (1-j)^{-1} j` at every frequency with `|j| < 1`. -/
theorem greenSymbol_sub_one (k : Frequency) (hk : |stepSymbol k| < 1) :
    greenSymbol k - 1 = greenSymbol k * stepSymbol k := by
  have hne : (1 : ℝ) - stepSymbol k ≠ 0 := by
    intro h
    have h1 : stepSymbol k = 1 := by linarith
    rw [h1, abs_one] at hk
    exact lt_irrefl _ hk
  rw [greenSymbol]
  field_simp
  ring

/-- [PROVED] The layer recurrence of `claim25`. -/
theorem greenIntegral_layer (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 4) (l : ℕ) (x : Site dd) :
    greenIntegral n (l + 1) x = greenIntegral n l x - greenIntegral (n - 1) l x := by
  have hn1' : n - 1 ≤ 4 := by omega
  rw [greenIntegral_cos hn (l + 1) x, greenIntegral_cos hn l x, greenIntegral_cos hn1' l x]
  set gs : Frequency → ℝ := greenSymbol
  set ss : Frequency → ℝ := stepSymbol
  have hm1 : ∀ t : ℕ, Measurable (fun k : Frequency => ss k ^ t) := fun t =>
    stepSymbol_continuous.measurable.pow_const t
  have hm2 : Measurable (fun k : Frequency => Real.cos (phase k x)) :=
    Real.continuous_cos.measurable.comp (by unfold phase; fun_prop)
  have hbdd : ∀ t : ℕ, ∀ k : Frequency, |ss k ^ t * Real.cos (phase k x)| ≤ 1 := by
    intro t k
    rw [abs_mul]
    have h1 : |ss k ^ t| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_stepSymbol_le_one k)
    have h2 : |Real.cos (phase k x)| ≤ 1 := Real.abs_cos_le_one _
    calc |ss k ^ t| * |Real.cos (phase k x)| ≤ 1 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hint1 : Integrable (fun k => gs k ^ n * (ss k ^ (l + 1) * Real.cos (phase k x)))
      torusMeasure := mul_green_power_integrable hn ((hm1 (l + 1)).mul hm2) (hbdd (l + 1))
  have hint2 : Integrable (fun k => gs k ^ n * (ss k ^ l * Real.cos (phase k x)))
      torusMeasure := mul_green_power_integrable hn ((hm1 l).mul hm2) (hbdd l)
  have hint3 : Integrable (fun k => gs k ^ (n - 1) * (ss k ^ l * Real.cos (phase k x)))
      torusMeasure := mul_green_power_integrable hn1' ((hm1 l).mul hm2) (hbdd l)
  simp only [torusIntegral, mul_assoc]
  rw [← integral_sub hint2 hint3]
  apply integral_congr_ae
  filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
  have hgs := greenSymbol_sub_one k hk
  have hpow : gs k ^ n = gs k ^ (n - 1) * gs k := by
    have h : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
    conv_lhs => rw [h]
    rw [pow_succ]
  have hfac : gs k * ss k - gs k + 1 = 0 := by linarith [hgs]
  rw [hpow, pow_succ]
  have hd : gs k ^ (n - 1) * gs k * (ss k ^ l * ss k) * Real.cos (phase k x)
      - (gs k ^ (n - 1) * gs k * (ss k ^ l * Real.cos (phase k x))
        - gs k ^ (n - 1) * (ss k ^ l * Real.cos (phase k x)))
      = gs k ^ (n - 1) * (ss k ^ l * Real.cos (phase k x)) * (gs k * ss k - gs k + 1) := by
    ring
  rw [hfac, mul_zero] at hd
  linarith [hd]

end MSF10
