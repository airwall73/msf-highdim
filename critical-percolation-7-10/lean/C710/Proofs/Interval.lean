module

public import C710.Proofs.Numeric

@[expose] public section


/-! Interval tests in §4.2. The reciprocal inequality is the separate input R20. -/

namespace C710.Interval

open Numeric

/-- R20, lines 624–628. On the interval through p with Fourier ceiling γ, the reciprocal
susceptibility is positive and has the stated integrated upper bound up to the cutoff.
The proof of this analytic estimate from DELS and DELT is a separate obligation. -/
def ReciprocalEstimate (χ : ℝ → ℝ) (γ I p : ℝ) : Prop :=
  ∀ y ∈ Set.Icc 0 (20 * (p - pTwo)), pTwo + y / 20 ≤ 54 / 1000 →
    0 < 1 / χ (pTwo + y / 20) ∧ 1 / χ (pTwo + y / 20) ≤ reciprocalBound γ I y

/-- R23, lines 624–636. An interval satisfying R20 cannot reach a negative test point. -/
theorem length_lt {χ : ℝ → ℝ} {γ I p c y : ℝ} (hR20 : ReciprocalEstimate χ γ I p)
    (hγ : 0 ≤ γ) (hc : γ ≤ c) (hI : I ≤ 405 / 1000) (hy : 0 ≤ y)
    (test : lengthTest c y) : 20 * (p - pTwo) < y := by
  by_contra! h
  obtain ⟨hpos, hub⟩ := hR20 y ⟨hy, h⟩ test.1.le
  exact (hpos.trans_le hub).not_ge (test.2 γ I hγ hc hI).le

/-- R23, lines 629–636. The three certified strict lengths for Γ₂ ≤ 1.25, 1.30 or 1.40. -/
theorem interval_lengths {χ : ℝ → ℝ} {γ I p : ℝ} (hR20 : ReciprocalEstimate χ γ I p)
    (hγ : 0 ≤ γ) (hI : I ≤ 405 / 1000) :
    (γ ≤ 125 / 100 → 20 * (p - pTwo) < width) ∧
    (γ ≤ 130 / 100 → 20 * (p - pTwo) < 790 / 100000) ∧
    (γ ≤ 140 / 100 → 20 * (p - pTwo) < 793 / 100000) := by
  exact ⟨fun hc => length_lt hR20 hγ hc hI (by norm_num [width]) lengthTest_125,
    fun hc => length_lt hR20 hγ hc hI (by norm_num) lengthTest_130,
    fun hc => length_lt hR20 hγ hc hI (by norm_num) lengthTest_140⟩

end C710.Interval
