module

public import C710.Proofs.CoeffBounds

@[expose] public section


/-! The two multiplier estimates for the same cutoff quotient.
TailError.approximation derives the error bound from the data.
Only the derivative estimate is left in the two final reductions. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Criterion

variable {d : ℕ} {N F T : Site d → ℝ} {c s : ℝ}

/-- D03 and D13, lines 341–343 and 401–405. The inverse scale is L.
Only the values on the box are constrained by this definition. -/
structure Cutoff (d : ℕ) where
  χ : ℝ → Frequency d → ℝ
  cont : ∀ L, Continuous (χ L)
  bound : ∀ L ≥ 1, ∀ k ∈ torusBox d, |χ L k| ≤ 1
  inner : ∀ L ≥ 1, ∀ k ∈ torusBox d, frequencyNorm k ≤ 1/L → χ L k = 0
  outer : ∀ L ≥ 1, ∀ k ∈ torusBox d, 2/L ≤ frequencyNorm k → χ L k = 1

def ratio (N F : Site d → ℝ) (k : Frequency d) := fourier N k / fourier F k

def clipped (N F : Site d → ℝ) (b : Cutoff d) (L : ℝ) (k : Frequency d) :=
  (b.χ L k : ℂ) * (truncated N L k / truncated F L k)

/-- D03, lines 341–346. Combined L¹ error, proved in
TailError.approximation for s ≤ d−2. No decay conclusion about T is included. -/
def Approx (N F : Site d → ℝ) (s : ℝ) (b : Cutoff d) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
    (∫ k, ‖ratio N F k - clipped N F b L k‖ ∂torusMeasure d) ≤ A * L ^ (-s)

/-- D06 and D08, lines 357–364 and 379–388. Outstanding quotient-rule
and high-term estimate. The actual mth derivative has the low majorant
plus an integrable high part. The upper bound on the low integral is D09. -/
def Top (N F : Site d → ℝ) (s : ℝ) (b : Cutoff d) : Prop :=
  let m := ⌈s⌉₊
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop, ∀ i : Fin d,
    ∃ (U : ℕ → Frequency d → ℂ) (R : Frequency d → ℝ),
      U 0 = clipped N F b L ∧
      (∀ j < m, PeriodicStep i (U j) (U (j+1))) ∧
      Integrable R (torusMeasure d) ∧
      (∫ k, R k ∂torusMeasure d) ≤ B * L ^ ((m:ℝ)-s) ∧
      ∀ᵐ k ∂torusMeasure d, ‖U m k‖ ≤ B * low m L k + R k

/-- D03 and D08, lines 341–346 and 379–388. A common cutoff for
both analytic estimates. The dimension and the moment hypotheses
are supplied by the caller. -/
def InteriorEstimates (N F : Site d → ℝ) (s : ℝ) : Prop :=
  ∃ b : Cutoff d, Approx N F s b ∧ Top N F s b

/-- D08–D10, lines 379–389. Integrate the low majorant and the high
remainder, using D09 at the actual ceiling. -/
theorem top_cost (hd : 7 ≤ d) (hs : 9/2 ≤ s) (hsd : s < (d:ℝ)-2)
    {b : Cutoff d} (ht : Top N F s b) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop, ∀ i : Fin d,
      ∃ U : ℕ → Frequency d → ℂ, U 0 = clipped N F b L ∧
        (∀ j < ⌈s⌉₊, PeriodicStep i (U j) (U (j+1))) ∧
        (∫ k, ‖U ⌈s⌉₊ k‖ ∂torusMeasure d) ≤ A * L ^ ((⌈s⌉₊:ℝ)-s) := by
  obtain ⟨B,hB,h⟩ := ht
  obtain ⟨C,hC,hc⟩ := low_cost (by omega : 2 ≤ d) hsd rfl
  refine ⟨B*C+B,by positivity,?_⟩
  filter_upwards [h,hc] with L hL hL'
  intro i
  obtain ⟨U,R,hU,hD,hR,hb,he⟩ := hL i
  refine ⟨U,hU,hD,?_⟩
  have hm : 0 < ⌈s⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hu : Continuous (U ⌈s⌉₊) := by
    simpa only [Nat.sub_add_cancel hm] using (hD (⌈s⌉₊-1) (by omega)).next
  apply (integral_mono_ae (Torus.integrable_continuous hu.norm)
    ((hL'.1.const_mul B).add hR) he).trans
  simp only [Pi.add_apply]
  rw [integral_add (hL'.1.const_mul B) hR,integral_const_mul,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hL'.2 hB) hb

end C710.Deconvolution
