module

public import C710.Proofs.ChargeSum
public import C710.Proofs.CriterionCut

@[expose] public section


/-! Applying the order estimates to the numerator and denominator. -/

noncomputable section
namespace C710.Deconvolution.Jet

open MeasureTheory Filter Lace Criterion

variable {d j : ℕ} {s L B : ℝ} {N F f : Site d → ℝ} {i : Fin d}
  {k : Frequency d} {w : Frequency d → ℝ}

def line (i : Fin d) (k : Frequency d) (v : Frequency d → ℂ) (t : ℝ) :=
  v (k + Pi.single i t)

def size (L : ℝ) (i : Fin d) (k : Frequency d) (j : ℕ) (f : Site d → ℝ) :=
  ‖series (box d L) (multiplier i j f) k‖

def factors (N F : Site d → ℝ) (L : ℝ) (i : Fin d) (k : Frequency d) (j : ℕ) :=
  frequencyNorm k ^ ((j:ℝ)-2) * max (size L i k j N) (size L i k j F)

theorem size_eq (f : Site d → ℝ) (L : ℝ) (i : Fin d) (k : Frequency d) (j : ℕ) :
    ‖iteratedDeriv j (line i k (truncated f L)) 0‖ = size L i k j f := by
  unfold line truncated
  rw [series_derivative]
  simp [size]

theorem Covers.ordinary (hn : Covers s f L i w) (hj : 3 ≤ j) (hs : (j:ℝ) ≤ s)
    (k : Frequency d) :
    size L i k j f ≤ w k ^ cost s j := by
  have he : j ≤ ⌈s⌉₊ := by exact_mod_cast hs.trans (Nat.le_ceil s)
  have h := hn j hj he k
  simp only [energy,density,hs,↓reduceIte,exponent] at h
  have hc := (cost_bounds hj hs).1
  have hh := Real.rpow_le_rpow (by positivity) h hc.le
  rw [Real.rpow_inv_rpow (norm_nonneg _) hc.ne'] at hh
  exact hh

theorem Covers.last (hs : 9/2 ≤ s) (hL : 1 ≤ L) (hn : Covers s f L i w)
    (hj : s < ⌈s⌉₊) (k : Frequency d) :
    size L i k ⌈s⌉₊ f ≤ w k ^ (2/5:ℝ) * L ^ ((⌈s⌉₊:ℝ)-s) := by
  have he : 3 ≤ ⌈s⌉₊ := by
    have hh : (3:ℝ) ≤ ⌈s⌉₊ := by linarith
    exact_mod_cast hh
  have h := hn _ he le_rfl k
  simp only [energy,density,not_le.mpr hj,↓reduceIte] at h
  have hh := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 2/5)
  rw [← Real.rpow_mul (by positivity),show (5/2:ℝ)*(2/5) = 1 by norm_num,Real.rpow_one] at hh
  exact (div_le_iff₀ (by positivity)).mp hh

/-- D06 and D08, lines 357–364 and 381–387. Charge each high
factor to the larger of the two multiplier derivatives at this frequency. -/
theorem charge (hs : 9/2 ≤ s) (hL : 1 ≤ L) (hw : ∀ k, base k ≤ w k)
    (hn : Covers s N L i w) (hf : Covers s F L i w) (k : Frequency d) :
    Charge d s L (frequencyNorm k) (w k) (factors N F L i k) := by
  have hr : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
  refine ⟨(le_add_of_nonneg_right (Real.rpow_nonneg hr _)).trans (hw k),
    (le_add_of_nonneg_left zero_le_one).trans (hw k),
    fun j => by unfold factors size; positivity,?_,?_⟩
  · intro j hj hjs
    exact mul_le_mul_of_nonneg_left
      (max_le (hn.ordinary hj hjs k) (hf.ordinary hj hjs k)) (by positivity)
  · intro hj
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le (hn.last hs hL hj k) (hf.last hs hL hj k))
      (by positivity)

end C710.Deconvolution.Jet
