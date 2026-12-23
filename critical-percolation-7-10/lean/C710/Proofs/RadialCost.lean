module

public import C710.Proofs.ScaledRule
public import C710.Proofs.LowTerms

@[expose] public section


/-! Radial and Fourier powers for the integrated high terms. -/
noncomputable section
namespace C710.Deconvolution.Jet

open Finset

variable {H : ℕ → ℝ} {n m : ℕ} {C B x y r : ℝ}
variable {d h : ℕ} {s L W : ℝ} {j : Fin h → ℕ}

/-- D07 and D08, lines 364–387. Keep an explicit 1/8 margin in
the radial dimension. This pays for a common integrable majorant. -/
theorem margin (hd : 7 ≤ d) (hh : 1 ≤ h) (hs : 9/2 ≤ s) (hsd : s ≤ (d:ℝ)-2)
    (hj : ∀ i, 3 ≤ j i ∧ (j i : ℝ) ≤ s) (ho : ∑ i, j i ≤ ⌈s⌉₊) :
    2 + s - (∑ i, ((j i : ℝ)-2)) ≤ ((d:ℝ)-1/8) * (1-reciprocalSum j s) := by
  have ht := (exponent_budget hh hs hj ho).2
  have h0 : 0 ≤ reciprocalSum j s :=
    sum_nonneg fun i _ => (cost_bounds (hj i).1 (hj i).2).1.le
  have hs' : 0 < s - 9 / 4 := by linarith
  have he : (∑ i, ((j i : ℝ) - 2)) =
      5 / 2 * (s - 9 / 4) * reciprocalSum j s + h / 4 := by
    rw [reciprocalSum, ← sum_div, ← mul_sum, ← mul_div_assoc, eq_comm,
      ← eq_sub_iff_add_eq, div_eq_iff hs'.ne']
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  rw [he]
  rcases le_total ((d:ℝ)-1/8) (5/2 * (s-9/4)) with hn|hp
  · linarith [mul_le_mul_of_nonneg_right hn h0]
  · linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp)]

/-- D08, lines 381–386. Pointwise Hölder absorption. If W covers the
power r^(-d+1/8) and all qth powers, the product costs at most W. -/
theorem absorb {β z t a : ℝ} (hr : 0 < r) (hW : 1 ≤ W) (hw : r ^ (-a) ≤ W)
    (ht : t ≤ 1) (hb : β ≤ z) (hs : z-β ≤ a * (1-t)) :
    r ^ β * W ^ t ≤ r ^ z * W := by
  have hw' := zero_lt_one.trans_le hW
  have h : r ^ (β-z) ≤ W ^ (1-t) := by
    rcases le_total r 1 with h|h
    · apply le_trans _ (Real.rpow_le_rpow (by positivity) hw (sub_nonneg.mpr ht))
      rw [← Real.rpow_mul hr.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr h (by linarith)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans
        (Real.one_le_rpow hW (sub_nonneg.mpr ht))
  rw [Real.rpow_sub hr, Real.rpow_sub hw', Real.rpow_one] at h
  rw [mul_comm (r^z)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp h

theorem radial_shift (s : ℝ) (hr : 0 < r) (hL : 1 ≤ L) (hk : 1/L ≤ r) :
    r ^ (s+2) ≤ r ^ (⌈s⌉₊+2) * L ^ ((⌈s⌉₊:ℝ)-s) := by
  have hL' := zero_lt_one.trans_le hL
  have h := Real.one_le_rpow ((div_le_iff₀ hL').mp hk) (sub_nonneg.mpr (Nat.le_ceil s))
  rw [Real.mul_rpow hr.le hL'.le] at h
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ r ^ (s+2)) h).trans
  rw [← mul_assoc,← Real.rpow_add hr,← Real.rpow_natCast]
  push_cast
  exact le_of_eq (by ring_nf)

/-- D06, lines 359–364. The radial factors give exactly the saving
Σ(jᵢ−2), with no dependence on the number of low derivatives. -/
theorem radial_product (hr : 0 < r) (hW : 1 ≤ W) (hH : ∀ j, 0 ≤ H j)
    (ha : ∀ i, H (j i) ≤ r ^ ((j i:ℝ)-2) * W ^ cost s (j i)) :
    (∏ i, H (j i)) ≤ r ^ (∑ i, ((j i:ℝ)-2)) * W ^ reciprocalSum j s := by
  rw [Real.rpow_sum_of_pos hr, reciprocalSum,Real.rpow_sum_of_pos (zero_lt_one.trans_le hW),
    ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => hH _) fun i _ => ha i

end C710.Deconvolution.Jet
