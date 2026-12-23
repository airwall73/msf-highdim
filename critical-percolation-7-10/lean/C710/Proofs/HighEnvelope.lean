module

public import C710.Proofs.RadialCost

@[expose] public section


/-! Uniform absorption at every order through the ceiling, including
the exceptional high factor when s is nonintegral. -/
noncomputable section
namespace C710.Deconvolution.Jet

open Finset

variable {H : ℕ → ℝ} {n m : ℕ} {C B x y r : ℝ}
variable {d h : ℕ} {s L W : ℝ} {j : Fin h → ℕ}

/-- D04–D08, lines 348–387. H contains the radial factors in D06.
W dominates the qth powers after removing the L cost of the top order. -/
structure Charge (d : ℕ) (s L r W : ℝ) (H : ℕ → ℝ) : Prop where
  one : 1 ≤ W
  radial : r ^ (-((d:ℝ)-1/8)) ≤ W
  nonneg : ∀ j, 0 ≤ H j
  ordinary : ∀ j : ℕ, 3 ≤ j → (j:ℝ) ≤ s → H j ≤ r ^ ((j:ℝ)-2) * W ^ cost s j
  last : s < ⌈s⌉₊ → H ⌈s⌉₊ ≤
    r ^ ((⌈s⌉₊:ℝ)-2) * W ^ (2/5:ℝ) * L ^ ((⌈s⌉₊:ℝ)-s)

/-- D08, lines 381–385. Any nonempty product of ordinary high factors
is absorbed by the common charge, also on the transition annulus. -/
theorem ordinary_product (hd : 7 ≤ d) (hh : 1 ≤ h) (hs : 9/2 ≤ s) (hsd : s ≤ (d:ℝ)-2)
    (hr : 0 < r) (hL : 1 ≤ L) (hk : 1/L ≤ r) (hc : Charge d s L r W H)
    (hj : ∀ i, 3 ≤ j i ∧ (j i : ℝ) ≤ s) (ho : ∑ i, j i ≤ ⌈s⌉₊) :
    (∏ i, H (j i)) ≤ r ^ (⌈s⌉₊+2) * (L ^ ((⌈s⌉₊:ℝ)-s) * W) := by
  have hsum : ∑ i, ((j i : ℝ)-2) ≤ s+2 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hb : (∑ i, (j i:ℝ)) ≤ ⌈s⌉₊ := by exact_mod_cast ho
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s by linarith),Nat.cast_nonneg (α := ℝ) h]
  have ht := (exponent_budget hh hs hj ho).2
  refine (radial_product hr hc.one hc.nonneg (fun i =>
    hc.ordinary _ (hj i).1 (hj i).2)).trans ?_
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (radial_shift s hr hL hk)
    (zero_le_one.trans hc.one))
  exact absorb hr hc.one hc.radial (by linarith) hsum
    (by linarith [margin hd hh hs hsd hj ho])

/-- D08, lines 386–387. If the high order exceeds s then it uses the
whole differentiation budget, and the residual power is exactly 4. -/
theorem high_product (hd : 7 ≤ d) (hh : 1 ≤ h) (hs : 9/2 ≤ s) (hsd : s ≤ (d:ℝ)-2)
    (hr : 0 < r) (hL : 1 ≤ L) (hk : 1/L ≤ r) (hc : Charge d s L r W H)
    (hj : ∀ i, 3 ≤ j i) (ho : ∑ i, j i ≤ ⌈s⌉₊) :
    (∏ i, H (j i)) ≤ r ^ (⌈s⌉₊+2) * (L ^ ((⌈s⌉₊:ℝ)-s) * W) := by
  by_cases he : ∀ i, (j i:ℝ) ≤ s
  · exact ordinary_product hd hh hs hsd hr hL hk hc (fun i => ⟨hj i,he i⟩) ho
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hi' := Nat.ceil_le.mpr hi.le
  have ht : j i = ⌈s⌉₊ :=
    le_antisymm ((single_le_sum (f := j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ho) hi'
  have hzero : ∀ k ∈ univ, k ≠ i → H (j k) = 1 := by
    intro k _ hki
    rw [← add_sum_erase _ j (mem_univ i)] at ho
    have hl := single_le_sum (f := j) (s := univ.erase i) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hki,mem_univ k⟩)
    have h3 := hj k
    omega
  rw [prod_eq_single i hzero (by simp), ht]
  rw [ht] at hi
  have hd' : (7:ℝ) ≤ d := by exact_mod_cast hd
  refine (hc.last hi).trans ?_
  rw [mul_comm (L ^ _),← mul_assoc,← Real.rpow_natCast]
  push_cast
  exact mul_le_mul_of_nonneg_right
    (absorb hr hc.one hc.radial (by norm_num) (by linarith) (by linarith)) (by positivity)

/-- D08, lines 379–388. Integrate the purely low piece separately.
All the remaining terms share the same L^(m−s) charge. -/
theorem estimate (hd : 7 ≤ d) (hs : 9/2 ≤ s) (hsd : s ≤ (d:ℝ)-2)
    (hr : 0 < r) (hL : 1 ≤ L) (hk : 1/L ≤ r) (hc : Charge d s L r W H)
    (hC : 0 ≤ C) (ht : Term H ⌈s⌉₊ C (r^(⌈s⌉₊+2) * x)) :
    x ≤ C * (r^(⌈s⌉₊+2))⁻¹ + C * L ^ ((⌈s⌉₊:ℝ)-s) * W := by
  obtain ⟨h,j,hj,ho,ht⟩ := ht
  have hp : 0 < r^(⌈s⌉₊+2) := by positivity
  have hw := hc.one
  cases h with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one] at ht
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    exact ht
  | succ h =>
    refine le_add_of_nonneg_of_le (by positivity) ?_
    apply le_of_mul_le_mul_left _ hp
    exact ht.trans ((mul_le_mul_of_nonneg_left
      (high_product hd (Nat.succ_pos h) hs hsd hr hL hk hc hj ho) hC).trans
      (le_of_eq (by ring)))

end C710.Deconvolution.Jet
