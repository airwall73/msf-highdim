module

public import C710.Statements
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Exponent bookkeeping and the conditional endpoint of §2.4. -/

noncomputable section
namespace C710.Deconvolution

open Asymptotics

/-- Lines 348–353 and 364–365. Sum of the reciprocal Hölder exponents for the
high derivative orders, with φ = 9/4. -/
def reciprocalSum {h : ℕ} (j : Fin h → ℕ) (s : ℝ) : ℝ :=
  ∑ i, (2 / 5 : ℝ) * ((j i : ℝ) - 9 / 4) / (s - 9 / 4)

theorem sum_eq {h : ℕ} (j : Fin h → ℕ) (s : ℝ) :
    reciprocalSum j s = 2 / 5 * (∑ i, ((j i : ℝ) - 9 / 4)) / (s - 9 / 4) := by
  rw [reciprocalSum, Finset.mul_sum, Finset.sum_div]

/-- D07, lines 364–375. The high derivative orders spend at most s − φ, so
their reciprocal Hölder exponents sum to at most 2/5. -/
theorem exponent_budget {h : ℕ} {j : Fin h → ℕ} {s : ℝ} (hh : 1 ≤ h)
    (hs : 9 / 2 ≤ s) (hj : ∀ i, 3 ≤ j i ∧ (j i : ℝ) ≤ s)
    (ho : ∑ i, j i ≤ ⌈s⌉₊) :
    (∑ i, ((j i : ℝ) - 9 / 4)) ≤ s - 9 / 4 ∧ reciprocalSum j s ≤ 2 / 5 := by
  have hu : (∑ i, ((j i : ℝ) - 9 / 4)) ≤ s - 9 / 4 := by
    rcases hh.eq_or_lt with he | ht
    · subst h
      simpa using (hj 0).2
    have h2 : (2 : ℝ) ≤ h := by exact_mod_cast (show 2 ≤ h from ht)
    have hsum : (∑ i, (j i : ℝ)) ≤ ⌈s⌉₊ := by exact_mod_cast ho
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s by linarith)]
  refine ⟨hu, ?_⟩
  rw [sum_eq, div_le_iff₀ (show 0 < s - 9 / 4 by linarith)]
  linarith

/-- Equation (10), lines 357–377. The residual power w and Hölder cost t
satisfy w + d t < d + k₀ − s, also at s = d − 2. -/
theorem strict {d h k₀ : ℕ} {j : Fin h → ℕ} {s : ℝ} (hd : 7 ≤ d) (hh : 1 ≤ h)
    (hs : 9 / 2 ≤ s) (hsd : s ≤ (d : ℝ) - 2)
    (hj : ∀ i, 3 ≤ j i ∧ (j i : ℝ) ≤ s) (ho : ∑ i, j i ≤ k₀) (hk : k₀ ≤ ⌈s⌉₊) :
    2 + (k₀ : ℝ) - (∑ i, ((j i : ℝ) - 2)) + d * reciprocalSum j s <
      (d : ℝ) + k₀ - s := by
  have ht := (exponent_budget hh hs hj (ho.trans hk)).2
  have h0 : 0 ≤ reciprocalSum j s := by
    apply Finset.sum_nonneg
    intro i _
    have hi : (3 : ℝ) ≤ j i := by exact_mod_cast (hj i).1
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hs' : 0 < s - 9 / 4 := by linarith
  have he : (∑ i, ((j i : ℝ) - 2)) =
      5 / 2 * (s - 9 / 4) * reciprocalSum j s + h / 4 := by
    rw [sum_eq, ← mul_div_assoc, eq_comm, ← eq_sub_iff_add_eq, div_eq_iff hs'.ne']
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  rw [he]
  rcases le_total (d : ℝ) (5 / 2 * (s - 9 / 4)) with hneg | hpos
  · linarith [mul_le_mul_of_nonneg_right hneg h0]
  · linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hpos)]

/-- D16, lines 328–332 and 406–410. The additive error for the difference
and the asymptotic for the inverse of u₀ give equivalence when N̂(0) ≠ 0. -/
theorem endpoint {d : ℕ} {T N G : Site d → ℝ} {c₀ : ℝ} (hd : 7 ≤ d)
    (hc : 0 < c₀) (hN : (fourier N 0).re ≠ 0)
    (hD14 : IsLittleO (atInfinity d) (fun x => T x - (fourier N 0).re * G x)
      (fun x => euclidean x ^ (2 - (d : ℝ))))
    (hD15 : IsLittleO (atInfinity d)
      (fun x => G x - Real.Gamma ((d : ℝ) / 2 - 1) /
        (4 * Real.pi ^ ((d : ℝ) / 2) * c₀) * euclidean x ^ (2 - (d : ℝ)))
      (fun x => euclidean x ^ (2 - (d : ℝ)))) :
    IsEquivalent (atInfinity d) T
      (fun x => gaussianAmplitude N c₀ * euclidean x ^ (2 - (d : ℝ))) := by
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hΓ := Real.Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 - 1 by linarith)
  have ha : gaussianAmplitude N c₀ ≠ 0 :=
    mul_ne_zero (div_ne_zero hΓ.ne' (by positivity)) (div_ne_zero hN hc.ne')
  apply IsLittleO.const_mul_right ha
  refine (hD14.add (hD15.const_mul_left (fourier N 0).re)).congr_left ?_
  intro x
  simp only [Pi.sub_apply, gaussianAmplitude, div_eq_mul_inv, mul_inv]
  ring

end C710.Deconvolution
