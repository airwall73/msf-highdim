module

public import C710.Proofs.Tails

@[expose] public section


/-! Summation of the shell estimates in §2.1. -/

noncomputable section
namespace C710.Tails

open MeasureTheory

variable {d : ℕ} {T : Site d → ℝ} {C : ℝ}

/-- Lines 155–162. A strictly negative exponent in a bound on each
dyadic shell suffices for summability. The central ball is finite. -/
theorem summable_shells {f : Site d → ℝ} {e A : ℝ} (hf : ∀ x, 0 ≤ f x)
    (he : e < 0) (ha : 0 ≤ A) (hs : ShellBound f 1 e A) : Summable f := by
  classical
  let L := fun n : ℕ => (8 : ℝ) * 2 ^ n
  let B := (isCompact_closedBall (0 : Site d) 8).finite_of_discrete
  let g := fun n : ℕ => A * L n ^ e
  have hg : Summable g := by
    have hw := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2 ^ e)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he)
    apply (hw.mul_left (A * 8 ^ e)).congr
    intro n
    have hr : ((2 : ℝ) ^ e) ^ n = ((2 : ℝ) ^ n) ^ e := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm e, Real.rpow_natCast_mul (by norm_num)]
    simp only [g, L, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity : (0 : ℝ) ≤ 2 ^ n),
      hr, mul_assoc]
  have hex (x : Site d) : ∃ n : ℕ, 8 ≤ ‖x‖ → L n ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L n := by
    by_cases h : 8 ≤ ‖x‖
    · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (show 1 ≤ ‖x‖ / 8 by linarith)
        (by norm_num : (1 : ℝ) < 2)
      rw [pow_succ] at h2
      exact ⟨n, fun _ => by unfold L; constructor <;> linarith⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  choose idx hi using hex
  apply summable_of_sum_le (c := (∑ x ∈ B.toFinset, f x) + ∑' n, g n) hf
  intro s
  let I := s.image idx
  let A' := fun (n : ℕ) (x : Site d) => L n ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L n
  calc
    _ ≤ ∑ x ∈ s, ((if x ∈ B.toFinset then f x else 0) +
        ∑ n ∈ I, if A' n x then f x else 0) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have h0 (i : ℕ) (_ : i ∈ I) : 0 ≤ if A' i x then f x else 0 := by
        split <;> simp [hf x]
      by_cases hb : x ∈ B.toFinset
      · rw [ite_eq_left hb]
        exact le_add_of_nonneg_right (Finset.sum_nonneg h0)
      · have hu : 8 ≤ ‖x‖ := le_of_not_ge fun h =>
          hb (B.mem_toFinset.mpr (by simpa [Metric.mem_closedBall] using h))
        have ht := Finset.single_le_sum h0 (Finset.mem_image_of_mem idx hx)
        rw [ite_eq_left (show A' (idx x) x from hi x hu)] at ht
        rw [ite_eq_right hb, zero_add]
        exact ht
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_comm]
      apply add_le_add
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ _ _ => hf _)
      refine le_trans ?_ (hg.sum_le_tsum I fun n _ => by unfold g L; positivity)
      apply Finset.sum_le_sum
      intro n _
      have hl : 8 ≤ L n := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
      have ht := hs (L n) hl (s.filter (A' n)) fun _ hx => (Finset.mem_filter.mp hx).2
      simpa only [Real.rpow_one, Finset.sum_filter, g] using ht

/-- Lines 155–162. Weight b adds bq to the exponent of a q-power shell sum. -/
theorem weighted_sum {b q e A : ℝ} (ht : ∀ x, 0 ≤ T x) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (ha : 0 ≤ A) (hs : ShellBound T q e A) (he : b * q + e < 0) :
    Summable (fun x => (bracket x ^ b * T x) ^ q) := by
  have hr (x : Site d) : 0 ≤ bracket x := by unfold bracket; positivity
  apply summable_shells (A := 3 ^ (b * q) * A)
    (fun x => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hr x) _) (ht x)) _) he (by positivity)
  intro L hL s hmem
  have hl : 0 < L := by linarith
  simp only [Real.rpow_one]
  calc
    _ ≤ ∑ x ∈ s, (3 * L) ^ (b * q) * T x ^ q := by
      apply Finset.sum_le_sum
      intro x hx
      have hm : bracket x ≤ 3 * L := by unfold bracket; linarith [(hmem x hx).2]
      rw [Real.mul_rpow (Real.rpow_nonneg (hr x) b) (ht x), ← Real.rpow_mul (hr x)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hr x) hm (mul_nonneg hb hq))
        (Real.rpow_nonneg (ht x) _)
    _ ≤ (3 * L) ^ (b * q) * (A * L ^ e) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs L hL s hmem) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hl.le, Real.rpow_add hl]; ring

/-- Equation (5), lines 159–162. The four specified weighted counting norms. -/
def FourNorms (T : Site d → ℝ) : Prop :=
  Summable (fun x => T x ^ (100 / 71 : ℝ)) ∧
    Summable (fun x => (bracket x ^ (1 / 2 : ℝ) * T x) ^ (100 / 64 : ℝ)) ∧
    Summable (fun x => (bracket x ^ (1 / 4 : ℝ) * T x) ^ (100 / 67 : ℝ)) ∧
    Summable (fun x => (bracket x ^ (2 : ℝ) * T x) ^ (100 / 39 : ℝ))

/-- NORMS, lines 155–162. All four exponents have strictly summable tails. -/
theorem four_norms (h : Bounds T C) : FourNorms T := by
  have hc := h.const
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact summable_shells (fun x => Real.rpow_nonneg (h.nonneg x) _)
      (show 7 - 5 * (100 / 71 : ℝ) < 0 by norm_num)
      (show 0 ≤ 5 * C by positivity) (by
        intro L hL s hs
        simpa using shell_low h (by norm_num : (1 : ℝ) ≤ 100 / 71) (by norm_num) L hL s hs)
  · exact weighted_sum h.nonneg (by norm_num) (by norm_num) (by positivity)
      (shell_low h (by norm_num) (by norm_num)) (by norm_num)
  · exact weighted_sum h.nonneg (by norm_num) (by norm_num) (by positivity)
      (shell_low h (by norm_num) (by norm_num)) (by norm_num)
  · exact weighted_sum h.nonneg (by norm_num) (by norm_num) (by positivity)
      (shell_high h (by norm_num)) (by norm_num)

end C710.Tails
