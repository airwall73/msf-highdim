module

public import C710.Proofs.Norms
public import C710.Proofs.Symbol

@[expose] public section


/-! Uniform estimates for the two types of line in §2.1. -/

noncomputable section
namespace C710.Tails

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {T : Site d → ℝ}

theorem sum_power {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have he : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  refine (Real.rpow_le_rpow (add_nonneg hx hy) he hq).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

theorem shifted_weight (x y : Site d) : bracket x ≤ bracket y * bracket (x - y) := by
  have he := norm_add_le (x - y) y
  rw [sub_add_cancel] at he
  unfold bracket
  linarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x - y))]

/-- T10, lines 163–164. Adding any fixed finite set of shifts preserves
each of the weighted power sums of (5). -/
theorem shifts {b q : ℝ} (ht : ∀ x, 0 ≤ T x) (hb : 0 ≤ b) (hq : 0 < q)
    (hs : Summable (fun x => (bracket x ^ b * T x) ^ q)) (s : Finset (Site d)) :
    Summable (fun x => (bracket x ^ b * (T x + ∑ y ∈ s, T (x - y))) ^ q) := by
  have hr (x : Site d) : 0 ≤ bracket x := by unfold bracket; positivity
  have hy (y : Site d) : Summable (fun x => (bracket x ^ b * T (x - y)) ^ q) := by
    have h := (Equiv.subRight y).summable_iff.mpr hs
    refine (h.mul_left ((bracket y ^ b) ^ q)).of_nonneg_of_le
      (fun x => Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hr x) _) (ht _)) _) ?_
    intro x
    change _ ≤ (bracket y ^ b) ^ q * (bracket (x - y) ^ b * T (x - y)) ^ q
    rw [← Real.mul_rpow (Real.rpow_nonneg (hr y) b)
      (mul_nonneg (Real.rpow_nonneg (hr _) _) (ht _)), ← mul_assoc,
      ← Real.mul_rpow (hr y) (hr (x - y))]
    exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hr _) _) (ht _))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hr _) (shifted_weight x y) hb)
        (ht _)) hq.le
  induction s using Finset.induction_on with
  | empty => simpa using hs
  | @insert y s hys ih =>
    refine ((hy y |>.add ih).mul_left (2 ^ q)).of_nonneg_of_le ?_ ?_
    · intro x
      exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hr _) _)
        (add_nonneg (ht _) (Finset.sum_nonneg fun _ _ => ht _))) _
    intro x
    rw [Finset.sum_insert hys, add_left_comm (T x), mul_add]
    exact sum_power (mul_nonneg (Real.rpow_nonneg (hr _) _) (ht _))
      (mul_nonneg (Real.rpow_nonneg (hr _) _)
        (add_nonneg (ht _) (Finset.sum_nonneg fun _ _ => ht _))) hq.le

/-- T10, lines 163–164. One nonnegative function in all four weighted spaces
dominates every subcritical line and its smearing, even at p_c. -/
theorem uniform_lines (hf : S.Finite) (h : FourNorms (tau S (pc S))) :
    ∃ g : Site d → ℝ, (∀ x, 0 ≤ g x) ∧ FourNorms g ∧ ∀ p ≤ pc S, ∀ x,
      tau S p x ≤ g x ∧ smeared S p x ≤ ENNReal.ofReal (g x) := by
  let T := tau S (pc S)
  let g := fun x => T x + ∑ y ∈ hf.toFinset, T (x - y)
  have ht (x) : 0 ≤ T x := measureReal_nonneg
  have hsum (x) : 0 ≤ ∑ y ∈ hf.toFinset, T (x - y) := Finset.sum_nonneg fun _ _ => ht _
  refine ⟨g, fun x => add_nonneg (ht x) (hsum x), ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, shifts ht (by norm_num) (by norm_num) h2 hf.toFinset,
      shifts ht (by norm_num) (by norm_num) h3 hf.toFinset,
      shifts ht (by norm_num) (by norm_num) h4 hf.toFinset⟩
    have h0 : Summable (fun x => (bracket x ^ (0 : ℝ) * T x) ^ (100 / 71 : ℝ)) := by
      simpa [T] using h1
    simpa [g] using shifts ht (by norm_num) (by norm_num) h0 hf.toFinset
  intro p hp x
  refine ⟨(Coupling.tau_mono S hp x).trans (le_add_of_nonneg_right (hsum x)), ?_⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (ht x)))
  rw [smeared, conv, ← ENNReal.tsum_mul_left, tsum_eq_sum (s := hf.toFinset),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => ht _)]
  · apply Finset.sum_le_sum
    intro y hy
    have hm := hf.mem_toFinset.mp hy
    have hd := Symbol.card_pos hf ⟨y, hm⟩
    have hz : z S p * (degree S : ℝ)⁻¹ = p := by unfold z; field_simp
    have hz' : 0 ≤ z S p := mul_nonneg hd.le p.property.1
    rw [positiveStep, stepKernel, Set.indicator_of_mem hm, ← mul_assoc,
      ← ENNReal.ofReal_mul hz', hz]
    have h1 : ENNReal.ofReal (p : ℝ) ≤ 1 := ENNReal.ofReal_le_one.mpr p.property.2
    exact (mul_le_of_le_one_left' h1).trans (Diagrams.tau_mono hp _)
  · intro y hy
    have hm : y ∉ S := fun hs => hy (hf.mem_toFinset.mpr hs)
    simp [positiveStep, stepKernel, hm]

end C710.Tails
