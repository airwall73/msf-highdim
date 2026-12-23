module

public import C710.Proofs.LaceSeries
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


/-! Moving the norm inside positive diagram sums and summing signed orders. -/

noncomputable section
namespace C710.Lace

open Finset

variable {d : ℕ} {f : Site d → ℝ} {b C : ℝ} {dual : Bool}

/-- L11, lines 220–226. Finite test of the weighted ℓ¹ norm (false)
or a nonnegative, normalized ℓ^(5/2) test on the specified support (true). -/
def Test (dual : Bool) (s : Finset (Site d)) (w : Site d → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧
    if dual then ∑ x ∈ s, w x ^ (5/2 : ℝ) = 1 else ∀ x, w x = 1

/-- L11, lines 220–226. The weight w is evaluated only on its finite
test set, equivalently it is extended by zero outside that set. -/
def Tested (dual : Bool) (f : Site d → ℝ) (b C : ℝ) : Prop :=
  ∀ s w, Test dual s w → ∑ x ∈ s, (bracket x ^ b * |f x|) * w x ≤ C

/-- L11, line 224. The constant test recovers the ℓ¹ bound. -/
theorem Tested.one (h : Tested false f b C) : Bound f b 1 C := by
  intro s
  simpa using h s (fun _ => 1) ⟨fun _ => zero_le_one, fun _ => rfl⟩

/-- L11, lines 224–226. Equality case in Hölder on each finite set,
including the zero-norm case. This recovers the full 5/3-power sum. -/
theorem Tested.fiveThirds (h : Tested true f b C) :
    Bound f b (5/3) (|C| ^ (5/3 : ℝ)) := by
  intro s
  let g := fun x => bracket x ^ b * |f x|
  have hg (x) : 0 ≤ g x := mul_nonneg (weight_nonneg _ _) (abs_nonneg _)
  let A := ∑ x ∈ s, g x ^ (5/3 : ℝ)
  change A ≤ _
  by_cases ha : A ≤ 0
  · exact ha.trans (by positivity)
  have hp := lt_of_not_ge ha
  let w := fun x => g x ^ (2/3 : ℝ) / A ^ (2/5 : ℝ)
  have hw : Test true s w := by
    refine ⟨fun x => div_nonneg (Real.rpow_nonneg (hg x) _) (by positivity), ?_⟩
    change ∑ x ∈ s, w x ^ (5/2 : ℝ) = 1
    have he (x) : w x ^ (5/2 : ℝ) = g x ^ (5/3 : ℝ) / A := by
      unfold w
      rw [Real.div_rpow (Real.rpow_nonneg (hg x) _) (by positivity),
        ← Real.rpow_mul (hg x), ← Real.rpow_mul hp.le]
      norm_num
    simp_rw [he, ← sum_div]
    exact div_self hp.ne'
  have he (x) : g x * w x = g x ^ (5/3 : ℝ) / A ^ (2/5 : ℝ) := by
    unfold w
    rw [← mul_div_assoc, ← Real.rpow_one_add' (hg x) (by norm_num : (1 : ℝ)+2/3 ≠ 0)]
    norm_num
  have hb : A ^ (3/5 : ℝ) ≤ |C| := by
    have ht : ∑ x ∈ s, g x * w x ≤ C := h s w hw
    simp_rw [he, ← sum_div] at ht
    rw [show (3/5 : ℝ) = 1-2/5 by norm_num, Real.rpow_sub hp, Real.rpow_one]
    exact ht.trans (le_abs_self _)
  have ht := Real.rpow_le_rpow (by positivity) hb (show (0 : ℝ) ≤ 5/3 by norm_num)
  rw [← Real.rpow_mul hp.le, show (3/5 : ℝ) * (5/3) = 1 by norm_num, Real.rpow_one] at ht
  exact ht

/-- L11, lines 220–226. A common positive ℓ¹ majorant bounds all
finite constant tests uniformly. -/
theorem tested_one {g : Site d → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hs : Summable (fun x => bracket x ^ b * g x)) (hf : ∀ x, |f x| ≤ g x) :
    Tested false f b (∑' x, bracket x ^ b * g x) := by
  intro s w hw
  have ht : ∀ x, w x = 1 := hw.2
  simp_rw [ht, mul_one]
  exact (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (weight_nonneg _ _))).trans
    (hs.sum_le_tsum s fun x _ => mul_nonneg (weight_nonneg _ _) (hg x))

/-- L11, lines 224–226. Hölder bounds all normalized tests by the
same ℓ^(5/3) majorant norm, uniformly in the support. -/
theorem tested_dual {g : Site d → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hs : Summable (fun x => (bracket x ^ b * g x) ^ (5/3 : ℝ))) (hf : ∀ x, |f x| ≤ g x) :
    Tested true f b ((∑' x, (bracket x ^ b * g x) ^ (5/3 : ℝ)) ^ (1/(5/3) : ℝ)) := by
  intro s w hw
  let G := fun x => bracket x ^ b * g x
  have hn (x) : 0 ≤ G x := mul_nonneg (weight_nonneg _ _) (hg _)
  have ht : ∑ x ∈ s, w x ^ (5/2 : ℝ) = 1 := hw.2
  have hp : Real.HolderConjugate (5/3) (5/2) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := Real.inner_le_Lp_mul_Lq s G w hp
  simp_rw [fun x => abs_of_nonneg (hn x), fun x => abs_of_nonneg (hw.1 x), ht,
    Real.one_rpow, mul_one] at hh
  refine le_trans (b := ∑ x ∈ s, G x * w x) ?_ (hh.trans ?_)
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hf x) (weight_nonneg _ _)) (hw.1 x)
  have hnn (x) : 0 ≤ G x ^ (5/3 : ℝ) := Real.rpow_nonneg (hn _) _
  exact Real.rpow_le_rpow (sum_nonneg fun x _ => hnn x)
    (hs.sum_le_tsum s fun x _ => hnn x) (by norm_num)

/-- L11, lines 220–226. Minkowski in test form for any countable
outer sum. In particular the indices may include both exposed pairs.
No cancellation or exchange of conditionally convergent sums is used. -/
theorem tested_series {ι : Type*} {a : ι → Site d → ℝ} {M : ι → ℝ}
    (ha : ∀ x, Summable fun i => a i x) (hs : Summable M)
    (ht : ∀ i, Tested dual (a i) b (M i)) :
    Tested dual (fun x => ∑' i, a i x) b (∑' i, M i) := by
  intro s w hw
  let G := fun x i => (bracket x ^ b * |a i x|) * w x
  have hg (x) : Summable (G x) := ((ha x).abs.mul_left _).mul_right _
  refine le_trans (b := ∑ x ∈ s, ∑' i, G x i) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    unfold G
    rw [tsum_mul_right, tsum_mul_left]
    have h := norm_tsum_le_tsum_norm (ha x).norm
    simp only [Real.norm_eq_abs] at h
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (weight_nonneg _ _)) (hw.1 x)
  rw [← Summable.tsum_finsetSum (f := G) (fun x _ => hg x)]
  exact (summable_sum (f := G) (fun x _ => hg x)).tsum_le_tsum
    (fun i => ht i s w hw) hs

end C710.Lace
