module

public import C710.Proofs.LadderTests
public import C710.Proofs.PiecePacking

@[expose] public section


/-! The capacities of the ordinary, marked and test factors in §2.2. -/

noncomputable section
namespace C710.Lace

open MeasureTheory Finset Packing.Piece
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {a C : ℝ}

/-- L13, lines 163–164 and 245–249. The two possible lines of a positive piece. -/
def line (S : Set (Site d)) (p : unitInterval) (smear : Bool) (x : Site d) : ℝ :=
  if smear then (smeared S p x).toReal else tau S p x

/-- L13, lines 163–164, 248–249. A smeared line is a finite sum of
shifts with factor p, so its real value loses no mass. -/
theorem smear_sum (hs : S.Finite) (p : unitInterval) (x : Site d) :
    smeared S p x = ENNReal.ofReal ((p : ℝ) * ∑ y ∈ hs.toFinset, tau S p (x-y)) := by
  rw [smeared,conv,← ENNReal.tsum_mul_left,tsum_eq_sum (s := hs.toFinset),mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg p.property.1
      (show 0 ≤ tau S p (x-y) from measureReal_nonneg))]
  · apply sum_congr rfl
    intro y hy
    have hm := hs.mem_toFinset.mp hy
    have hd := Symbol.card_pos hs ⟨y,hm⟩
    have hz : z S p * (degree S : ℝ)⁻¹ = p := by unfold z; field_simp
    rw [positiveStep,stepKernel,Set.indicator_of_mem hm,← mul_assoc,
      ← ENNReal.ofReal_mul (show 0 ≤ z S p from mul_nonneg hd.le p.property.1),hz,
      ENNReal.ofReal_mul p.property.1,positiveTau]
  · intro y hy
    have hn : y ∉ S := fun h => hy (hs.mem_toFinset.mpr h)
    simp [positiveStep,stepKernel,hn]

/-- L13, lines 163–164 and 248–249. Shift estimate for either sign of
the exponent in the pointwise envelope of (7). -/
theorem shift_power (x y : Site d) (a : ℝ) :
    bracket x ^ a ≤ bracket y ^ |a| * bracket (x-y) ^ a := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha, ← Real.mul_rpow (bracket_pos _).le (bracket_pos _).le]
    apply Real.rpow_le_rpow (bracket_pos _).le _ ha
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    unfold bracket
    linarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x-y))]
  rw [abs_of_nonpos ha,Real.rpow_neg (bracket_pos _).le,← div_eq_inv_mul,
    le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos _) _),
    ← Real.mul_rpow (bracket_pos _).le (bracket_pos _).le]
  apply Real.rpow_le_rpow_of_nonpos (bracket_pos _)
  · unfold bracket
    linarith [norm_sub_le x y,mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  exact ha

/-- L13, lines 248–249. Capacity 0 for the first mark in (7), with
one bound for all ordinary and smeared subcritical lines. -/
theorem first_sup (hs : S.Finite) (ha : Decay (tau S (pc S)) a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p ≤ pc S, ∀ b x, bracket x ^ a * |line S p b x| ≤ A := by
  obtain ⟨C,hC,h⟩ := ha
  let B := ∑ y ∈ hs.toFinset, bracket y ^ |a| * C
  have hB : 0 ≤ B := sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _ _) hC
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  intro p hp b x
  have hb (u) : bracket u ^ a * tau S p u ≤ C :=
    (mul_le_mul_of_nonneg_left ((Coupling.tau_mono S hp u).trans (le_abs_self _))
      (weight_nonneg _ _)).trans (h u)
  cases b
  · simpa [line,abs_of_nonneg (show 0 ≤ tau S p x from measureReal_nonneg)] using
      (hb x).trans (le_add_of_nonneg_right hB)
  have hn : 0 ≤ ∑ y ∈ hs.toFinset, tau S p (x-y) := sum_nonneg fun _ _ => measureReal_nonneg
  have hh := mul_nonneg p.property.1 hn
  rw [line,ite_eq_left rfl,smear_sum hs,ENNReal.toReal_ofReal hh,abs_of_nonneg hh]
  refine le_trans ?_ (le_add_of_nonneg_left hC)
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hn p.property.2)
    (weight_nonneg a x)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  refine (mul_le_mul_of_nonneg_right (shift_power x y a)
    (show 0 ≤ tau S p (x-y) from measureReal_nonneg)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _) (weight_nonneg _ _)

/-- L13, lines 245–249. Capacity k>0 denotes the stated power sum.
At k=0 it denotes a uniform bound on values. -/
def Fits (k : ℕ) (f : Site d → ℝ) : Prop :=
  if k = 0 then ∃ C, ∀ x, |f x| ≤ C
  else Summable (fun x => |f x| ^ (100 / (k : ℝ)))

/-- L13, lines 245–249. The same four power sums dominate both types
of line in every positive order. -/
theorem common_lines (hs : S.Finite) (ht : Tails.Bounds (tau S (pc S)) C) :
    ∃ g : Site d → ℝ, (∀ x, 0 ≤ g x) ∧ Tails.FourNorms g ∧
      ∀ p ≤ pc S, ∀ b x, |line S p b x| ≤ g x := by
  obtain ⟨g,hg,hm,h⟩ := Tails.uniform_lines hs (Tails.four_norms ht)
  refine ⟨g,hg,hm,?_⟩
  intro p hp b x
  cases b
  · simpa [line,abs_of_nonneg (show 0 ≤ tau S p x from measureReal_nonneg)] using (h p hp x).1
  simpa [line,abs_of_nonneg ENNReal.toReal_nonneg] using
    ENNReal.toReal_le_of_le_ofReal (hg _) (h p hp x).2

/-- L13, lines 245–249. Convert a weighted moment to a line capacity. -/
theorem fits_of_moment {k : ℕ} {f : Site d → ℝ} {r : ℝ}
    (hk : k ≠ 0) (hm : Moment f r (100 / (k : ℝ))) :
    Fits k (fun x => bracket x ^ r * f x) := by
  simpa only [Fits,Moment,ite_eq_right hk,abs_mul,abs_of_nonneg (weight_nonneg _ _)] using hm

/-- L13, lines 245–249. The ordinary capacity 71 and the first and
second capacities (39,67) or (0,64) for each line in the two problems. -/
theorem line_capacities (hs : S.Finite) (ht : Tails.Bounds (tau S (pc S)) C)
    (dual : Bool) (ha : dual = true → Decay (tau S (pc S)) a)
    (p : unitInterval) (hp : p ≤ pc S) (b : Bool) :
    Fits 71 (line S p b) ∧
    Fits (capA dual) (fun x => bracket x ^ (if dual then a else (2:ℝ)) * line S p b x) ∧
    Fits (capB dual) (fun x => bracket x ^ (if dual then (1/2:ℝ) else 1/4) * line S p b x) := by
  obtain ⟨g,hg,⟨h₁,h₂,h₃,h₄⟩,h⟩ := common_lines hs ht
  have hx (x) (_ : x ≠ 0) := h p hp b x
  refine ⟨?_,?_,?_⟩
  · have hh := moment_of_bound (b := 0) (q := 100/71) (by norm_num) (g := g)
      (by simpa using h₁) hx
    simpa [Fits,Moment] using hh
  · cases dual
    · apply fits_of_moment (by decide)
      exact moment_of_bound (by norm_num [capA]) (by simpa [capA] using h₄) hx
    obtain ⟨A,_,hA⟩ := first_sup hs (ha rfl)
    rw [Fits,ite_eq_left (show capA true = 0 from rfl)]
    exact ⟨A,fun x => by simpa [abs_mul,abs_of_nonneg (weight_nonneg _ _)] using hA p hp b x⟩
  · cases dual
    · apply fits_of_moment (by decide)
      exact moment_of_bound (by norm_num [capB]) (by simpa [capB] using h₃) hx
    apply fits_of_moment (by decide)
    exact moment_of_bound (by norm_num [capB]) (by simpa [capB] using h₂) hx

/-- L13, lines 224–226 and 245–249. The constant test has capacity
zero. Extending a normalized dual test by zero gives capacity 40. -/
theorem test_capacity {s : Finset (Site d)} {w : Site d → ℝ} {dual : Bool}
    (hw : Test dual s w) :
    Fits (capTest dual) (if dual then (s : Set (Site d)).indicator w else w) := by
  cases dual
  · have h : ∀ x, w x = 1 := hw.2
    exact ⟨1,fun x => by simp [h]⟩
  rw [Fits,ite_eq_right (show capTest true ≠ 0 by decide)]
  apply summable_of_ne_finset_zero (s := s)
  intro x hx
  simp [hx,capTest,Real.zero_rpow]

/-- L13, lines 224–226 and 248–249. The dual line extended by zero
has full-space power sum exactly one, independently of the test set. -/
theorem test_normalized {s : Finset (Site d)} {w : Site d → ℝ}
    (hw : Test true s w) :
    ∑' x, |(s : Set (Site d)).indicator w x| ^ (100 / (capTest true : ℝ)) = 1 := by
  have h : ∑ x ∈ s, w x ^ (5/2 : ℝ) = 1 := hw.2
  rw [tsum_eq_sum (s := s),← h]
  · apply sum_congr rfl
    intro x hx
    rw [Set.indicator_of_mem (show x ∈ (s : Set _) from hx),abs_of_nonneg (hw.1 _)]
    norm_num [capTest]
  intro x hx
  simp [hx,capTest,Real.zero_rpow]

end C710.Lace
