module

public import C710.Proofs.TreeBounds

@[expose] public section


/-! One bound for every marked or unmarked line, independent of p. -/

noncomputable section
namespace C710.Marks

open Packing Packing.Piece Lace
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {M B a b : ℝ}

/-- LADDER, lines 205–209. A marked displacement must be nonzero. -/
def mark (a : ℝ) (x : Site d) : ℝ≥0∞ :=
  if x = 0 then 0 else ENNReal.ofReal (bracket x ^ a)

def ordinary (S : Set (Site d)) (p : unitInterval) (sm : Bool) :=
  if sm then smeared S p else positiveTau S p

/-- L13, lines 163–164 and 245–249. No line has infinite value. -/
theorem ordinary_eq (hs : S.Finite) (p : unitInterval) (sm : Bool) (x : Site d) :
    ordinary S p sm x = ENNReal.ofReal |line S p sm x| := by
  cases sm
  · simp [ordinary,line,positiveTau,abs_of_nonneg
      (show 0 ≤ tau S p x from MeasureTheory.measureReal_nonneg)]
  simp [ordinary,line,abs_of_nonneg ENNReal.toReal_nonneg,smear_sum hs]

/-- LADDER, lines 205–209. Suppressing zero steps is valid also
when the first exponent vanishes. -/
theorem mark_le (hs : S.Finite) (p : unitInterval) (sm : Bool) (a : ℝ) (x : Site d) :
    mark a x * ordinary S p sm x ≤ ENNReal.ofReal (bracket x ^ a * |line S p sm x|) := by
  rw [ordinary_eq hs,ENNReal.ofReal_mul (weight_nonneg _ _),mark]
  split <;> simp

/-- LADDER, lines 245–249. A single positive summable envelope gives
a bound uniform over the entire interval and both types of line. -/
theorem marked_rate {g : Site d → ℝ} {k : ℕ} (hs : S.Finite)
    (hg : ∀ x, 0 ≤ g x) (hl : ∀ p ≤ pc S, ∀ sm x, |line S p sm x| ≤ g x)
    (hf : Fits k (fun x => bracket x ^ a * g x)) :
    ∃ C : ℝ, ∀ p ≤ pc S, ∀ sm, Rated k C (fun x => mark a x * ordinary S p sm x) := by
  refine ⟨_,fun p hp sm => (rated_fit hf).mono fun x => (mark_le hs p sm a x).trans ?_⟩
  simp only [abs_of_nonneg (mul_nonneg (weight_nonneg _ _) (hg _))]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hl p hp sm x) (weight_nonneg _ _))

/-- LADDER, lines 245–249. The available bounds on ordinary lines,
first marks, second marks, and the constant function. -/
structure Budget (S : Set (Site d)) (p : unitInterval) (dual : Bool) (a b M : ℝ) : Prop where
  one : 1 ≤ M
  plain : ∀ sm, Rated 71 M (ordinary S p sm)
  lead : ∀ sm, Rated (capA dual) M (fun x => mark a x * ordinary S p sm x)
  other : ∀ sm, Rated (capB dual) M (fun x => mark b x * ordinary S p sm x)

/-- LADDER, lines 245–249. Common budget for all positive-order local
estimates of either (6) or (7), with their exact exponents. -/
theorem budget (hs : S.Finite) (ht : Tails.Bounds (tau S (pc S)) B)
    (dual : Bool) (ha : dual = true → Decay (tau S (pc S)) a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ p ≤ pc S, Budget S p dual
      (if dual then a else 2) (if dual then 1/2 else 1/4) M := by
  obtain ⟨g,hg,⟨h₁,h₂,h₃,h₄⟩,hl⟩ := common_lines hs ht
  have h₀ : Fits 71 g := by simpa [Fits,abs_of_nonneg (hg _)] using h₁
  have hA : ∃ C : ℝ, ∀ p ≤ pc S, ∀ sm, Rated (capA dual) C
      (fun x => mark (if dual then a else 2) x * ordinary S p sm x) := by
    cases dual
    · apply marked_rate hs hg hl
      apply fits_of_moment (by decide)
      simpa [Moment,capA,abs_of_nonneg (hg _)] using h₄
    obtain ⟨C,hC,h⟩ := first_sup hs (ha rfl)
    exact ⟨C,fun p hp sm => rated_sup hC fun x =>
      (mark_le hs p sm a x).trans (ENNReal.ofReal_le_ofReal (h p hp sm x))⟩
  have hB : ∃ C : ℝ, ∀ p ≤ pc S, ∀ sm, Rated (capB dual) C
      (fun x => mark (if dual then 1/2 else 1/4) x * ordinary S p sm x) := by
    cases dual
    · apply marked_rate hs hg hl
      apply fits_of_moment (by decide)
      simpa [Moment,capB,abs_of_nonneg (hg _)] using h₃
    apply marked_rate hs hg hl
    apply fits_of_moment (by decide)
    simpa [Moment,capB,abs_of_nonneg (hg _)] using h₂
  obtain ⟨A,hA⟩ := hA
  obtain ⟨D,hD⟩ := hB
  let C := edgeNorm 71 g
  let M := max 1 (max C (max A D))
  have hm : 1 ≤ M := le_max_left _ _
  refine ⟨M,hm,fun p hp => ⟨hm,fun sm => ?_,fun sm => (hA p hp sm).weaken ?_,
    fun sm => (hD p hp sm).weaken ?_⟩⟩
  · apply ((rated_fit h₀).weaken (show C ≤ M by unfold M; exact le_max_of_le_right (le_max_left _ _))).mono
    intro x
    simp only [ordinary_eq hs,abs_of_nonneg (hg x)]
    exact ENNReal.ofReal_le_ofReal (hl p hp sm x)
  · unfold M
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · unfold M
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

end C710.Marks
