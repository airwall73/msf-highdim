module

public import C710.Proofs.HKSBootstrap
public import C710.Proofs.Modes

@[expose] public section


/-! Scope checks X02, X04 and X05 in revision 9df3e54. -/

noncomputable section
namespace C710.HKS
open Symbol

variable {d : ℕ} {S : Set (Site d)}

/-- S02, lines 444–450. No boundary value is included. -/
def regularValues (S : Set (Site d)) (p : unitInterval) : Set ℝ :=
  {z | ∃ k l, regular S k l ∧ |delta S p k l| / comparison S k l = z}

theorem g3_regular (h : Admissible S) (hne : S.Nonempty) (p : unitInterval) :
    g3 S p = sSup (regularValues S p) := by
  have hn : ¬ regular S 0 0 := by
    intro hr
    have e := cosine_loss h.finite hne 0
    simp [phase] at e
    linarith [hr.2.2.1]
  have he : Set.range (test S p) = insert 0 (regularValues S p) := by
    ext z
    constructor
    · rintro ⟨⟨k,l⟩,rfl⟩
      by_cases hr : regular S k l
      · exact Set.mem_insert_of_mem _ ⟨k,l,hr,by simp [test,hr]⟩
      · simp [test,hr]
    · rintro (rfl|⟨k,l,hr,rfl⟩)
      · exact ⟨(0,0),by simp [test,hn]⟩
      · exact ⟨(k,l),by simp [test,hr]⟩
  have hpos : 0 ≤ sSup (regularValues S p) := by
    apply Real.sSup_nonneg
    rintro _ ⟨k,l,hr,rfl⟩
    exact div_nonneg (abs_nonneg _) (hr.2.2.1.trans_le (comparison_le h hne hr)).le
  rw [g3,he]
  rcases (regularValues S p).eq_empty_or_nonempty with h₀|hs
  · simp [h₀]
  by_cases hb : BddAbove (regularValues S p)
  · rw [csSup_insert hb hs, sup_eq_right.mpr hpos]
  · have hu : ¬ BddAbove (insert 0 (regularValues S p)) :=
      fun H => hb (H.mono (Set.subset_insert _ _))
    rw [csSup_of_not_bddAbove hu,csSup_of_not_bddAbove hb]

end C710.HKS

namespace C710.Orbit
open MeasureTheory Numeric

/-- N16, lines 649 and 664–665. The reciprocal in the density has
strictly positive denominator almost everywhere on the torus. -/
theorem gap_ae : ∀ᵐ k ∂torusMeasure 10, 0 < 1-stepSymbol nnSteps k :=
  (Torus.almost_everywhere_box 10 (by decide)).mono fun _ hk =>
    Symbol.gap_pos nn.finite unit_mem hk.1 hk.2

/-- N18 and N25, lines 692–695 and 741–746. A sharper independent
upper bound may be used after clipping at the Cauchy–Schwarz bound. -/
def majorant (n t : ℕ) (x : Point) (q : ℝ) :=
  min q (Real.sqrt (coeff n (2*t) 0 * energy n x))

theorem majorant_bounds {n t : ℕ} (hn : 2*n < 10) (x : Point) {q : ℝ}
    (hq : cost n t x ≤ q) :
    cost n t x ≤ majorant n t x q ∧
      majorant n t x q ≤ Real.sqrt (coeff n (2*t) 0 * energy n x) :=
  ⟨le_min hq (cost_le hn t x),min_le_right _ _⟩

end C710.Orbit
