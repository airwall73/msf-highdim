module

public import Insertion.SignedRows
public import Insertion.SpatialStart

@[expose] public section


/-! INIT and P11–P15, revision 9df3e54 lines 557–576 and 769–792.
Use the proved N09 domination only in position space. The Fourier
initializer is obtained independently from the signed spectral data. -/

noncomputable section
namespace C710.Continuation
open StartingPoint
open scoped ENNReal

/-- Lines 563–574. The small-shell tests and singleton involve only the
ordinary walk. The two exterior estimates are unscaled. -/
structure WalkShells : Prop where
  singleton : ENNReal.ofReal alpha ^ 2 * walkDiagram 1 6 0 ≤ ENNReal.ofReal (initial 0)
  smallZero : ∀ x ≠ 0, l1 x ≤ 7 →
    ENNReal.ofReal alpha * walkDiagram 0 0 x ≤ ENNReal.ofReal (initial 1)
  smallOne : ∀ l : Fin 4, ∀ x ≠ 0, l1 x ≤ 7 →
    ENNReal.ofReal alpha ^ 2 * walkDiagram 1 l.val x ≤ ENNReal.ofReal (initial l.succ.succ)
  farZero : ∀ x, 8 ≤ l1 x → walkDiagram 0 0 x ≤ ENNReal.ofReal (825/10^6)
  farOne : ∀ l : Fin 4, ∀ x, 8 ≤ l1 x → walkDiagram 1 l.val x ≤ ENNReal.ofReal (9449/10^6)

/-- Lines 566–569 and 777–783. Six columns in the published order. -/
structure Columns (p : unitInterval) (c : Fin 6 → ℝ) : Prop where
  origin : W p 1 6 0 ≤ ENNReal.ofReal (c 0)
  zero : ∀ x ≠ 0, W p 0 0 x ≤ ENNReal.ofReal (c 1)
  one : ∀ l : Fin 4, ∀ x ≠ 0, W p 1 l.val x ≤ ENNReal.ofReal (c l.succ.succ)

theorem Columns.weights_le {p : unitInterval} {c : Fin 6 → ℝ} (h : Columns p c)
    (i : Fin 6) : weights p i ≤ ENNReal.ofReal (c i) := by
  have h1 (l : Fin 4) : offOriginSup (W p 1 l.val) ≤ ENNReal.ofReal (c l.succ.succ) :=
    iSup_le fun x => iSup_le (h.one l x)
  fin_cases i
  · exact h.origin
  · exact iSup_le fun x => iSup_le (h.zero x)
  · exact h1 0
  · exact h1 1
  · exact h1 2
  · exact h1 3

theorem WalkShells.columns (h : WalkShells) : Columns start initial := by
  have ha : 0 ≤ alpha := by norm_num [alpha]
  have hW := weighted_start Squares.spatial_start
  refine ⟨(hW 1 6 0).trans h.singleton,?_,?_⟩
  · intro x hx
    apply (hW 0 0 x).trans
    rw [pow_one]
    rcases le_or_gt (l1 x) 7 with hs|hs
    · exact h.smallZero x hx hs
    apply (mul_le_mul_right (h.farZero x hs) _).trans
    rw [← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (by norm_num [initial,alpha])
  · intro l x hx
    apply (hW 1 l.val x).trans
    rcases le_or_gt (l1 x) 7 with hs|hs
    · exact h.smallOne l x hx hs
    apply (mul_le_mul_right (h.farOne l x hs) _).trans
    rw [← ENNReal.ofReal_pow ha,← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    fin_cases l <;> norm_num [initial,alpha]

theorem initial_of_shells (h : WalkShells) (hs : InitialSpectrum) : Initial := by
  obtain ⟨N,H,D,M,hS,hm⟩ := hs
  exact ⟨hS.ceiling.trans_lt hm,h.columns.weights_le⟩

/-- P11–P15, lines 769–803. Positive diagram estimates for the five
intervals. The hypothesis contains no Fourier supremum. -/
def WeightRows : Prop :=
  ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p → Columns p (smaller j)

theorem improvements_of_rows (hs : SpectralRows) (hw : WeightRows) : Improvements := by
  intro j hj p hp hseg
  refine ⟨hs.ceiling hj hp hseg, fun i => ⟨?_,(hw j hj p hp hseg).weights_le i⟩⟩
  fin_cases j <;> fin_cases i <;> norm_num [smaller]

end C710.Continuation
