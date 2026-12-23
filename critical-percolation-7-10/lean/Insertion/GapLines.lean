module

public import Insertion.Round12

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Cosine on the ordinary and on the smeared leg. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends Spread Criterion Bootstrap

def cost (a : ℝ) := ENNReal.ofReal a
def zcap := cost (101/100)
def remCap := cost (133/1000)
def lineCap := cost (1143/1000)
def mixedCap := cost (1239/1000)
def triCap := cost (967/10^5)

/-- Elementary bounds for a pair of exposed lines. D pays only
for the single step in the exceptional coincident term. -/
structure Lines (T X D : PositiveKernel d) (k : Frequency d) (G : ℝ≥0∞)
    : Prop extends Input T X k G where
  flipT : ∀ i, T (-i) = T i
  triangle : ∀ i, convPow T 3 i ≤ Ordinary.U
  crossed : ∀ i, conv T (conv T X) i ≤ triCap
  total : ∀ a, ∑' c, Blocks.pair T T X a c ≤ rate
  step : (∑' x, D x) ≤ zcap * G
  excess : ∀ x, X x * w k x ≤ D x + remCap * G

variable {D : PositiveKernel d}
namespace Lines
variable (h : Lines T X D k G)
include h

theorem bound (x : Site d) : X x * w k x ≤ lineCap * G := by
  apply (h.excess x).trans
  apply (add_le_add ((ENNReal.le_tsum (f := D) x).trans h.step) le_rfl).trans
  rw [← add_mul]
  apply mul_le_mul_left
  unfold zcap remCap lineCap cost
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem dom : lost k T ≤ lost k X := by
  intro i
  by_cases hi : i = 0
  · simp [hi,lost,weight,Symbol.phase]
  exact mul_le_mul_left (h.first i hi) _

theorem marked (x : Site d) : conv (lost k T) X x ≤ V G := by
  apply (conv_mono h.dom le_rfl x).trans
  simpa using (M_eq h.even k (-x)).symm.trans_le (h.loss _)

theorem markedX (x : Site d) : conv (lost k X) T x ≤ X x * w k x + V G := by
  have ht : T ≤ atom d + X := by
    intro u
    by_cases hu : u = 0
    · simp [hu,h.origin,atom]
    exact (h.first u hu).trans (le_add_of_nonneg_left bot_le)
  apply (conv_mono (le_refl (lost k X)) ht x).trans
  rw [conv_add,conv_atom_right,Pi.add_apply]
  apply add_le_add le_rfl
  simpa using (M_eq h.even k (-x)).symm.trans_le (h.loss _)

theorem mixed (x : Site d) : conv (lost k X) T x ≤ mixedCap * G := by
  apply (h.markedX x).trans
  apply (add_le_add (h.bound _) le_rfl).trans
  unfold V
  rw [← add_mul]
  apply mul_le_mul_left
  unfold lineCap mixedCap cost
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem mixedT (x : Site d) : conv (lost k T) T x ≤ mixedCap * G :=
  (conv_mono h.dom le_rfl x).trans (h.mixed x)

end Lines

end C710.HKS.Gap
