module

public import C710.Proofs.TreeNorms

@[expose] public section


/-! Uniform translated sums on the seven pieces. -/

noncomputable section
namespace C710.Packing

open Finset Lace
open scoped ENNReal

variable {d k : ℕ} {M N : ℝ} {f g : PositiveKernel d}

/-- LADDER, lines 228–249. A positive line dominated by a function
of counting norm at most M at the indicated capacity. -/
def Rated (k : ℕ) (M : ℝ) (f : PositiveKernel d) : Prop :=
  ∃ (a w : Site d → ℝ), Weight k a M w ∧ ∀ x, f x ≤ ENNReal.ofReal |a x|

/-- LADDER, lines 228–243. Increase the uniform constant without
changing the normalized mass. -/
theorem Rated.weaken (h : Rated k M f) (hM : M ≤ N) : Rated k N f := by
  obtain ⟨a,w,hw,ha⟩ := h
  refine ⟨a,w,⟨hw.bound.trans hM,hw.nonneg,hw.mass,fun y => (hw.dominates y).trans ?_⟩,ha⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.bound hM _) (pow_nonneg (hw.nonneg _) _)

/-- LADDER, lines 245–249. The same bound holds for any smaller line. -/
theorem Rated.mono (h : Rated k M f) (hle : g ≤ f) : Rated k M g := by
  obtain ⟨a,w,hw,ha⟩ := h
  exact ⟨a,w,hw,fun x => (hle _).trans (ha x)⟩

/-- LADDER, lines 264–274. Reversing the orientation preserves the
capacity, with no evenness required of the test function. -/
theorem Rated.neg (h : Rated k M f) : Rated k M (fun x => f (-x)) := by
  obtain ⟨a,w,hw,ha⟩ := h
  refine ⟨fun x => a (-x),fun x => w (-x),⟨hw.bound,fun _ => hw.nonneg _,?_,
    fun _ => hw.dominates _⟩,fun _ => ha _⟩
  intro s
  simpa only [sum_image neg_injective.injOn] using hw.mass (s.image Neg.neg)

/-- LADDER, lines 245–249. A uniform supremum bound supplies capacity zero. -/
theorem rated_sup (hM : 0 ≤ M) (h : ∀ x, f x ≤ ENNReal.ofReal M) : Rated 0 M f := by
  refine ⟨fun _ => M,fun _ => 0,⟨hM,fun _ => le_rfl,by simp,?_⟩,?_⟩
  · simp [abs_of_nonneg hM]
  simpa [abs_of_nonneg hM] using h

/-- LADDER, lines 228–249. The four summable line envelopes supply
the required normalized weights with a single norm each. -/
theorem rated_fit {a : Site d → ℝ} (h : Fits k a) :
    Rated k (edgeNorm k a) (fun x => ENNReal.ofReal |a x|) := by
  obtain ⟨w,hw⟩ := has_weight h
  exact ⟨a,w,hw,fun _ => le_rfl⟩

/-- LADDER, lines 224–226, 245–249. The test is one for the mass bound
and otherwise the normalized finite test extended by zero. -/
def testLine (dual : Bool) (s : Finset (Site d)) (w : Site d → ℝ) : PositiveKernel d :=
  fun x => ENNReal.ofReal (if dual then (s : Set _).indicator w x else w x)

/-- LADDER, lines 224–226. Both tests have a bound independent of
their support. -/
theorem test_rated {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}
    (h : Test dual s w) : Rated (Piece.capTest dual) 1 (testLine dual s w) := by
  cases dual
  · have he : ∀ x, w x = 1 := h.2
    exact rated_sup zero_le_one fun x => by simp [testLine,he]
  have hf := rated_fit (test_capacity h)
  have he : edgeNorm (Piece.capTest true) ((s : Set _).indicator w) = 1 := by
    rw [edgeNorm,ite_eq_right (show Piece.capTest true ≠ 0 by decide),
      test_normalized h,Real.one_rpow]
  simp only [ite_true, he] at hf
  exact hf.mono fun x => ENNReal.ofReal_le_ofReal (le_abs_self _)

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {cap : E → ℕ}

/-- TREE and LADDER, lines 228–249. The extended nonnegative version
for differently translated lines, with a common constant. -/
theorem rated_sum (r : V) (hp : Packed (liftEnd cap u) (liftEnd cap v) 100)
    (F : E → PositiveKernel d) (hf : ∀ e, Rated (cap e) M (F e)) (c : E → Site d) :
    (∑' x : Rooted (Site d) r, ∏ e, F e (delta u v c x e)) ≤
      ENNReal.ofReal (M ^ Fintype.card E) := by
  choose a w hw hd using hf
  have hs := finite_tree (r := r) hp c a w (fun _ => M) hw
  apply ENNReal.summable.tsum_le_of_sum_le
  intro s
  refine le_trans (b := ∑ x ∈ s, ∏ e, ENNReal.ofReal |a e (delta u v c x e)|)
    (sum_le_sum fun x _ => prod_le_prod fun e _ => hd _ _) ?_
  have he (x : Rooted (Site d) r) :
      (∏ e, ENNReal.ofReal |a e (delta u v c x e)|) =
      ENNReal.ofReal (∏ e, |a e (delta u v c x e)|) :=
    (ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa using hs s)

namespace Piece

/-- LADDER, lines 250–275. A common exponent nine works for all seven
pieces, since the largest has eight ordinary or marked factors and one test. -/
theorem local_bound (nw : NashWilliams) (p : Piece) (dual : Bool) (i j : ℕ)
    (ha : p.Allowed i j) (hM : 1 ≤ M) (F : p.Occurrence → PositiveKernel d)
    (hf : ∀ e, Rated (p.capacity dual i j e) M (F e)) (c : p.Occurrence → Site d) :
    (∑' x : Rooted (Site d) (⟨0,by have := p.roots; omega⟩ : p.Vertex),
      ∏ e, F e (delta p.left p.right c x e)) ≤ ENNReal.ofReal (M^9) := by
  have he : Fintype.card p.Occurrence ≤ 9 := by
    simp only [Occurrence,Fintype.card_fin]
    cases p <;> decide
  exact (rated_sum (u := p.left) (v := p.right) _ (p.packing nw dual i j ha) F hf c).trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hM he))

end Piece
end C710.Packing
