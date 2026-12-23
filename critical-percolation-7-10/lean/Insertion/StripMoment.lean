module

public import Insertion.StripShort
public import Insertion.StripCap

@[expose] public section


/-! M13 (1556), outside-shell moment, at the start and on every segment. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness Continuation

theorem terms_le (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) (hw : weights p 0 ≤ ENNReal.ofReal (weightCap j))
    {s : Finset Point} (h₀ : 0 ∉ s) (hs : Disjoint s shell) :
      (p:ℝ)^2*term s 2 (tip p) atom + (p:ℝ)^3*term s 3 (T p) atom +
      (p:ℝ)^4*term s 4 (T p) atom + (p:ℝ)^5*term s 5 (T p) atom +
      (p:ℝ)^6*term s 6 (T p) (T p) ≤ weightedCap j := by
  have ht := on_shell hp h hu hf hb
  obtain ⟨h4,h5,_,h2⟩ := shell_numbers j
  obtain ⟨h₂,h₃,h₄,h₅⟩ := nb_R
  have hb₂ : term s 2 (tip p) atom ≤ nearTwo j * 800 := by
    rw [← h₂]
    apply one_shell h₀ hs _ _ h2
    intro x ha hl _
    exact tip_le h (by simpa only [show l1 x = 2 by omega] using ht x (by omega))
  have hb₃ : term s 3 (T p) atom ≤ g j 3 * 23220 := by
    rw [← h₃]
    apply one_shell h₀ hs _ _ (g_nn _ _)
    intro x ha hl hv
    simpa only [show l1 x = 3 by omega] using ht x (by omega)
  have hb₄ : term s 4 (T p) atom ≤ atFour j := by
    unfold atFour
    rw [← h₄]
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left small_layers.1 (sub_nonneg.mpr h4)))
    apply two_shells h₀ hs _ _ _ (g_nn _ _) h4
    intro x ha hl hv
    apply (ht x (by omega)).trans_eq
    split <;> congr 1
    omega
  have hb₅ : term s 5 (T p) atom ≤ atFive j := by
    unfold atFive
    rw [← h₅]
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left small_layers.2 (sub_nonneg.mpr h5)))
    apply two_shells h₀ hs _ _ _ (g_nn _ _) h5
    intro x ha hl hv
    apply (ht x (by omega)).trans_eq
    split <;> congr 1
    omega
  have hn₄ := sub_nonneg.mpr h4
  have hn₅ := sub_nonneg.mpr h5
  have hg := g_nn j 3
  have hg₄ := g_nn j 4
  have hg₅ := g_nn j 5
  have hc := weightCap_nn j
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (major_term hb₂ (by positivity) hu 2)
    (major_term hb₃ (by positivity) hu 3))
    (major_term hb₄ (by unfold atFour; positivity) hu 4))
    (major_term hb₅ (by unfold atFive; positivity) hu 5))
    (major_term (tail hp hc hw s) (by positivity) hu 6)

theorem moment (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) (hw : weights p 0 ≤ ENNReal.ofReal (weightCap j)) :
    Outside p j (fun x => euclidean x^2) (Finite.lowZero j 2) := by
  intro s h₀ hs
  exact (six_total hb hs).trans ((terms_le hp h hu hf hb hw h₀ hs).trans (weighted_numbers j))

theorem double_start : Flow.DoublePrices StartingPoint.start 0 := by
  have hb : (StartingPoint.start:ℝ) ≤ 1/2 := by norm_num [StartingPoint.start,pTwo]
  have hu : (StartingPoint.start:ℝ) ≤ Numeric.endpoint (0:Fin 6) := by
    norm_num [StartingPoint.start,Numeric.endpoint]
  exact finish near_start (mass NoSquare.start_below le_rfl hu (.inl rfl) hb)
    (moment NoSquare.start_below le_rfl hu (.inl rfl) hb (checked_shells.columns.weights_le 0))

theorem double_row {i : Fin 5} (h : OnRow i p) (s : Segment i p) :
    Flow.DoublePrices p i.succ := by
  have hb : (p:ℝ) ≤ 1/2 := by linarith [(row_window h s).hi]
  have hu : (p:ℝ) ≤ Numeric.endpoint i.succ := h.2.1
  have hf := row_hi h s
  have hc : weightCap i.succ = limits i 0 := by fin_cases i <;> rfl
  exact finish (near_row h s (local_bk hb))
    (mass h.2.2 (row_lo h) hu (.inr hf) hb)
    (moment h.2.2 (row_lo h) hu (.inr hf) hb (by rw [hc]; exact ((s p ⟨h.1,le_rfl⟩).2 0).2))
end C710.NoBLE.Directed.Spatial.Cut.Strip
