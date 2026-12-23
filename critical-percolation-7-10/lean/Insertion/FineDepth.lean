module

public import Insertion.FineSpread
public import Insertion.FineLower

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum all insertion charges without changing the exponential rate. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}
open Factors

theorem fine_first (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) :
    Travel p A S 1 (ss j) (dd j) (cc j) ∧ atPivot p A S 1 (ss j) := by
  obtain ⟨hx,hd,_⟩ := row_begin j
  obtain ⟨_,ht,hs,hy,hc,_⟩ := fine_ranges j
  have hh := (terminal_visit h hw ha A S).1.enlarge (hx.trans (by linarith only [hs] : 1 ≤ ss j))
    (hd.trans (by linarith only [hy] : 1 ≤ dd j))
    ((max_le hx hd).trans (by linarith only [hc] : 1 ≤ cc j))
  have he := fine_start j
  have hp := fine_contract j
  unfold force at hp
  obtain ⟨a,b,c⟩ := hp
  apply hh.fine_push h hw hr (charges_depth h hw hr A S 0)
  · linarith only [a,he,hs,mul_le_mul_of_nonneg_right ht (le_trans (by norm_num) hs)]
  · linarith only [b,he,hy,mul_le_mul_of_nonneg_right ht (le_trans (by norm_num) hy)]
  linarith only [c,he,hc,mul_le_mul_of_nonneg_right ht (le_trans (by norm_num) hc)]

theorem fine_mult_nn (j : Fin 6) (n : ℕ) : 0 ≤ multiplier j n :=
  mul_nonneg (by positivity) (rhythm_nn j n)

theorem fine_add {a b : ℝ} (ha : a ≤ tempo j*b) (hb : 3 ≤ tempo j*b) (n : ℕ) :
    multiplier j n*a + chargeRate (nearRate j n) (farRate j n) ≤ multiplier j (n+1)*b := by
  have ht := mul_le_mul_of_nonneg_left ha (fine_mult_nn j n)
  unfold multiplier at ht ⊢
  rw [rhythm_next,Nat.cast_succ]
  linarith only [ht,fine_charge j n,mul_le_mul_of_nonneg_left hb (rhythm_nn j n)]

theorem fine_depth (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) :
    Travel p A S (n+1) (multiplier j n*ss j) (multiplier j n*dd j) (multiplier j n*cc j) ∧
      atPivot p A S (n+1) (multiplier j n*ss j) := by
  induction n with
  | zero => simpa [multiplier,rhythm] using fine_first h hw hr ha A S
  | succ n ih =>
    have he := fine_scale j (multiplier j n) (ss j) (dd j) (cc j)
    have hh := fine_contract j
    dsimp only at he
    obtain ⟨_,_,_,_,_,_,_,hs,hd,hc⟩ := fine_ranges j
    obtain ⟨hf⟩ := fine_spread h hw hr A S n
    apply ih.1.fine_push h hw hr (all_charges hf h (massAtEnd_nn h A S (n+1)))
    · rw [he.1]
      exact fine_add hh.1 hs n
    · rw [he.2.1]
      exact fine_add hh.2.1 hd n
    rw [he.2.2]
    exact fine_add hh.2.2 hc n

theorem fine_front (j : Fin 6) (n : ℕ) :
    rootEstimate (multiplier j n*ss j) (multiplier j n*dd j) (nearRate j n)
      (farRate j n) ≤ provision j n ∧
    directedEstimate (multiplier j n*ss j) (multiplier j n*dd j) (nearRate j n)
      (farRate j n) (massFloor j n) ≤ 37/500*provision j n := by
  obtain ⟨_,_,_,_,_,ha,hb,_⟩ := fine_ranges j
  obtain ⟨hk,hl⟩ := fine_prices j n
  have hn := fine_mult_nn j n
  have hm := mul_le_mul_of_nonneg_right (fine_factor j).2.2.2 (decay_nn j n)
  have hs := mul_le_mul_of_nonneg_left ha hn
  have hd := max_le (hs.trans (mul_le_mul_of_nonneg_left (by norm_num : (105:ℝ) ≤ 110) hn))
    (mul_le_mul_of_nonneg_left hb hn)
  have hr : rhythm j n ≤ multiplier j n := by
    unfold multiplier
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (rhythm_nn j n)]
  unfold rootEstimate directedEstimate rootBill deletedBill insideBill bondBill massFloor provision
  constructor <;> linarith only [hk,hl,hn,hm,hs,hd,hr,decay_nn j n]

theorem fine_order (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hn : threshold j ≤ n) : TraceAt h.sub j n := by
  apply trace_from_finite h hw hr n
  intro A S _
  obtain ⟨hu,hv⟩ := fine_depth h hw hr ha A S n
  obtain ⟨hq⟩ := fine_spread h hw hr A S n
  obtain ⟨hc,hd⟩ := fine_bounds j hn
  obtain ⟨hx,hy⟩ := fine_front j n
  exact ⟨_,_,_,_,_,hu,hv,hq.surface,(mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n:ℝ)+3)).trans hc,
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)+3)).trans hd⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem row_tails :
    (∀ n, threshold 0 ≤ n → TraceAt NoSquare.start_below 0 n) ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n, threshold i.succ ≤ n → TraceAt h.2.2 i.succ n :=
  ⟨fun _ => fine_order Zone.start pin_start strong_start avg_start,
    fun _ _ h s _ => fine_order (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s)⟩

theorem traces_iff_prefix {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
    (ht : ∀ n, threshold j ≤ n → TraceAt hp j n) :
    (∀ n, TraceAt hp j n) ↔ ∀ n : Fin (threshold j), TraceAt hp j n := by
  refine ⟨fun h n => h n,fun h n => ?_⟩
  rcases lt_or_ge n (threshold j) with hn|hn
  · exact h ⟨n,hn⟩
  exact ht n hn

theorem event_estimates_iff_prefix :
    EventEstimates ↔ (∀ n : Fin (threshold 0), TraceAt NoSquare.start_below 0 n) ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n : Fin (threshold i.succ), TraceAt h.2.2 i.succ n := by
  apply event_estimates_iff_traces.trans
  exact and_congr (traces_iff_prefix row_tails.1)
    (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun p =>
      forall_congr' fun h => forall_congr' fun s => traces_iff_prefix (row_tails.2 i p h s))

end C710.NoBLE.Directed.Spatial.Cut
