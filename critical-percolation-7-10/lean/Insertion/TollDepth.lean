module

public import Insertion.TollBounds
public import Insertion.TollPrices

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Propagate the smaller moment prices into both physical comparisons. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}

def mult (j : Fin 6) (n : ℕ) := 23/10000 * multiplier j n

theorem mult_nn (j : Fin 6) (n : ℕ) : 0 ≤ mult j n :=
  mul_nonneg (by norm_num) (fine_mult_nn _ _)

theorem step {a b : ℝ} (ha : a ≤ tempo j*b) (hb : 3 ≤ tempo j*b) (n : ℕ) :
    mult j n*a + bill (nearRate j n) (farRate j n) ≤ mult j (n+1)*b := by
  have ht := mul_le_mul_of_nonneg_left ha (mult_nn j n)
  unfold mult multiplier at ht ⊢
  rw [rhythm_next,Nat.cast_succ]
  linarith only [ht,repeated j n,mul_le_mul_of_nonneg_left hb (rhythm_nn j n)]

theorem depth (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) :
    Travel p A S (n+1) (mult j n*ss j) (mult j n*dd j) (mult j n*cc j) ∧
      atPivot p A S (n+1) (mult j n*ss j) := by
  induction n with
  | zero => simpa [mult,multiplier,rhythm] using first h hw hr ha A S
  | succ n ih =>
    have he := fine_scale j (mult j n) (ss j) (dd j) (cc j)
    have hh := fine_contract j
    dsimp only at he
    obtain ⟨_,_,_,_,_,_,_,hs,hd,hc⟩ := fine_ranges j
    obtain ⟨hf⟩ := fine_spread h hw hr A S n
    apply ih.1.fine_push h hw hr (charges hf h ha (massAtEnd_nn h A S (n+1)))
    · rw [he.1]
      exact step hh.1 hs n
    · rw [he.2.1]
      exact step hh.2.1 hd n
    rw [he.2.2]
    exact step hh.2.2 hc n

theorem front (j : Fin 6) (n : ℕ) :
    rootEstimate (mult j n*ss j) (mult j n*dd j) (nearRate j n)
      (farRate j n) ≤ supply j n ∧
    directedEstimate (mult j n*ss j) (mult j n*dd j) (nearRate j n)
      (farRate j n) (massFloor j n) ≤ 37/500*supply j n := by
  obtain ⟨_,_,_,_,_,ha,hb,_⟩ := fine_ranges j
  obtain ⟨hk,hl⟩ := fine_prices j n
  have hn := fine_mult_nn j n
  have hm := mul_le_mul_of_nonneg_right (fine_factor j).2.2.2 (decay_nn j n)
  have hs := mul_le_mul_of_nonneg_left ha (mult_nn j n)
  have hd := max_le (hs.trans (mul_le_mul_of_nonneg_left (by norm_num : (105:ℝ) ≤ 110) (mult_nn j n)))
    (mul_le_mul_of_nonneg_left hb (mult_nn j n))
  have hr : rhythm j n ≤ multiplier j n := by
    unfold multiplier
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (rhythm_nn j n)]
  unfold rootEstimate directedEstimate rootBill deletedBill insideBill bondBill massFloor supply
  unfold mult at hs hd ⊢
  constructor <;> linarith only [hk,hl,hn,hm,hs,hd,hr,decay_nn j n]

theorem order (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hn : limit j ≤ n) : TraceAt h.sub j n := by
  apply trace_from_finite h hw hr n
  intro A S _
  obtain ⟨hu,hv⟩ := depth h hw hr ha A S n
  obtain ⟨hq⟩ := fine_spread h hw hr A S n
  obtain ⟨hc,hd⟩ := bounds j hn
  obtain ⟨hx,hy⟩ := front j n
  exact ⟨_,_,_,_,_,hu,hv,hq.surface,(mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n:ℝ)+3)).trans hc,
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)+3)).trans hd⟩

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem toll_tails :
    (∀ n, Toll.limit 0 ≤ n → TraceAt NoSquare.start_below 0 n) ∧
    ∀ i, ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n, Toll.limit i.succ ≤ n → TraceAt h.2.2 i.succ n :=
  ⟨fun _ => Toll.order Zone.start pin_start strong_start avg_start,
    fun _ _ h s _ => Toll.order (Zone.row h s) (pin_row h s) (strong_row h s) (avg_row h s)⟩

theorem traces_iff_toll {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
    (ht : ∀ n, Toll.limit j ≤ n → TraceAt hp j n) :
    (∀ n, TraceAt hp j n) ↔ ∀ n : Fin (Toll.limit j), TraceAt hp j n := by
  refine ⟨fun h n => h n,fun h n => ?_⟩
  rcases lt_or_ge n (Toll.limit j) with hn|hn
  · exact h ⟨n,hn⟩
  exact ht n hn

theorem event_estimates_iff_toll :
    EventEstimates ↔ (∀ n : Fin (Toll.limit 0), TraceAt NoSquare.start_below 0 n) ∧
      ∀ i, Earlier i → ∀ p, ∀ h : OnRow i p, Segment i p → ∀ n : Fin (Toll.limit i.succ), TraceAt h.2.2 i.succ n := by
  apply event_estimates_iff_traces.trans
  exact and_congr (traces_iff_toll toll_tails.1)
    (forall_congr' fun i => forall_congr' fun _ => forall_congr' fun p =>
      forall_congr' fun h => forall_congr' fun s => traces_iff_toll (toll_tails.2 i p h s))

end C710.NoBLE.Directed.Spatial.Cut
