module

public import Insertion.DirectedChecks
public import Insertion.MarkedPrice

@[expose] public section


/-! P04 and P11–P15, lines 664–689, 707–726, 749–755 and 769–795.
The row certificates use the same order arrays for both the quotient
and the derivative bounds. No differentiated estimate is an input. -/
noncomputable section
namespace C710.NoBLE.Directed
open Continuation Continuation.Derivative Orbit
variable {j : Fin 5} {p : unitInterval} {u v : Orders} {B a S c e : ℝ} {L : Laces}

theorem order_trace {f : Orders} {g : Point → ℝ} {A : ℝ}
    (h : OrderBound (fun n x => |f n x| * euclidean x^2) A)
    (hs : ∀ x, HasSum (fun n => f n x) (g x)) : TraceCost g A := by
  obtain ⟨b,hb,hh⟩ := h
  intro t
  have ht := hasSum_sum (s := t) (f := fun x n => |f n x| * euclidean x^2)
    (fun x _ => ((hs x).summable.abs.mul_right _).hasSum)
  have hl (x) : |g x| * euclidean x^2 ≤ ∑' n, |f n x| * euclidean x^2 := by
    rw [tsum_mul_right]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [Real.norm_eq_abs,(hs x).tsum_eq] using norm_tsum_le_tsum_norm (hs x).summable.norm
  apply (Finset.sum_le_sum (s := t) (fun x _ => hl x)).trans
  rw [← ht.tsum_eq]
  exact (ht.summable.tsum_le_tsum (fun n => hh n t) hb.allowance.sum).trans hb.allowance.bound

/-- Open positive comparisons at 664–677, 749–755 and 1571–1592.
These additional terms are absolute (both signs), in contrast with the
one-sided denominator test for the Fourier lower bound. -/
structure Row (p : unitInterval) (j : Fin 5) (B : ℝ) (L : Laces)
    (u v : Orders) (a S c e : ℝ) : Prop extends Tests p B (Finite.limits j) L u v a S c e where
  numeratorTrace : OrderBound (fun n x => |u n x| * euclidean x^2) (fine (budget j).B)
  absoluteTrace : OrderBound (fun n x => |correction v a n x| * euclidean x^2) (fine (budget j).r)
  linear : |a| ≤ fine (budget j).a
  radiusPrice : e ≤ fine (budget j).e
  slopePrice : fine (budget j).floor ≤ a
  tracePrice : S ≤ fine (budget j).S

theorem Row.priced (h : Row p j B L u v a S c e) (hp : p < pc nnSteps) :
    Prices p u v B a S c e := by
  obtain ⟨hc,_,he,ha,hs⟩ := h.limits
  obtain ⟨hl,hd,_⟩ := Finite.row_margins j
  have hx : Finite.lower (Finite.limits j) ≤ a-S := sub_le_sub ha hs
  apply (h.orders hp).prices
  · linarith only [hl,hc,he]
  linarith only [hd,hx]

theorem Row.moments (h : Row p j B L u v a S c e) (hp : p < pc nnSteps) :
    Moments j (NoBLE.total u) (NoBLE.total v) a (a-S) (c+e) := by
  have hw := h.priced hp
  obtain ⟨hm,hk⟩ := supports j
  refine ⟨order_trace h.numeratorTrace (fun x => (hw.phi.sum.prod_symm.prod_factor x).hasSum),
    h.linear,order_trace h.absoluteTrace ?_,(add_le_add h.limits.2.1 h.radiusPrice).trans hm,
    hk.trans (mul_le_mul_of_nonneg_right (sub_le_sub h.slopePrice h.tracePrice) (nnfine _))⟩
  intro x
  exact (hw.den.sum.prod_symm.prod_factor x).hasSum.add
    (hasSum_ite_eq (0:ℕ) (a * stepKernel nnSteps x))

theorem Row.differentiated (h : Row p j B L u v a S c e)
    (hp : OnRow j p) (hs : Segment j p) : Differentiated p j := by
  have hp' := hp.2.2
  have hf := (hs p ⟨hp.1,le_rfl⟩).1
  have ht := h.priced hp'
  have hm := h.moments hp'
  have hn : Criterion.Isotropic (NoBLE.total u) :=
    fun σ ε x => tsum_congr (fun n => h.iso n σ ε x)
  have hh : Criterion.Isotropic (NoBLE.total v) :=
    fun σ ε x => tsum_congr (fun n => h.symm n σ ε x)
  refine ⟨trace_bound hp' ht.signed hm ht.phi.control.finite ht.den.control.finite hn hh,?_⟩
  intro i n l x hi
  apply integrate hp' hf _ n l x (by cases hi <;> decide)
  intro k hb hk
  obtain ⟨hd,hl⟩ := estimates hp' ht.signed hm ht.phi.control.finite ht.den.control.finite hn hh k hb hk
  exact marked_lap hp' hf k hb hk hd hl

/-- Open, lines 664–677, 749–755, 769–795, 1571–1592. One B works
for every parameter on every segment. -/
def RowTests : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    ∃ L u v a S c e, Row p j B L u v a S c e

theorem rows (h : RowTests) : Finite.RowExpansion := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun j hj p hp hs => ?_⟩
  obtain ⟨L,u,v,a,S,c,e,hr⟩ := h j hj p hp hs
  exact hr.at_point hp.2.2

theorem segments (h : RowTests) : SegmentBounds := by
  obtain ⟨_,_,h⟩ := h
  intro j hj p hp hs
  obtain ⟨L,u,v,a,S,c,e,hr⟩ := h j hj p hp hs
  exact hr.differentiated hp hs

end C710.NoBLE.Directed
