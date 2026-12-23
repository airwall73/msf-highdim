module

public import Insertion.CutControl

@[expose] public section


/-! M21–M25, lines 1577–1592. Sum every conversion term after Φ₀ or F₁. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {s : Series} {q a : ℝ}
  {u : Orders} {d : Figures} {N : ℕ}

theorem Series.by_nonneg (hl : 0 < q) (hu : q < 1) (hn : ∀ n, 0 ≤ s.term q n) :
    Computed (s.term q) (s.price q) := by
  refine Series.computed hl hu (by simpa [Series.term] using hn 0) ?_
  by_contra! h
  obtain ⟨n,he⟩ := exists_nat_gt (s.c / (-s.d))
  rw [div_lt_iff₀ (neg_pos.mpr h)] at he
  exact (not_lt_of_ge (hn n)) (mul_neg_of_neg_of_pos (by linarith : s.c + (n:ℝ)*s.d < 0)
    (pow_pos hl n))

/-- Lines 1577–1592. Only n < N are compared here. The remaining
geometric price is fixed by the mass and displacement columns. -/
def Head (u : Orders) (N : ℕ) (s : Series) (q a : ℝ) :=
  ∃ low : ℕ → ℝ, (∀ n < N, ∀ S : Finset Point, ∑ x ∈ S, u n x ≤ low n) ∧
    (∑ n ∈ range N, low n) + s.rest q N ≤ a

theorem Head.close (h : Head u N s q a) (hs : Computed (s.term q) (s.price q))
    (ht : ∀ n ≥ N, ∀ S : Finset Point, ∑ x ∈ S, u n x ≤ s.term q n) :
    OrderBound u a := by
  obtain ⟨low,hh,hc⟩ := h
  exact Series.price_orders hs hh ht hc

variable {h : Bounds p (actual hp) (3/500)}

theorem Control.phi (hc : Control p h.full d) (n : ℕ) :
    Charge (output p h.full n h.full.directed) ((d.radius p).term (d.q p) n)
      ((d.phi p).term (d.q p) n) :=
  d.charges p hp hc (fun g => g.rotates_full h) (fun g => (g.rotates_full h).directed)
    hc.directed n

theorem Control.den (hc : Control p h.full d) (n : ℕ) :
    Charge (output p h.full n sourceVector) ((d.massSeries p 1).term (d.q p) n)
      ((d.den p).term (d.q p) n) :=
  d.charges p hp hc (fun g => g.rotates_full h) (fun g _ => g.fixed 1) source_charge n

theorem tailU (h : Bounds p (actual hp) (3/500)) {n : ℕ} (hn : 1 ≤ n) (x : Point) :
    U h n x = -(output p h.full n h.full.directed).fn x := by
  simp [U,numerator,show n ≠ 0 by omega,K.delta,K.sub,atom]

theorem tailV (h : Bounds p (actual hp) (3/500)) (a : ℝ) {n : ℕ} (hn : 2 ≤ n) (x : Point) :
    correction (V h) a n x = -(output p h.full n sourceVector).fn x := by
  simp [correction,V,denominator,show n ≠ 0 by omega,K.delta,K.sub,atom]

theorem Control.radius (hc : Control p h.full d) {c e : ℝ}
    (he : Head (fun n x => |center (U h) c n x|) 1 (d.radius p) (d.q p) e) :
    OrderBound (fun n x => |center (U h) c n x|) e := by
  refine he.close (Series.by_nonneg hc.pos hc.small (fun n => (hc.phi n).nonneg.1)) ?_
  intro n hn S
  simp only [center,ite_eq_right (show n ≠ 0 by omega),sub_zero,tailU h hn,abs_neg]
  exact (((output p h.full n h.full.directed).sum.abs).sum_le_tsum S
    (fun _ _ => abs_nonneg _)).trans (hc.phi n).size

theorem Control.numerator (hc : Control p h.full d) {M : ℝ}
    (he : Head (fun n x => |U h n x| * euclidean x^2) 1 (d.phi p) (d.q p) M) :
    OrderBound (fun n x => |U h n x| * euclidean x^2) M := by
  refine he.close (Series.by_nonneg hc.pos hc.small (fun n => (hc.phi n).nonneg.2)) ?_
  intro n hn S
  simp only [tailU h hn,abs_neg]
  exact (hc.phi n).trace S

theorem Control.absolute (hc : Control p h.full d) {M : ℝ}
    (he : Head (fun n x => |correction (V h) a n x| * euclidean x^2) 2
      (d.den p) (d.q p) M) :
    OrderBound (fun n x => |correction (V h) a n x| * euclidean x^2) M := by
  refine he.close (Series.by_nonneg hc.pos hc.small (fun n => (hc.den n).nonneg.2)) ?_
  intro n hn S
  simp only [tailV h a hn,abs_neg]
  exact (hc.den n).trace S

theorem Control.signed (hc : Control p h.full d) {M : ℝ}
    (he : Head (fun n x => correction (V h) a n x * euclidean x^2) 2
      (d.den p) (d.q p) M) :
    OrderBound (fun n x => correction (V h) a n x * euclidean x^2) M := by
  refine he.close (Series.by_nonneg hc.pos hc.small (fun n => (hc.den n).nonneg.2)) ?_
  intro n hn S
  simp only [tailV h a hn]
  exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)).trans
    ((hc.den n).trace S)

end Cut

end C710.NoBLE.Directed.Spatial
