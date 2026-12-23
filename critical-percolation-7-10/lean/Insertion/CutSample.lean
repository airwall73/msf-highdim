module

public import Insertion.CutProfile

@[expose] public section


/-! M14–M19, lines 1558–1577. Joint positive majorants with the certified tail added once. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
  {d : Figures} {f : ℕ → K} {m : ℝ}

def positiveSum (f : ℕ → K) (h : Bound f m) : K :=
  ⟨fun x => ∑' n, |(f n).fn x|,h.joint.abs.prod_symm.prod⟩

theorem pos_sum (h : Bound f m) (x : Point) : 0 ≤ (positiveSum f h).fn x :=
  tsum_nonneg fun _ => abs_nonneg _

theorem pos_size (h : Bound f m) : (positiveSum f h).size ≤ m := by
  have he := h.joint.abs
  have hq : (∑' x, ∑' n, |(f n).fn x|) = ∑' n, ∑' x, |(f n).fn x| :=
    Summable.tsum_comm (f:=fun n x => |(f n).fn x|) he
  rw [K.size]
  simp only [fun x => abs_of_nonneg (pos_sum h x)]
  apply hq.trans_le
  obtain ⟨g,hg,hf⟩ := h
  exact (he.prod.tsum_le_tsum hf hg.allowance.sum).trans hg.allowance.bound

/-- Order zero and one use the local prices, lines 1558–1569. From
order two the matrix rows are the exact recurrences, lines 1571–1575. -/
structure Sample (j : Fin 6) (i : Fin 5) (u : ℕ → K) (w : Point → ℝ) (cap : ℝ) : Prop where
  first : ∃ a b : ℝ, (∀ s : Finset Point, ∑ x ∈ s, |(u 0).fn x| * w x ≤ a) ∧
    (∀ s : Finset Point, ∑ x ∈ s, |(u 1).fn x| * w x ≤ b) ∧
    a + b + Finite.matrixTotal (Finite.totals j) i ≤ cap
  later : ∀ n, ∀ s : Finset Point, ∑ x ∈ s, |(u (n+2)).fn x| * w x ≤
    (Finite.atOrder (Finite.inputs j) n i : ℝ)

variable {i : Fin 5} {w : Point → ℝ} {a : ℝ}

theorem Sample.orders (s : Sample j i f w a) :
    OrderBound (fun n x => |(f n).fn x| * w x) a := by
  obtain ⟨c,e,hc,he,ha⟩ := s.first
  let g := fun n : ℕ => if n = 0 then c else if n = 1 then e else 0
  have hg : Computed g (c+e) := by
    apply Computed.table 2
    · intro n hn
      simp [g,show n ≠ 0 by omega,show n ≠ 1 by omega]
    simp [g,sum_range_succ]
  refine ⟨_,(hg.add (Finite.computed_box j i)).raise ha,fun n t => ?_⟩
  match n with
  | 0 => simpa [g,Finite.matrixRate] using hc t
  | 1 => simpa [g,Finite.matrixRate] using he t
  | n+2 => simpa [g,Finite.matrixRate] using s.later n t

theorem Sample.mass (s : Sample j i f (fun _ => 1) a) : Bound f a := by
  obtain ⟨g,hg,ht⟩ := s.orders
  exact ⟨_,hg,fun n => (f n).sum.abs.tsum_le_of_sum_le fun u => by simpa using ht n u⟩

theorem Sample.paid (s : Sample j i f w a) (h : Bound f m) (t : Finset Point) :
    ∑ x ∈ t, |(positiveSum f h).fn x| * w x ≤ a := by
  obtain ⟨g,hg,ht⟩ := s.orders
  have he := hasSum_sum (s:=t) fun x _ =>
    ((h.joint.abs.prod_symm.prod_factor x).hasSum.mul_right (w x))
  simp only [fun x => abs_of_nonneg (pos_sum h x)]
  apply le_trans _ hg.allowance.bound
  exact hasSum_le (fun n => ht n t) he hg.allowance.sum.hasSum

def displaced (i : Dir) (x : Point) := euclidean (x-edge i)^2

theorem Sample.shifted {i' : Dir} (s : Sample j 3 f (displaced i') a) (h : Bound f m) :
    TraceCost (K.push (rev i') (positiveSum f h)).fn a := by
  intro t
  have hl := s.paid h (t.map (Equiv.subRight (edge (rev i'))).toEmbedding)
  rw [sum_map] at hl
  apply le_trans _ hl
  exact le_of_eq (sum_congr rfl fun x _ => by
    change _ = |(positiveSum f h).fn (x-edge (rev i'))| * euclidean (x-edge (rev i')-edge i')^2
    simp [K.push])

end Cut

end C710.NoBLE.Directed.Spatial
