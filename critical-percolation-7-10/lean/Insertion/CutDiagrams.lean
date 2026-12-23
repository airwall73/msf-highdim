module

public import Insertion.CutSample

@[expose] public section


/-! M14–M23, lines 1558–1584. Reduce the estimate to five positive diagram columns. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
    {d : Figures} {f : ℕ → K} {m : ℝ}

/-- The remaining FH comparisons, lines 1558–1577. The five columns
are the mass and trace of Ξ, and the mass and two traces of Ξⁱ. -/
structure Diagrams (hp : p < pc nnSteps) (j : Fin 6) (d : Figures) : Prop where
  root : Sample j 0 (fun n => (actual hp n).xi) (fun _ => 1) d.X
  branch : ∀ i, Sample j 1 (fun n => (actual hp n).directed i) (fun _ => 1) d.I
  square : Sample j 2 (fun n => (actual hp n).xi) (fun x => euclidean x^2) d.X'
  edgeSquare : ∀ i, Sample j 3 (fun n => (actual hp n).directed i) (displaced i) d.Ie
  origin : ∀ i, Sample j 4 (fun n => (actual hp n).directed i)
    (fun x => euclidean x^2) d.I₀
  rootCap : d.X ≤ 11/400 + Finite.matrixTotal (Finite.totals j) 0
  branchCap : d.I ≤ 29/5000 + Finite.matrixTotal (Finite.totals j) 1
  pos : 0 < d.I

theorem Sample.low {i : Fin 5} {a : ℝ} (s : Sample j i f (fun _ => 1) m)
    (h : m ≤ a + Finite.matrixTotal (Finite.totals j) i) :
    (∑' x, |(f 0).fn x|) + (∑' x, |(f 1).fn x|) ≤ a := by
  obtain ⟨c,e,h0,h1,hc⟩ := s.first
  have ha : (∑' x, |(f 0).fn x|) ≤ c := (f 0).sum.abs.tsum_le_of_sum_le (fun t => by simpa only [mul_one] using h0 t)
  have hb : (∑' x, |(f 1).fn x|) ≤ e := (f 1).sum.abs.tsum_le_of_sum_le (fun t => by simpa only [mul_one] using h1 t)
  linarith

theorem Sample.high {i : Fin 5} (s : Sample j i f (fun _ => 1) m) (n : ℕ) :
    (∑' x, |(f (n+2)).fn x|) ≤ (Finite.atOrder (Finite.inputs j) n i:ℝ) :=
  (f (n+2)).sum.abs.tsum_le_of_sum_le fun t => by simpa using s.later n t

theorem Diagrams.tests (h : Diagrams hp j d) : MassTests hp j :=
  ⟨h.root.low h.rootCap,fun i => (h.branch i).low h.branchCap,h.root.high,fun i => (h.branch i).high⟩

theorem bound_sum {v : ℕ → K} (h : Bound f m) {c : ℝ}
    (hs : Summable fun t : ℕ × Point => (v t.1).fn t.2)
    (he : ∀ n x, |(v n).fn x| ≤ c*|(f n).fn x|) (y : Point) :
    |(summed v hs).fn y| ≤ c*(positiveSum f h).fn y := by
  have hy : Summable fun n => (v n).fn y := hs.prod_symm.prod_factor y
  have hh : |(summed v hs).fn y| ≤ ∑' n, |(v n).fn y| := by
    simpa only [Real.norm_eq_abs] using! norm_tsum_le_tsum_norm hy.norm
  have ha : Summable fun n => |(f n).fn y| := h.joint.abs.prod_symm.prod_factor y
  exact hh.trans ((hy.abs.tsum_le_tsum (fun n => he n y) (ha.mul_left c)).trans_eq tsum_mul_left)

def Diagrams.majorant (h : Diagrams hp j d) : Family :=
  fun i => positiveSum _ (h.branch i).mass

theorem Diagrams.both (h : Diagrams hp j d) : Both h.majorant d.I d.I₀ d.Ie := by
  constructor
  · exact fun i => ⟨pos_size _,(h.origin i).paid _⟩
  exact fun i => ⟨by rw [K.size_push]; exact pos_size _,(h.edgeSquare i).shifted _⟩

theorem Diagrams.directed (h : Diagrams hp j d) (a : Bounds p (actual hp) (3/500)) :
    Both a.full.directed d.I d.I₀ d.Ie := by
  have hd (i : Dir) (x) : |(a.full.directed i).fn x| ≤ |(h.majorant i).fn x| := by
    have he (n : ℕ) (y) : |((actual hp n).directed i).fn y| ≤
        1 * |((actual hp n).directed i).fn y| := by simp
    have ht := bound_sum (h.branch i).mass (a.directed i).joint he x
    rw [one_mul] at ht
    exact ht.trans (le_abs_self _)
  exact ⟨fun i => (h.both.here i).mono (hd i),fun i => (h.both.moved i).mono
    (fun x => hd i (x-edge (rev i)))⟩

theorem Diagrams.q_range (h : Diagrams hp j d) (hr : Range p) :
    0 < d.q p ∧ d.q p < 1 := by
  have ha := sub_pos.mpr (mu_range hp).2
  have hb : d.I ≤ 3/500 := by
    linarith [h.branchCap,(Finite.uniform_prices j).2]
  have ht := (h.tests.bounds hr.lo hr.hi).small
  rw [Figures.q,ratio,div_lt_one ha]
  exact ⟨div_pos (mul_pos (mul_pos (by norm_num) hr.lo) h.pos) ha,
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hr.lo.le)).trans_lt ht⟩

end Cut

end C710.NoBLE.Directed.Spatial
