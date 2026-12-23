module

public import Insertion.CutProfile

@[expose] public section


/-! M22–M23, lines 1577–1584. Attach one or two improved leading terms to a geometric moment estimate. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

/-- A scalar affine polynomial times a geometric sequence. -/
structure Series where
  c : ℝ
  d : ℝ

namespace Series

def term (s : Series) (q : ℝ) (n : ℕ) := (s.c + (n:ℝ) * s.d) * q^n

def price (s : Series) (q : ℝ) := s.c * (1-q)⁻¹ + s.d * (q/(1-q)^2)

/-- Express the scalar sequence n q^n in the existing polynomial
series basis. These are algebraic parameters of the summation rule,
independent of the percolation diagram data. -/
theorem linear {q : ℝ} (hl : 0 < q) (hu : q < 1) :
    Computed (fun n => (n:ℝ)*q^n) (q/(1-q)^2) := by
  let D : Data := ⟨1,1/2,1/2,0,q,-2/q^2,3/(2*q),0⟩
  have hq : D.q = q := by norm_num [D,Data.q,Data.u]
  have A : D.Q*D.a*D.r/D.u*D.X'*D.I = -2/q := by
    norm_num [D,Data.r,Data.u]
    field_simp
  have B : D.Q*D.a/D.v*(1+D.r*D.X)*D.E = 1/q := by
    norm_num [D,Data.r,Data.v,Data.E]
    ring
  have h := Computed.phi D (hq.symm ▸ hl.le) (hq.symm ▸ hu)
  have he : D.phiTerm = fun n : ℕ => (n:ℝ)*q^n := by
    funext n
    rw [Data.phiTerm,A,B,hq,pow_succ]
    field_simp
    ring
  have hh : D.phiCost = q/(1-q)^2 := by
    rw [Data.phiCost,A,B,hq]
    have := sub_pos.mpr hu
    field_simp
    ring
  rwa [he,hh] at h

variable {s : Series} {q : ℝ}

theorem computed (hl : 0 < q) (hu : q < 1) (hc : 0 ≤ s.c) (hd : 0 ≤ s.d) :
    Computed (s.term q) (s.price q) := by
  have ht := ((Computed.powers hl.le hu).scale hc).add ((linear hl hu).scale hd)
  convert ht using 1
  funext n
  unfold term
  ring
  rfl

def rest (s : Series) (q : ℝ) (N : ℕ) :=
  s.price q - ∑ n ∈ range N, s.term q n

theorem price_orders {N : ℕ} {f : Orders} {low : ℕ → ℝ} {L : ℝ}
    (hs : Computed (s.term q) (s.price q))
    (hh : ∀ n < N, ∀ S : Finset Point, ∑ x ∈ S, f n x ≤ low n)
    (ht : ∀ n ≥ N, ∀ S : Finset Point, ∑ x ∈ S, f n x ≤ s.term q n)
    (hc : (∑ n ∈ range N, low n) + s.rest q N ≤ L) :
    OrderBound f L := by
  let g := fun n => if n < N then low n - s.term q n else 0
  have h : Computed g (∑ n ∈ range N, low n - ∑ n ∈ range N, s.term q n) := by
    apply Computed.table N (fun n hn => ite_eq_right (not_lt.mpr hn))
    rw [← sum_sub_distrib]
    exact le_of_eq (sum_congr rfl fun n hn => ite_eq_left (mem_range.mp hn))
  refine ⟨_,(h.add hs).raise ?_,fun n S => ?_⟩
  · unfold rest at hc
    linarith
  by_cases hn : n < N
  · simpa only [g,ite_eq_left hn,sub_add_cancel] using hh n hn S
  simpa only [g,ite_eq_right hn,zero_add] using ht n (le_of_not_gt hn) S

end Series

end Cut

end C710.NoBLE.Directed.Spatial
