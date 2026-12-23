module

public import Insertion.RapidThird
public import Insertion.RapidPoly

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Turn the two comparisons with downward-rounded matrix entries into both physical bounds. -/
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

namespace Rapid
open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c k l : ℝ}

theorem target {p : unitInterval} {w : Feed} (hw : 0 ≤ w)
    (A S : Finset Point) (n : ℕ) (g : Point) {f : Point → ℝ}
    (hf : ∀ y, f y ≤ transfer A w (output p A (n+1) y)) :
    ∑ y ∈ S, f y * R (y-g) ≤ ((n:ℝ)+2+1/3) * transfer A w (third p A S (n+1) g) := by
  apply (sum_le_sum (s:=S) fun y _ => mul_le_mul_of_nonneg_right (hf y) (R_nn _)).trans
  rw [transfer_sum,← transfer_factor]
  refine transfer_mono hw fun i u _ b _ => ?_
  rw [third,Nat.cast_succ,show (n:ℝ)+1+1+1/3=n+2+1/3 by ring,mul_div_cancel₀ _ (by positivity)]

theorem physical (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (hz : 0 ∈ A) (S : Finset Point) {n : ℕ} (hc : Finite.Down.pays j n = true) :
    (∑ y ∈ S, rootCost p A (n+1) y * R y) ≤ rate j n 2 ∧
    (∑ y ∈ S, directedCost p A (n+1) firstDir y * displaced firstDir y) ≤ rate j n 3 := by
  obtain ⟨ht,hp⟩ := inductive_bound h hw hr ha A S n
  obtain ⟨hm⟩ := ready h hw hr A S n
  have hx := primary h ht hz hm
  have hy := direct ht h hw hz hp hm (pivot_mass h hw hr A S n _)
  obtain ⟨ha,hb⟩ := dominate j n
  obtain ⟨hu,hv⟩ := Finite.Down.both j hc
  refine ⟨hx.trans (ha.trans hu),?_⟩
  apply (target (direct_nn_row h) A S n east (direct_as_transfer h hz (n+1))).trans
  exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)+2+1/3)).trans (hb.trans hv)

theorem order (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hc : Finite.Down.pays j n = true) : TraceAt h.sub j n := by
  have ha' := ha
  intro S
  have hb (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * R y) < rate j n 2 + δ ∧
      (∑ y ∈ S, |((actual h.sub (n+2)).directed firstDir).fn y| * displaced firstDir y) <
        rate j n 3 + δ := by
    obtain ⟨A,⟨_,_,hu,hv⟩,ha⟩ := ((finite_prices h.sub h.half (n+1) S firstDir hd).and
      (eventually_ge_atTop ({0} : Finset Point))).exists
    have hz := ha (mem_singleton_self 0)
    obtain ⟨a,b⟩ := physical h hw hr ha' hz S hc
    exact ⟨hu.trans_le (add_le_add a le_rfl),hv.trans_le (add_le_add b le_rfl)⟩
  constructor
  · change (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * R y) ≤ _
    by_contra! hh
    linarith only [(hb _ (sub_pos.mpr hh)).1]
  by_contra! hh
  linarith only [(hb _ (sub_pos.mpr hh)).2]

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
