module

public import Insertion.ChainBranch

@[expose] public section


/-! M17–M19 (1159–1205, 1571–1575). Pass to the limit in
the split vertex before summing further transitions. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open Filter Topology
variable {A : Finset Point} {H : Feed} {s d c : ℝ}

def splitTotal (p : unitInterval) (A : Finset Point) (H : Feed) (q : Node) (a : Point) :=
  ∑ u ∈ A, ∑ i, ∑ b ∈ A, if b = next i u then 0 else
    (p:ℝ) * splitCost p q a u (next i u) b * H i u b

theorem split_price_nn (h : Zone p j) (q : Node) (a u v b t : Point) :
    0 ≤ viaSplit p q a u v b t :=
  measureReal_nonneg.trans (split_cap h.sub h.half q a u v b t).1

theorem split_lims (h : Zone p j) (q : Node) (a u v b : Point) :
    Tendsto (fun S : Finset Point => ∑ t ∈ S, viaSplit p q a u v b t) atTop
      (𝓝 (splitCost p q a u v b)) :=
  ((fork_sum h.sub (tagged q a) u a).of_nonneg_of_le (split_price_nn h q a u v b)
    (fun t => (split_cap h.sub h.half q a u v b t).2)).hasSum

theorem split_converges (h : Zone p j) (q : Node) (a : Point) (A : Finset Point) (H : Feed) :
    Tendsto (fun S : Finset Point => ∑ t ∈ S, ∑ u ∈ A, splitSource p A H q a u t) atTop
      (𝓝 (splitTotal p A H q a)) := by
  have ht (u : Point) (i : Dir) (b : Point) :
      Tendsto (fun S : Finset Point => ∑ t ∈ S, if b = next i u then 0 else
        (p:ℝ) * viaSplit p q a u (next i u) b t * H i u b) atTop
        (𝓝 (if b = next i u then 0 else (p:ℝ)*splitCost p q a u (next i u) b * H i u b)) := by
    by_cases he : b = next i u
    · simp [he]
    simp only [ite_eq_right he,← sum_mul,← mul_sum]
    exact ((split_lims h q a u _ b).const_mul _).mul_const _
  have he := tendsto_finsetSum A fun u _ => tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum A fun b _ => ht u i b
  apply he.congr'
  filter_upwards with S
  rw [sum_comm (s:=S)]
  refine sum_congr rfl fun u _ => ?_
  unfold splitSource
  rw [sum_comm (s:=S)]
  exact sum_congr rfl fun i _ => sum_comm

theorem Response.split_total (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a : Point) :
    splitTotal p A H q a ≤
      legCost s d c (totalMass p (a-q.origin)) (totalMarks p j (a-q.origin)) :=
  le_of_tendsto' (split_converges h q a A H) (hh.split_finite h ho a)

end C710.NoBLE.Directed.Spatial.Cut.Strip
