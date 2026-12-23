module

public import Insertion.StripAccount
public import Insertion.StripSlice

@[expose] public section


/-! M14–M16 (1558–1569). Partition the actual order-one histories.
The part at a nonzero first cut remains a stopped probability.
At the zero cut, remove all configurations with a common visit. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def missing (p : unitInterval) (i : Dir) (y : Point) :=
  ∑' C, zeroCut p (rev i) C * (law p).real (remainder (cut i C) y)

theorem first_slice (hp : p < pc nnSteps) (i : Dir) (y : Point) :
    slice hp 0 i y ≤ sharedPart p i y + missing p i y := by
  have hs := any_sum hp (fun C => shared (cut i C) y) i
  have hr := any_sum hp (fun C => remainder (cut i C) y) i
  rw [slice_eq,sharedPart,missing,← hs.tsum_add hr]
  apply (Plaquette.slice_sum hp i y).tsum_le_tsum _ (hs.add hr)
  intro C
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (split_stop p _ _) (weight_nonneg _ _ _ _ _)

def awayCut (p : unitInterval) (y : Point) (k : Index) :=
  if k.2.1 = 0 then 0 else P p root k * X p (after root k) y

theorem nonzero_cut (hp : p < pc nnSteps) (y : Point) :
    |(actual hp 1).xi.fn y| = (∑ i, slice hp 0 i y) + ∑' k, awayCut p y k := by
  let f := fun k : Index => P p root k * X p (after root k) y
  have hs : Summable f := future_sum hp 0 root y
  have hn (k : Index) : 0 ≤ f k := mul_nonneg (weight_nonneg _ _ _ _ _) measureReal_nonneg
  let g := fun k : Index => if k.2.1 = 0 then f k else 0
  have hg : Summable g := hs.of_nonneg_of_le (fun k => by
    unfold g; split; exact hn _; exact le_rfl) (fun k => by
    unfold g; split; exact le_rfl; exact hn _)
  have he : awayCut p y = f-g := by
    funext k
    simp only [awayCut,Pi.sub_apply,g,f]
    split <;> ring
  have hv : (∑' k, g k) = ∑ i, slice hp 0 i y := by
    rw [hg.tsum_prod,tsum_fintype,← Equiv.sum_comp flip (fun i =>
      ∑' t : Point × Cluster, g (i,t))]
    refine sum_congr rfl fun i _ => ?_
    rw [slice_eq,show flip i = rev i from rfl,(hg.prod_factor _).tsum_prod]
    rw [tsum_eq_single (0:Point) (fun u hu => by simp [g,hu])]
    simp only [g,ite_eq_left rfl]
    rfl
  rw [future_origin,he]
  simp only [Pi.sub_apply,hs.tsum_sub hg,hv]
  change (∑' k, f k) = _
  abel

def rootRest (p : unitInterval) (y : Point) :=
  (∑ i, missing p i y) + ∑' k, awayCut p y k

def branchRest (p : unitInterval) (i : Dir) (y : Point) :=
  missing p i y + future p 1 (start i) y

theorem split_root (hp : p < pc nnSteps) (y : Point) :
    |(actual hp 1).xi.fn y| ≤ (∑ i, sharedPart p i y) + rootRest p y := by
  rw [nonzero_cut hp,rootRest,← add_assoc,← sum_add_distrib]
  exact add_le_add (sum_le_sum fun i _ => first_slice hp i y) le_rfl

theorem split_branch (hp : p < pc nnSteps) (i : Dir) (y : Point) :
    |((actual hp 1).directed i).fn y| ≤ sharedPart p i y + branchRest p i y := by
  rw [future_directed hp 0,branchRest,← add_assoc,add_comm (future p 1 _ _)]
  exact add_le_add (first_slice hp i y) le_rfl
end C710.NoBLE.Directed.Spatial.Cut.Strip
