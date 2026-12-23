module

public import Insertion.GapArm

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A finite radial majorant before taking the limit over the branching vertex. -/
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
variable {H : Feed}

def Cover (A : Finset Point) (H : Feed) (f : Finset Point → ℕ → Test) :=
  ∀ i u, ∀ a ∈ A, a ≠ next i u →
    Below (H i u a) (fun K _ => f K 0 (next i u-a))

theorem Response.cover (hh : Response p A H s d c) (h : Zone p j) :
    Cover A (nextFeed p A H) (fun K => stepLayer p j s d c (differences K A)) := by
  intro i u a ha hx
  let q := incoming i u
  have ho : q.old = {u} := rfl
  have hn : q.old ≠ ∅ := Set.singleton_ne_empty _
  have hg := split_converges h q a A H
  have he := (tendsto_const_nhds (x:=commonPart p j q a s d c)).add
    (hg.div_const 2)
  refine Below.weaken (Below.outer he ?_) ?_
  · intro K
    apply Below.of_le
    intro L Z
    apply (add_le_add (le_refl _) (div_le_div_of_nonneg_right (hh.split_gap h ho ha K)
      (by norm_num : (0:ℝ) ≤ 2))).trans
    have hf : 0 ≤ commonBase j s d c := by
      have ht := (reduced_nn _ _ _).trans (cube_origin h)
      have hd := hh.dp
      have hs := hh.sp
      have hc := hh.cp
      have hm := mD_nn j
      have hu := mass_nn j
      unfold commonBase
      positivity
    have hr : restricted p q.block q.origin a ≤ puncture p (next i u-a) := by
      rw [← neg_sub a (next i u),puncture_neg]
      exact restrict_open _ _ (Ne.symm hx)
    simp only [commonPart,legCost,totalMass,pairTail,stepLayer,pile,plusPile,
      show q.origin = next i u from rfl,Nat.add_zero,reduce_one,splitBase]
    rw [limb_flip p 2 a (next i u)]
    rw [show q.origin = next i u from rfl] at hr
    linarith only [mul_le_mul_of_nonneg_right hr hf]
  rw [nextFeed,transfer,sum_comm]
  apply (sum_le_sum (s:=A) fun v _ => sum_le_sum (s:=univ) fun k _ =>
    sum_le_sum (s:=A) fun b _ => line_point h hh.nn hn a k v b).trans
  simp only [sum_add_distrib,← sum_div]
  exact add_le_add (hh.common h ho a) le_rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
