module

public import Insertion.StripBranch

@[expose] public section


/-! C22–C24 and M14–M17, 1175–1205 and 1558–1575. Retain the
new vertex deletion on a mark attached to the outgoing cluster.
If the mark is the previous deleted vertex, no attachment is needed. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical

def pointPrice (c : MarkPrice) (x z : Point) :=
  min 1 (if z = x then c.plain else c.marked z)

theorem prices.point {F : Witness.Family} {c : MarkPrice} (h : prices p F c) (x z : Point) :
    hit p (supportAt F x z) ≤ pointPrice c x z := by
  refine le_min ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) ?_
  unfold supportAt
  split
  · exact h.1
  exact h.2 z

def charged (p : unitInterval) (c : MarkPrice) (q : Node) (v b : Point) :=
  if b ∈ q.old then c.plain else min c.plain
    (∑' z, pointPrice c q.origin z * restricted p (q.block ∪ touch {v}) z b)

theorem side_avoids {q : Node} {u v b : Point} {w : Config}
    (hv : v ∉ side (w \ q.block) q.origin u v) (hb : b ∈ side (w \ q.block) q.origin u v) :
    Conn (w \ (q.block ∪ touch {v})) q.origin b := by
  let C := side (w \ q.block) q.origin u v
  let B := q.block ∪ touch {v}
  refine (follow (P:=fun y => y ∈ C ∧ Conn (w \ B) q.origin y) hb
    ⟨mem_openCluster_self _ _,.rfl⟩ ?_).2
  rintro i j ⟨hi,h⟩ e
  have hj : j ∈ C := Reachable.trans hi (Cut.link e)
  have h₁ : v ≠ i := fun he => hv (show v ∈ C from he.symm ▸ hi)
  have h₂ : v ≠ j := fun he => hv (show v ∈ C from he.symm ▸ hj)
  exact ⟨hj,h.trans (Cut.link ⟨e.1.1,fun hh => hh.elim e.1.2
    (by simp [touch_one,Sym2.mem_iff,h₁,h₂])⟩)⟩

theorem prices.attached (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    {c : MarkPrice} {F : Witness.Family} (h : prices p F c) (q : Node) (u v b : Point) :
    (law p).real (attach q u v b ∩ occurs F) ≤ charged p c q v b := by
  have hc : (law p).real (attach q u v b ∩ occurs F) ≤ c.plain :=
    (measureReal_mono Set.inter_subset_right).trans h.1
  unfold charged
  split
  · exact hc
  rename_i hn
  refine le_min hc ?_
  let B := q.block ∪ touch {v}
  have hu : attach q u v b ∩ occurs F ⊆ occurs F ∩ {w | Conn (w \ B) q.origin b} :=
    fun _ ht => ⟨ht.2,side_avoids ht.1.2.2.1 (ht.1.2.2.2.resolve_right hn)⟩
  apply ((measureReal_mono hu).trans (attach_bound hp hb F B q.origin b)).trans
  have hs : Summable fun z => pointPrice c q.origin z * restricted p B z b := by
    apply (tau_shift hp b).1.of_nonneg_of_le (fun z =>
      mul_nonneg ((hit_nn _ _).trans (h.point _ _)) (res_nn _ _ _ _))
    intro z
    refine (mul_le_of_le_one_left (res_nn _ _ _ _) (min_le_left _ _)).trans ?_
    exact (res_tau p B z b).trans (measureReal_mono fun _ hh => Reachable.symm hh)
  exact (attach_sum hp F B q.origin b).tsum_le_tsum
    (fun z => mul_le_mul_of_nonneg_right (h.point _ _) (res_nn _ _ _ _)) hs

theorem prices.ceiling (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    {c : MarkPrice} {F : Witness.Family} (h : prices p F c) (q : Node) (v b : Point) :
    0 ≤ charged p c q v b ∧ charged p c q v b ≤ c.plain := by
  refine ⟨measureReal_nonneg.trans (h.attached hp hb q 0 v b),?_⟩
  unfold charged
  split
  · exact le_rfl
  exact min_le_left _ _

end C710.NoBLE.Directed.Spatial.Cut.Strip
