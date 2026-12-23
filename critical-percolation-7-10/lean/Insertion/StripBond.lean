module

public import Insertion.StripWalk

@[expose] public section


/-! C02, C09 and C21 (1058–1069, 1091–1108, 1159–1173).
Expose a single bond of a disjoint witness. Preserve the incoming
bond deletion in the next connection. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def cost (p : unitInterval) (F G : Witness.Family) := (law p).real (occurs (Witness.join F G))
def hit (p : unitInterval) (F : Witness.Family) := (law p).real (occurs F)
def leg (a : Point) (i : Dir) (x : Point) : Witness.Family :=
  {b | s(a-edge i,a) ∉ b ∧ Conn ↑b a x}
def arc (a : Point) (i : Dir) (x : Point) : Witness.Family :=
  {b | s(a,a+edge i) ∈ b ∧ Conn (drop ↑b a (a+edge i)) (a+edge i) x}

variable {a x : Point} {b : Finset Bond} {i : Dir}

theorem leg_le (p : unitInterval) (a : Point) (i : Dir) (x : Point) :
    hit p (leg a i x) ≤ tau nnSteps p (x-a) := by
  rw [← translate nn p a x]
  exact measureReal_mono fun _ ⟨_,h,g⟩ => extend (fun _ ht => (g ht).1) h.2

theorem swap_cost (p : unitInterval) (F G : Witness.Family) : cost p F G = cost p G F := by
  have he : Witness.join F G = Witness.join G F := by
    ext k
    constructor <;> rintro ⟨a,ha,b,hb,hd,rfl⟩ <;> exact ⟨b,hb,a,ha,hd.symm,union_comm _ _⟩
  unfold cost
  rw [he]

theorem first_open (hp : (p:ℝ) ≤ 1/2) (F : Witness.Family) :
    cost p (arc a i x) F ≤ (p:ℝ)*cost p (leg (a+edge i) i x) F := by
  let e := s(a,a+edge i)
  let H : Witness.Family := {{e}}
  have he : hit p H ≤ (p:ℝ) := by
    apply le_trans _ (prob_le p e)
    refine measureReal_mono ?_
    rintro w ⟨A,hA,h⟩
    have eq : A = {e} := hA
    exact (h (eq.symm ▸ mem_singleton_self e)).1
  have hs : occurs (Witness.join (arc a i x) F) ⊆
      occurs (Witness.join H (Witness.join (leg (a+edge i) i x) F)) := by
    intro w hw
    obtain ⟨A,hA,B,hB,hd,ha,hb⟩ := joined_mem.mp hw
    have hh : e ∈ A := hA.1
    have hL : A.erase e ∈ leg (a+edge i) i x := by
      refine ⟨by rw [add_sub_cancel_right]; exact notMem_erase _ _,?_⟩
      rw [coe_erase]
      exact hA.2
    refine joined_mem.mpr ⟨{e},rfl,_,⟨_,hL,B,hB,hd.mono_left (erase_subset _ _),rfl⟩,
      ?_,by rw [coe_singleton]; exact Set.singleton_subset_iff.mpr (ha hh),?_⟩
    · exact Finset.disjoint_singleton_left.mpr (fun h =>
        (mem_union.mp h).elim (notMem_erase _ _) (Finset.disjoint_left.mp hd hh))
    exact fun _ h => (mem_union.mp h).elim (fun ht => ha (mem_erase.mp ht).2) (fun ht => hb ht)
  exact (measureReal_mono hs).trans ((bk hp _ _).trans
    (mul_le_mul_of_nonneg_right he measureReal_nonneg))

theorem depart (ha : a ≠ x) (hb : (b : Config) ⊆ (graph nnSteps).edgeSet)
    (h : Conn ↑b a x) : ∃ k, b ∈ arc a k x := by
  obtain ⟨q,hq⟩ := h.exists_isPath
  cases q with
  | nil => exact (ha rfl).elim
  | @cons u v y e q =>
    have he := ((openGraph_adj _ _ _).mp e).1
    have hs := (graph_adj nn.nonzero nn.symmetric _ _).mp ((graph nnSteps).mem_edgeSet.mp (hb he))
    obtain ⟨k,hk⟩ := Motion.edge_range hs
    have hv : a + edge k = v := by rw [hk]; abel
    have hn := hq.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons,List.nodup_cons] at hn
    refine ⟨k,?_⟩
    unfold arc
    rw [hv]
    refine ⟨he,⟨q.transfer _ ?_⟩⟩
    intro t ht
    have hh := q.edges_subset_edgeSet ht
    rw [openGraph,SimpleGraph.edgeSet_fromEdgeSet] at hh ⊢
    exact ⟨⟨hh.1,fun heq => hn.1 (Set.mem_singleton_iff.mp heq ▸ ht)⟩,hh.2⟩

theorem advance (hp : (p:ℝ) ≤ 1/2) (ha : a ≠ x) (i : Dir) (F : Witness.Family) :
    cost p (leg a i x) F ≤
      (p:ℝ)*∑ k ∈ univ.erase (rev i), cost p (leg (a+edge k) k x) F := by
  let U := univ.erase (rev i)
  let A := fun k => occurs (Witness.join (arc a k x) F)
  have hs : occurs (Witness.join (leg a i x) F) ≤ᵐ[law p] ⋃ k ∈ U, A k := by
    filter_upwards [ae_edges p] with w hw
    intro ht
    obtain ⟨b,hb,c,hc,hd,hs,hr⟩ := joined_mem.mp ht
    obtain ⟨k,hk⟩ := depart ha (hs.trans hw) hb.2
    have hn : k ≠ rev i := by
      rintro rfl
      have he := hk.1
      rw [opposite,← sub_eq_add_neg,Sym2.eq_swap] at he
      exact hb.1 he
    exact Set.mem_biUnion (mem_erase.mpr ⟨hn,mem_univ _⟩ : k ∈ U)
      (joined_mem.mpr ⟨b,hk,c,hc,hd,hs,hr⟩)
  have ht : cost p (leg a i x) F ≤ (law p).real (⋃ k ∈ U, A k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  rw [mul_sum]
  exact ht.trans ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun k _ => first_open hp F))

end C710.NoBLE.Directed.Spatial.Cut.Strip
