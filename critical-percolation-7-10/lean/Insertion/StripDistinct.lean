module

public import Insertion.StripMeeting

@[expose] public section


/-! M14–M19 (1159–1173, 1558–1575). Every uncharged terminal
event uses different vertices of the through set, with the endpoint
outside that set. Keep the existing block on all three witnesses. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def separate (q : Node) (y : Point) : Event :=
  {w | y ∉ q.via ∧ ∃ (v a b : Point) (E F G : Finset Bond), a ∈ q.via ∧ b ∈ q.via ∧ a ≠ b ∧
    (E:Config) ⊆ w \ q.block ∧ (F:Config) ⊆ (w \ q.block) \ E ∧
    (G:Config) ⊆ (w \ q.block) \ E ∧ Disjoint F G ∧ Conn ↑E q.origin v ∧
    (F:Config) ∈ Tails.separated v a a y ∧ (G:Config) ∈ Tails.separated v b b y}

theorem visits (hp : p < pc nnSteps) (q : Node) (y : Point) :
    remainder q y ≤ᵐ[law p] separate q y := by
  filter_upwards [ae_finite hp y] with w hw
  rintro ⟨hh,hn⟩
  obtain ⟨v,a,b,E,F,G,ha,hb,he,hf,hg,hd,hc,hx,hy⟩ :=
    Last.two_hits (Last.paths_of_early (hw.subset fun _ t => extend Set.sdiff_subset t)
      (show Early (w \ q.block) q.via q.origin y from hh))
  refine ⟨fun ht => hn (joined_end hh ht),v,a,b,E,F,G,ha,hb,?_,he,hf,hg,hd,hc,hx,hy⟩
  rintro rfl
  exact hn (shared_hits ha he hf hg hd hc hx hy)

theorem split_stop (p : unitInterval) (q : Node) (y : Point) :
    X p q y ≤ (law p).real (shared q y) + (law p).real (remainder q y) := by
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono (fun _ h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩)

theorem common_bound (hb : (p:ℝ) ≤ 1/2) (q : Node) {A : Finset Point}
    (ha : q.via = (A:Vert)) (y : Point) :
    (law p).real (shared q y) ≤
      ∑ a ∈ A, (law p).real {w | Conn (w \ q.block) q.origin a} * X p root (y-a) := by
  rw [shared,ha]
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun a _ => common_price hb _ _ _)

def cut (i : Dir) (C : Cluster) := after root (rev i,0,C)

theorem common_first (hb : (p:ℝ) ≤ 1/2) (i : Dir) (C : Cluster) (y : Point) :
    (law p).real (shared (cut i C) y) ≤ ∑ a ∈ C, right p i a * X p root (y-a) := by
  have he : (cut i C).via = (C:Vert) := Set.union_empty _
  apply (common_bound hb _ he y).trans_eq
  refine sum_congr rfl fun a _ => ?_
  simp only [cut,after,next,opposite,sub_neg_eq_add,zero_add]
  rfl

theorem one_vertex (hp : p < pc nnSteps) (q : Node) (a : Point) (ha : q.via = {a})
    (hb : (p:ℝ) ≤ 1/2) (y : Point) :
    X p q y ≤ (law p).real {w | Conn (w \ q.block) q.origin a} * X p root (y-a) := by
  have hr : (law p).real (remainder q y) = 0 := by
    have he : separate q y = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro w ⟨_,_,b,c,_,_,_,hu,hv,hd,_⟩
      rw [ha] at hu hv
      exact hd ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)
    exact le_antisymm ((ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (visits hp q y))).trans_eq
        (by rw [he,measure_empty,ENNReal.toReal_zero])) measureReal_nonneg
  have ht := split_stop p q y
  rw [hr,add_zero] at ht
  apply ht.trans
  simpa only [sum_singleton] using common_bound hb q
    (show q.via = (↑({a}:Finset Point) : Vert) by rw [ha,coe_singleton]) y
end C710.NoBLE.Directed.Spatial.Cut.Strip
