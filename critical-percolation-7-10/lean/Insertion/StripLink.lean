module

public import Insertion.StripAttach

@[expose] public section


/-! M14–M19 (1558–1575). For each fixed exiting bond and new
mark, sum out the actual finite cluster. A previous deleted vertex
may be the new mark. A return to the initial site cannot be a
noninitial exit. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped Classical

def admissibleNode (q : Node) :=
  (q.old = ∅ → ∃ a, q.via = {a}) ∧ (q.old ≠ ∅ → q.origin ∉ q.via)

theorem after_valid (q : Node) (k : Index) (hn : P p q k ≠ 0) : admissibleNode (after q k) := by
  rcases k with ⟨i,u,C⟩
  have hw : (closed q.block q.via q.origin u (next i u) C).Nonempty := by
    by_contra hh
    apply hn
    change (p:ℝ)*(law p).real (closed q.block q.via q.origin u (next i u) C) = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hh,measureReal_empty,mul_zero]
  obtain ⟨w,hb,_,hv,_⟩ := hw
  exact ⟨fun h => False.elim (Set.singleton_ne_empty u h),
    fun _ h => h.elim hv (fun b => hb (q.includes ⟨next i u,b,by simp⟩))⟩

def attach (q : Node) (u v b : Point) : Event :=
  {w | (q.old = ∅ ∨ u ≠ q.origin) ∧ s(u,v) ∉ q.block ∧
    v ∉ side (w \ q.block) q.origin u v ∧ (b ∈ side (w \ q.block) q.origin u v ∨ b ∈ q.old)}

theorem attach_meas (q : Node) (u v b : Point) : MeasurableSet (attach q u v b) := by
  have hm (a) : Measurable (fun w => a ∈ side (w \ q.block) q.origin u v) :=
    (measurable_set_mem a).comp (side_meas _ _ _ _)
  exact (measurable_const.and (measurable_const.and
    ((hm v).not.and ((hm b).or measurable_const)))).setOf

theorem attach_closed {q : Node} (hq : admissibleNode q) {u v b : Point} {C : Cluster}
    (hb : b ∈ (C : Vert) ∪ q.old) :
    closed q.block q.via q.origin u v C ⊆ attach q u v b ∩ stop q.block q.via q.origin u := by
  rintro w ⟨hw,hu,hv,hc,he⟩
  rw [← hc] at hu hv hb
  have ht := (early_drop hu hv).mp he
  refine ⟨⟨or_iff_not_imp_left.mpr ?_,hw,hv,hb⟩,ht⟩
  intro h e
  subst u
  exact (ht.1.2.resolve_left (hq.2 h)) .rfl

def link (p : unitInterval) (q : Node) (a : Point) (i : Dir) (u b : Point) : ℝ :=
  let E := attach q u (next i u) b
  (p:ℝ) * if q.old = ∅ then (law p).real (E ∩ stop q.block {a} q.origin u)
    else jointPrice p q u a E

theorem link_nn (p : unitInterval) (q : Node) (a : Point) (i : Dir) (u b : Point) :
    0 ≤ link p q a i u b := by
  apply mul_nonneg p.property.1
  split
  · exact measureReal_nonneg
  exact add_nonneg measureReal_nonneg (div_nonneg measureReal_nonneg (by norm_num))

theorem link_bound (hp : p < pc nnSteps) {q : Node} (hq : admissibleNode q)
    {A : Finset Point} (hA : q.via = (A:Vert)) (i : Dir) (u b : Point) :
    (p:ℝ)*(law p).real (attach q u (next i u) b ∩ stop q.block q.via q.origin u)
      ≤ ∑ a ∈ A, link p q a i u b := by
  by_cases h : q.old = ∅
  · obtain ⟨a,ha⟩ := hq.1 h
    have he : A = {a} := Finset.coe_injective (by rw [← hA,ha,coe_singleton])
    simp only [he,sum_singleton,link,ite_eq_left h,ha,le_refl]
  simp only [link,ite_eq_right h,← mul_sum]
  exact mul_le_mul_of_nonneg_left (joint_bound hp q u hA (attach_meas _ _ _ _)) p.property.1

theorem links (hp : p < pc nnSteps) {q : Node} (hq : admissibleNode q)
    {A : Finset Point} (hA : q.via = (A:Vert)) (i : Dir) (u b : Point) (I : Finset Cluster) :
    (∑ C ∈ I, if b ∈ (C : Vert) ∪ q.old then P p q (i,u,C) else 0) ≤
      ∑ a ∈ A, link p q a i u b := by
  let v := next i u
  let F := fun C : Cluster => if b ∈ (C : Vert) ∪ q.old then
    closed q.block q.via q.origin u v C else ∅
  have hs (C) : F C ⊆ closed q.block q.via q.origin u v C := by
    unfold F; split; exact Set.Subset.rfl; exact Set.empty_subset _
  have hd : Pairwise (fun C D => Disjoint (F C) (F D)) := fun C D h =>
    (closed_disjoint _ _ _ _ _ h).mono (hs _) (hs _)
  have hm (C) : MeasurableSet (F C) := by
    unfold F; split; exact closed_meas _ _ _ _ _ _; exact MeasurableSet.empty
  have hu : (⋃ C, F C) ⊆ attach q u v b ∩ stop q.block q.via q.origin u := by
    refine Set.iUnion_subset fun C => ?_
    unfold F
    split
    · exact attach_closed hq (by assumption)
    exact Set.empty_subset _
  have ht := (disjoint_sum p hm hd).mul_left (p:ℝ)
  apply le_trans _ (link_bound hp hq hA i u b)
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono hu) p.property.1)
  have he (C : Cluster) : (if b ∈ (C : Vert) ∪ q.old then P p q (i,u,C) else 0) =
      (p:ℝ)*(law p).real (F C) := by
    unfold F; split; rfl; simp
  simp only [he]
  exact (ht.summable.sum_le_tsum _ fun _ _ => mul_nonneg p.property.1 measureReal_nonneg).trans_eq
    ht.tsum_eq

end C710.NoBLE.Directed.Spatial.Cut.Strip
