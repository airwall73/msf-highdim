module

public import Insertion.StripLeave

@[expose] public section


/-! M14–M17, 1159–1205 and 1558–1575. Price a transition by
ordinary connections with prescribed deletions and a root double
event. At the initial deleted bond the through set is a singleton,
so there is no distinct-arm term. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical ENNReal

def viaSplit (p : unitInterval) (q : Node) (a u v b t : Point) :=
  if u ≠ a ∧ t ≠ a ∧ t ≠ u then charged p (splitLine p q u a t) q v b else 0

theorem split_cap (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (q : Node) (a u v b t : Point) :
    (law p).real (attach q u v b ∩ markedEvent (tagged q a) u a t) ≤ viaSplit p q a u v b t ∧
      viaSplit p q a u v b t ≤ forkTerm p (tagged q a) u a t := by
  have h := prices.split hb q u a t
  have he : (tagged q a).via = {a} := rfl
  simp only [viaSplit,forkTerm,markedEvent,he,Set.mem_singleton_iff]
  split
  · exact ⟨h.attached hp hb _ _ _ _,(h.ceiling hp hb _ _ _).2⟩
  simp

def splitCost (p : unitInterval) (q : Node) (a u v b : Point) :=
  ∑' t, viaSplit p q a u v b t

theorem two_mark_cost (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (q : Node) (a u v b : Point) :
    (law p).real (attach q u v b ∩ armHit q u a) ≤ splitCost p q a u v b := by
  have hc := split_cap hp hb q a u v b
  have hn (t) : 0 ≤ viaSplit p q a u v b t := measureReal_nonneg.trans (hc t).1
  have hs := (fork_sum hp (tagged q a) u a).of_nonneg_of_le hn fun t => (hc t).2
  rw [splitCost,← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_tsum_of_nonneg hn hs,
    armHit,markedAt,Set.inter_iUnion]
  apply (measure_iUnion_le _).trans
  refine ENNReal.tsum_le_tsum fun t => ?_
  have h := ENNReal.ofReal_le_ofReal (hc t).1
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

theorem single_common (hp : p < pc nnSteps) (q : Node) (a u : Point) :
    stop q.block {a} q.origin u ≤ᵐ[law p] firstHit q u a := by
  filter_upwards [marks hp (tagged q a) u] with w hw
  intro h
  by_cases hs : w ∈ shared (tagged q a) u
  · obtain ⟨t,ht,hf⟩ := Set.mem_iUnion₂.mp hs
    have he : t = a := ht
    subst t
    exact hf
  obtain ⟨t,ht,r,hr,hd,_⟩ := hw ⟨h,hs⟩
  exact False.elim (hd ((show t = a from ht).trans (show r = a from hr).symm))

def markedCost (p : unitInterval) (q : Node) (a u v b : Point) :=
  if q.old = ∅ ∧ a = q.origin then charged p (twinLine p a u) q v b else
    charged p (commonLine p q a u) q v b +
    if q.old = ∅ then 0 else splitCost p q a u v b/2

theorem transition_cost (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (q : Node) (a u v b : Point) :
    (if q.old = ∅ then (law p).real (attach q u v b ∩ stop q.block {a} q.origin u)
      else jointPrice p q u a (attach q u v b)) ≤ markedCost p q a u v b := by
  have hc := (prices.common hb q a u).attached hp hb q u v b
  by_cases ho : q.old = ∅
  · by_cases ha : a = q.origin
    · subst a
      simp only [markedCost,ho,true_and,ite_true]
      apply le_trans _ ((prices.double hb q.origin u).attached hp hb q u v b)
      refine measureReal_mono ?_
      rintro w ⟨h₁,h₂⟩
      obtain ⟨A,B,hd,ht,hs,hx,hy⟩ := Flow.pair
        (show Early (w \ q.block) {q.origin} q.origin u from h₂)
      exact ⟨h₁,_,two_paths hd hx hy,fun _ h => ⟨(mem_union.mp h).elim
        (fun t => (ht t).1) (fun t => (hs t).1),Set.mem_univ _⟩⟩
    simp only [markedCost,ho,ha,and_false,ite_true,ite_false,add_zero]
    apply le_trans _ hc
    rw [measureReal_def,measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [single_common hp q a u] with w h
    exact fun ht => ⟨ht.1,h ht.2⟩
  simp only [markedCost,ho,false_and,ite_false,jointPrice]
  exact add_le_add hc (div_le_div_of_nonneg_right (two_mark_cost hp hb _ _ _ _ _) (by norm_num))

end C710.NoBLE.Directed.Spatial.Cut.Strip
