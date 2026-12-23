module

public import Insertion.CutLast

@[expose] public section


/-! M14–M17, lines 1159–1183 and 1558–1575. Split each arm at a
prescribed vertex. The inequalities below use the original history
weights, including the extra term of directed order one. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Last
variable {x y : Point} {w : Config} {A : Vert}

theorem meets (a : (openGraph w).Walk x y) (h : ∀ z ∈ a.support, z ∉ A) :
    Conn (off w A) x y := by
  induction a with
  | nil => exact .rfl
  | @cons x z y e a ih =>
    rw [SimpleGraph.Walk.support_cons] at h
    have hx := h x (by simp)
    have hz := h z (List.mem_cons_of_mem x a.start_mem_support)
    have he : s(x,z) ∈ off w A := ⟨((openGraph_adj _ _ _).mp e).1,
      by simp [touch,Sym2.mem_iff,and_or_left,exists_or,hx,hz]⟩
    exact (link he).trans (ih fun i hi => h i (List.mem_cons_of_mem x hi))

theorem split_arm (h : Through w A x y) :
    ∃ z ∈ A, w ∈ Tails.separated x z z y := by
  obtain ⟨a,ha⟩ := h.1.exists_isPath
  have hh : ∃ z ∈ a.support, z ∈ A := by
    by_contra! hn
    exact h.2.elim (hn _ a.start_mem_support) fun t => t (meets a hn)
  obtain ⟨z,hz,ht⟩ := hh
  obtain ⟨hf,hf'⟩ := Tails.witness (a.takeUntil z hz)
  obtain ⟨hg,hg'⟩ := Tails.witness (a.dropUntil z hz)
  refine ⟨z,ht,_,_,Finset.disjoint_left.mpr ?_,hf,hg,hf',hg'⟩
  intro e he he'
  exact ha.isTrail.disjoint_edges_takeUntil_dropUntil hz
    (List.mem_toFinset.mp he) (List.mem_toFinset.mp he')

theorem two_hits (h : w ∈ paths A x y) :
    ∃ (v a b : Point) (E F G : Finset Bond), a ∈ A ∧ b ∈ A ∧
      (E : Config) ⊆ w ∧ (F : Config) ⊆ w \ E ∧ (G : Config) ⊆ w \ E ∧
      Disjoint F G ∧ Conn ↑E x v ∧
      ↑F ∈ Tails.separated v a a y ∧ ↑G ∈ Tails.separated v b b y := by
  obtain ⟨v,E,F,G,he,hf,hg,hd,hc,hr,hs⟩ := h
  obtain ⟨a,ha,hu⟩ := split_arm hr
  obtain ⟨b,hb,ht⟩ := split_arm hs
  exact ⟨v,a,b,E,F,G,ha,hb,he,hf,hg,hd,hc,hu,ht⟩

def event (q : Node) (y : Point) : Event := {w | w \ q.block ∈ paths q.via q.origin y}

theorem entry_le (hp : p < pc nnSteps) (q : Node) (y : Point) :
    X p q y ≤ (law p).real (event q y) := by
  simp only [X,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_finite hp y] with w hw
  intro h
  exact paths_of_early (hw.subset fun _ t => extend Set.sdiff_subset t) h

def price (b : Batch p) (y : Point) :=
  ∑' a, b.w a * (law p).real (event (b.state a) y)

theorem stop_le (hp : p < pc nnSteps) (b : Batch p) (y : Point) :
    b.stopAt y ≤ price b y := by
  have hs := b.bounded (f:=fun a => (law p).real (event (b.state a) y))
    (fun _ => measureReal_nonneg) fun _ =>
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact (b.stop_sum y).tsum_le_tsum
    (fun a => mul_le_mul_of_nonneg_left (entry_le hp _ _) (b.pos a)) hs

theorem both (hp : p < pc nnSteps) (n : ℕ) (i : Dir) (y : Point) :
    |(actual hp (n+1)).xi.fn y| ≤ price (tree hp none (n+1)) y ∧
    |((actual hp (n+1)).directed i).fn y| ≤ price (tree hp (some i) (n+1)) y := by
  rw [abs_xi,abs_directed,show (unitAt (n+1)).fn y = 0 by simp [unitAt,K.delta,atom],sub_zero]
  exact ⟨stop_le hp _ _,stop_le hp _ _⟩

end Last

end C710.NoBLE.Directed.Spatial.Cut
