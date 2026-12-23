module

public import Insertion.CutCovariance
public import Insertion.CutOrders

@[expose] public section


/-! N29, lines 749–750. Transport complete finite pivot histories. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

namespace Motion

variable (g : Motion)

variable {p : unitInterval}

def Related (b c : Batch p) := ∃ e : b.path ≃ c.path,
  (∀ a, c.w (e a) = b.w a) ∧ ∀ a, g.Nodes (b.state a) (c.state (e a))

theorem extra (hp : p < pc nnSteps) (i : Dir) :
    g.Related (Batch.extra hp i) (Batch.extra hp (g.dir i)) := by
  refine ⟨g.clusters,fun C => ?_,fun C => ?_⟩
  · have h := g.root_node.transition p (rev i,0,C)
    change P p root (g.dir (rev i),g.a 0,g.clusters C) = _ at h
    rw [map_zero,g.reverse] at h
    exact h
  have h := g.root_node.after (rev i,0,C)
  change g.Nodes _ (after root (g.dir (rev i),g.a 0,g.clusters C)) at h
  rw [map_zero,g.reverse] at h
  exact h

variable {g} {b c d f : Batch p}

theorem Related.grow (h : g.Related b c) (hp : p < pc nnSteps) :
    g.Related (b.grow hp) (c.grow hp) := by
  obtain ⟨e,he,hq⟩ := h
  refine ⟨Equiv.prodCongr e g.index,?_,fun t => (hq t.1).after t.2⟩
  rintro ⟨a,k⟩
  exact congrArg₂ (· * ·) (he a) ((hq a).transition p k)

theorem Related.together (h : g.Related b c) (hf : g.Related d f) :
    g.Related (b.together d) (c.together f) := by
  obtain ⟨e,he,hq⟩ := h
  obtain ⟨u,hu,hr⟩ := hf
  refine ⟨Equiv.sumCongr e u,?_,?_⟩
  · rintro (a|a)
    · exact he a
    exact hu a
  · rintro (a|a)
    · exact hq a
    exact hr a

theorem Related.stop (h : g.Related b c) (y : Point) :
    c.stopAt (g.a y) = b.stopAt y := by
  obtain ⟨e,he,hq⟩ := h
  unfold Batch.stopAt
  rw [← e.tsum_eq]
  exact tsum_congr fun a => congrArg₂ (· * ·) (he a) ((hq a).stopped p y)

theorem Related.exit (h : g.Related b c) (i : Dir) (y : Point) :
    c.exitAt (g.dir i) (g.a y) = b.exitAt i y := by
  obtain ⟨e,he,hq⟩ := h
  unfold Batch.exitAt
  rw [← e.tsum_eq]
  refine tsum_congr fun a => congrArg₂ (· * ·) (he a) ?_
  unfold Batch.entry
  rw [← g.clusters.tsum_eq]
  exact tsum_congr fun C => (hq a).transition p (i,y,C)

theorem root_history (g : Motion) (hp : p < pc nnSteps) (n : ℕ) :
    g.Related (tree hp none n) (tree hp none n) := by
  induction n with
  | zero => exact ⟨Equiv.refl Unit,fun _ => rfl,fun _ => g.root_node⟩
  | succ n ih =>
    have he : tree hp none (n+1) = (tree hp none n).grow hp := by rw [tree]; simp
    rw [he]
    exact ih.grow hp

theorem branch_history (g : Motion) (hp : p < pc nnSteps) (i : Dir) (n : ℕ) :
    g.Related (tree hp (some i) n) (tree hp (some (g.dir i)) n) := by
  induction n with
  | zero => exact ⟨Equiv.refl Unit,fun _ => rfl,fun _ => g.start_node i⟩
  | succ n ih =>
    cases n with
    | zero => exact (ih.grow hp).together (g.extra hp i)
    | succ n =>
      rw [grow_succ,grow_succ]
      exact ih.grow hp

end Motion

end Cut

end C710.NoBLE.Directed.Spatial
