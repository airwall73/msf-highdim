module

public import Insertion.CutProduct
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section


/-! N29, line 749. Countable decomposition under the subcritical law. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open scoped ENNReal
open ProbabilityTheory

abbrev Index := Dir × Point × Cluster
def next (i : Dir) (u : Point) := u - edge i

theorem edge_inj : Function.Injective edge := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have h := congrFun he i
  by_cases h' : i = j
  · subst j
    cases a <;> cases b <;> simp_all [edge]
  · cases a <;> simp [edge,h'] at h

theorem edge_mem (i : Dir) : edge i ∈ nnSteps := by
  rw [nnSteps,← Returns.step_image]
  refine ⟨(i.2,!i.1),Set.mem_univ _,?_⟩
  cases h : i.1 <;> simp_all [Returns.step,edge]

theorem neighbor (i : Dir) (u : Point) : s(u,next i u) ∈ (graph nnSteps).edgeSet := by
  rw [mem_edgeSet,graph_adj nn.nonzero nn.symmetric]
  simpa [next] using nn.symmetric _ (edge_mem i)

theorem choose_dir {u v : Point} (he : s(u,v) ∈ (graph nnSteps).edgeSet) :
    ∃ i, next i u = v := by
  have h := (graph_adj nn.nonzero nn.symmetric v u).mp
    (((graph nnSteps).mem_edgeSet.mp he).symm)
  rw [nnSteps,← Returns.step_image] at h
  obtain ⟨⟨j,b⟩,_,hj⟩ := h
  refine ⟨(!b,j),?_⟩
  have h' : edge (!b,j) = u - v := by cases b <;> simpa [edge,Returns.step] using hj
  rw [next,h',sub_sub_cancel]

theorem tau_shift {p : unitInterval} (hp : p < pc nnSteps) (x : Point) :
    Summable (fun y => (law p).real (connection x y)) ∧
    (∑' y, (law p).real (connection x y)) = chi p := by
  have he : (fun y => (law p).real (connection x y)) =
      tau nnSteps p ∘ (Equiv.subRight x) := funext fun y => Lace.translate nn p x y
  rw [he]
  exact ⟨(Equiv.subRight x).summable_iff.mpr (Bootstrap.nn_sum hp),
    (Equiv.subRight x).tsum_eq (tau nnSteps p)⟩

theorem ae_finite {p : unitInterval} (hp : p < pc nnSteps) (x : Point) :
    ∀ᵐ w ∂law p, (openCluster w x).Finite := by
  apply ae_finite_setOfPred_mem (s := fun y => connection x y)
  have he (y) : law p (connection x y) = ENNReal.ofReal ((law p).real (connection x y)) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) (tau_shift hp x).1]
  exact ENNReal.ofReal_ne_top

theorem disjoint_sum {ι : Type} [Countable ι] (p : unitInterval) {f : ι → Event}
    (hm : ∀ i, MeasurableSet (f i)) (hd : Pairwise (fun i j => Disjoint (f i) (f j))) :
    HasSum (fun i => (law p).real (f i)) ((law p).real (⋃ i, f i)) := by
  have h : ∑' i, law p (f i) ≠ ⊤ := by
    rw [← measure_iUnion hd hm]; exact measure_ne_top _ _
  simp only [measureReal_def,measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq (fun i => measure_ne_top (law p) (f i))]
  exact (ENNReal.summable_toReal h).hasSum

theorem ae_edges (p : unitInterval) : ∀ᵐ w ∂law p, w ⊆ (graph nnSteps).edgeSet :=
  setBernoulli_ae_subset

end Cut

end C710.NoBLE.Directed.Spatial
