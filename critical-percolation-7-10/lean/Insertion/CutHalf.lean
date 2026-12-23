module

public import Insertion.CutBK

@[expose] public section


/-! C21, lines 1159–1173. Keep the exact ordered repulsive event.
The mark can be any one fixed bond for each direction. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness

theorem joined_mem {F G : Family} {w : Config} :
    w ∈ occurs (join F G) ↔ ∃ a ∈ F, ∃ b ∈ G, Disjoint a b ∧
      (a : Config) ⊆ w ∧ (b : Config) ⊆ w := by
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,hd,rfl⟩,ht⟩
    exact ⟨a,ha,b,hb,hd,fun _ h => (ht (mem_union_left _ h)).1,
      fun _ h => (ht (mem_union_right _ h)).1⟩
  rintro ⟨a,ha,b,hb,hd,hf,hg⟩
  exact ⟨_,⟨a,ha,b,hb,hd,rfl⟩,fun _ h => ⟨(mem_union.mp h).elim (@hf _) (@hg _),Set.mem_univ _⟩⟩

def ind (A : Event) := A.indicator (fun _ => (1:ℝ))

theorem count (p : unitInterval) {A : Event} {B : Dir → Event}
    (ha : MeasurableSet A) (hb : ∀ i, MeasurableSet (B i))
    (h : ∀ w ∈ A, ∃ i j, i ≠ j ∧ w ∈ B i ∧ w ∈ B j) :
    2*(law p).real A ≤ ∑ i, (law p).real (B i) := by
  have hi (i) : Integrable (ind (B i)) (law p) := (integrable_const _).indicator (hb i)
  have hx (w : Config) : 2 * ind A w ≤ ∑ i, ind (B i) w := by
    have hn (i) : 0 ≤ ind (B i) w := Set.indicator_nonneg (fun _ _ => zero_le_one) w
    by_cases hw : w ∈ A
    · obtain ⟨i,j,hne,hu,hv⟩ := h w hw
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun i => ind (B i) w)
        (subset_univ {i,j}) (fun i _ _ => hn i))
      norm_num [sum_pair hne,ind,hw,hu,hv]
    simpa [ind,hw] using (sum_nonneg (s:=univ) fun i _ => hn i)
  have he := integral_mono (((integrable_const _).indicator ha).const_mul 2)
    (integrable_finsetSum univ (fun i _ => hi i)) hx
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at he
  simpa only [ind,integral_indicator_const _ ha,fun i => integral_indicator_const (1:ℝ) (hb i)
    (μ:=law p),smul_eq_mul,mul_one] using he

theorem twice (p : unitInterval) (E : Dir → Bond) (F : Dir → Family)
    (h : ∀ i, ∀ a ∈ F i, E i ∈ a) :
    2*(law p).real (occurs (join (⋃ i, F i) (⋃ i, F i))) ≤
      ∑ i, (law p).real (occurs (join (F i) (⋃ j, F j))) := by
  apply count p (measurable _) (fun _ => measurable _)
  intro w hw
  obtain ⟨a,ha,b,hb,hd,hf,hg⟩ := joined_mem.mp hw
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  exact ⟨i,j,by rintro rfl; exact Finset.disjoint_left.mp hd (h i _ hi) (h i _ hj),
    joined_mem.mpr ⟨a,hi,b,hb,hd,hf,hg⟩,joined_mem.mpr ⟨b,hj,a,ha,hd.symm,hg,hf⟩⟩

end Witness

end C710.NoBLE.Directed.Spatial.Cut
