module

public import Insertion.CutOrdered
public import Insertion.CutReduced

@[expose] public section


/-! C20 and M13, lines 1156–1173, 1556. The nearest-neighbour
contribution to the order-zero root mass and moment. If the direct
bond is closed, both witnesses must avoid it. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness

def detour (x : Point) : Family := {a | s(0,x) ∉ a ∧ Conn ↑a 0 x}

theorem single_detour (x : Point) : occurs (detour x) = noBond x x := by
  ext w
  constructor
  · rintro ⟨a,⟨he,ha⟩,hs⟩
    exact extend (r:=(a:Config)) (fun e h =>
      ⟨(hs h).1,fun ht => he (Set.mem_singleton_iff.mp ht ▸ h)⟩) ha
  intro h
  obtain ⟨a⟩ := (show Conn (drop w 0 x) 0 x from h)
  obtain ⟨he,ha⟩ := Tails.witness a
  exact ⟨a.edges.toFinset,⟨fun hx => (he hx).2 rfl,ha⟩,
    fun _ ht => ⟨(he ht).1,Set.mem_univ _⟩⟩

theorem blind {F : Family} {e : Bond} (h : ∀ a ∈ F, e ∉ a) :
    DeterminedBy (occurs F) {e}ᶜ := by
  have he : occurs F = seen {e}ᶜ F := by
    ext w
    exact ⟨fun ⟨a,ha,hb⟩ => ⟨a,ha,fun t ht => ⟨(hb ht).1,fun he =>
      h a ha (Set.mem_singleton_iff.mp he ▸ ht)⟩⟩,
      fun ⟨a,ha,hb⟩ => ⟨a,ha,fun t ht => ⟨(hb ht).1,Set.mem_univ _⟩⟩⟩
  rw [he]
  exact local_seen _ _

theorem peel (p : unitInterval) {e : Bond} (he : e ∈ (graph nnSteps).edgeSet)
    {F : Family} (h : ∀ a ∈ F, e ∉ a) :
    (law p).real (cylinder e ∩ occurs F) = (p:ℝ)*(law p).real (occurs F) := by
  have hc : DeterminedBy (cylinder e) {e} := by
    rw [determinedBy_iff]
    intro w r hx
    simpa [cylinder] using Set.ext_iff.mp hx e
  unfold law bondLaw
  rw [bondPercolation_real_inter_of_disjoint _ _ disjoint_compl_right hc
    (blind h) (measurableSet_mem _) (measurable F)]
  unfold cylinder
  rw [bondPercolation_cylinder _ _ he]

theorem off_price (p : unitInterval) {e : Bond} (he : e ∈ (graph nnSteps).edgeSet)
    {F : Family} (h : ∀ a ∈ F, e ∉ a) :
    (law p).real ((occurs F) \ cylinder e) = (1-(p:ℝ))*(law p).real (occurs F) := by
  have hm : MeasurableSet (cylinder e) := measurableSet_mem _
  have hs : (occurs F) \ cylinder e = occurs F \ (cylinder e ∩ occurs F) := by
    ext w
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  rw [hs,measureReal_sdiff Set.inter_subset_right (hm.inter (measurable F)),peel p he h]
  ring

theorem adjacent (hp : p < pc nnSteps) (h : (p:ℝ) ≤ 1/2) (i : Dir) :
    (law p).real (doubleEvent (edge i)) ≤ (p:ℝ)*u0 p + (1-(p:ℝ))*(u0 p)^2 := by
  let x := edge i
  let e := s(0,x)
  let F := detour x
  have hc : e ∈ (graph nnSteps).edgeSet := by
    rw [show e = s(0,edge i) by rfl,mem_edgeSet,graph_adj nn.nonzero nn.symmetric,sub_zero]
    exact edge_mem _
  have hn : ∀ a ∈ F, e ∉ a := fun _ h => h.1
  have hd : ∀ a ∈ join F F, e ∉ a := by
    rintro _ ⟨a,ha,b,hb,_,rfl⟩ ht
    exact (mem_union.mp ht).elim (hn _ ha) (hn _ hb)
  have hs : doubleEvent x ⊆ (cylinder e ∩ occurs F) ∪ ((occurs (join F F)) \ cylinder e) := by
    rintro w ⟨a,b,hab,ha,hb,h₁,h₂⟩
    by_cases hw : e ∈ w
    · left
      refine ⟨hw,?_⟩
      by_cases hh : e ∈ a
      · exact ⟨b,⟨Finset.disjoint_left.mp hab hh,h₂⟩,fun _ t => ⟨hb t,Set.mem_univ _⟩⟩
      exact ⟨a,⟨hh,h₁⟩,fun _ t => ⟨ha t,Set.mem_univ _⟩⟩
    exact .inr ⟨joined_mem.mpr ⟨a,⟨fun t => hw (ha t),h₁⟩,b,⟨fun t => hw (hb t),h₂⟩,hab,ha,hb⟩,hw⟩
  have ht : (law p).real (occurs F) = u0 p := (congrArg (law p).real (single_detour x)).trans (blocked hp i)
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  rw [peel p hc hn,off_price p hc hd,ht,sq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← ht]; exact bk h F F) (sub_nonneg.mpr p.property.2))

end Witness

end C710.NoBLE.Directed.Spatial.Cut
