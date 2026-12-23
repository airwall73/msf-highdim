module

public import C710.Proofs.DeletedStart

@[expose] public section


/-! Integrated Russo upper bound with a forbidden bond. -/
noncomputable section
namespace C710.Punctured

open MeasureTheory Percolation Coupling Pivotal Deletion Orbit Triangle Numeric StartingPoint Diagrams
open scoped ENNReal

variable {p q : unitInterval} {x y : Point}

theorem event_measurable (p : unitInterval) (F : Configuration 10) (x y : Point) :
    MeasurableSet (event nnSteps p F x y) := by
  classical
  let mask := fun u : Labels 10 => fun e => if e ∈ F then (1 : unitInterval) else u e
  have hmask : Measurable mask := by
    apply Measurable.of_eval
    intro e
    by_cases he : e ∈ F
    · simp only [mask, he, ite_true]
      exact measurable_const
    · simp only [mask, he, ite_false]
      exact measurable_pi_apply e
  have heq : event nnSteps p F x y = (atLevel nnSteps p ∘ mask) ⁻¹' connection x y := by
    ext u
    have h : atLevel nnSteps p (mask u) = atLevel nnSteps p u \ F := by
      ext e
      by_cases he : e ∈ F
      · simp [mem_level, mask, he, not_lt.mpr (show p ≤ 1 from p.property.2)]
      · simp [mem_level, mask, he]
    simp only [Set.mem_preimage, Function.comp_apply, h, event, Set.mem_ofPred_eq]
  rw [heq]
  exact ((measurable_level _ _).comp hmask) (measurableSet_connection x y)

/-- R07, lines 597–602. Translate the forbidden set along with the endpoints. -/
theorem translate (p : unitInterval) (F : Configuration 10) (b x y : Point) :
    prob nnSteps p F (b+x) (b+y) =
      prob nnSteps p (Sym2.map (Equiv.addLeft b) ⁻¹' F) x y := by
  let a := Equiv.addLeft b
  change prob nnSteps p F (a x) (a y) = prob nnSteps p (Sym2.map a ⁻¹' F) x y
  let r := fun u : Labels 10 => fun e => u (Sym2.map a e)
  have hmap : (uniforms 10).map r = uniforms 10 :=
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ => (volume : Measure unitInterval)) (Sym2.map.injective a.injective)
  have he : event nnSteps p F (a x) (a y) = r ⁻¹' event nnSteps p (Sym2.map a ⁻¹' F) x y := by
    ext u
    let g : SimpleGraph.Iso (openGraph (atLevel nnSteps p (r u) \ Sym2.map a ⁻¹' F))
        (openGraph (atLevel nnSteps p u \ F)) :=
      { toEquiv := a
        map_rel_iff' := by
          intro v w
          simp only [openGraph_adj, Set.mem_sdiff, mem_level, SimpleGraph.mem_edgeSet,
            graph_adj nn.nonzero nn.symmetric, Set.mem_preimage,
            ne_eq, a.injective.eq_iff, r, Sym2.map_mk]
          simp [a] }
    exact SimpleGraph.Iso.reachable_iff (φ := g)
  rw [prob, prob, he, ← Measure.map_apply (show Measurable r by unfold r; fun_prop)
    (event_measurable _ _ _ _), hmap]

/-- R07, line 602. The new bond on the deleted path is outside F,
so it has a label in [p,q). The two remaining arms may be enlarged
to unrestricted connections before applying BK. -/
theorem increment (hb : Tails.ConnectionBK nnSteps q) (p : unitInterval)
    (F : Configuration 10) (x : Point) :
    prob nnSteps q F 0 x ≤ prob nnSteps p F 0 x +
      amount p q * conv J (convPow (positiveTau nnSteps q) 2) x := by
  classical
  let H := fun a z : Point => if z ∈ nnSteps then marked nnSteps p q x a (z+a) else ∅
  have hs : event nnSteps q F 0 x ⊆ event nnSteps p F 0 x ∪ ⋃ a, ⋃ z, H a z := by
    intro u hu
    by_cases hlo : u ∈ event nnSteps p F 0 x
    · exact Or.inl hlo
    right
    obtain ⟨w,hw⟩ := (show (Percolation.openGraph (atLevel nnSteps q u \ F)).Reachable 0 x from hu).exists_isPath
    obtain ⟨a,b,hab,hn,A,B,hd,hA,hB,ha,hb'⟩ :=
      Pivotal.split w hw.isTrail (show atLevel nnSteps p u \ F ∉ connection 0 x from hlo)
    have hh := (Tails.witness w).1
    obtain ⟨hopen,hF⟩ := hh (List.mem_toFinset.mpr hab)
    obtain ⟨hhi,hadj⟩ := mem_level.mp hopen
    have hstep := (graph_adj nn.nonzero nn.symmetric a b).mp ((graph nnSteps).mem_edgeSet.mp hadj)
    refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b-a,?_⟩⟩
    simp only [H,ite_eq_left hstep,sub_add_cancel]
    exact ⟨⟨le_of_not_gt fun h' => hn ⟨mem_level.mpr ⟨h',hadj⟩,hF⟩,hhi⟩,
      A,B,hd,fun _ hx => ⟨(hh (hA hx).1).1,(hA hx).2⟩,
      fun _ hx => ⟨(hh (hB hx).1).1,(hB hx).2⟩,ha,hb'⟩
  unfold Deletion.prob
  apply ((measure_mono hs).trans (measure_union_le _ _)).trans
  apply add_le_add le_rfl
  rw [Spread.pow_two,← conv_assoc,conv_comm (conv J _),conv,← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun a => ?_)
  rw [conv,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun z => ?_)
  by_cases hz : z ∈ nnSteps
  · simp only [H,ite_eq_left hz]
    apply (marked_bound nn hb x a (z+a)).trans
    rw [show x-(z+a) = x-a-z by abel,← cost hz p q]
    exact le_of_eq (by ac_rfl)
  simp [H,hz]

theorem change_bound (hb : Tails.ConnectionBK nnSteps q) (p : unitInterval) (x y : Point) :
    kernel q x y ≤ kernel p x y +
      amount p q * conv J (convPow (positiveTau nnSteps q) 2) (y-x) := by
  have h := increment hb p (Sym2.map (Equiv.addLeft x) ⁻¹' {missing}) (y-x)
  rw [← translate,← translate,add_zero,add_comm x (y-x),sub_add_cancel] at h
  exact h

end C710.Punctured
