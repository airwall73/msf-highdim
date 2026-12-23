module

public import C710.Proofs.PivotalMeasure
public import C710.Proofs.TriangleInitial

@[expose] public section


/-! From the pivotal edge to the integrated product rule. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

open Pivotal Coupling

def amount (p q : unitInterval) := ENNReal.ofReal (20*((q:ℝ)-p))

theorem cost {z : Point} (hz : z ∈ nnSteps) (p q : unitInterval) :
    amount p q * J z = ENNReal.ofReal ((q:ℝ)-p) := by
  have hm : degree nnSteps = 20 := by
    rw [nnSteps,degree_eq_count,radius_one_count]
  unfold J amount positiveStep stepKernel
  rw [Set.indicator_of_mem hz,hm,← ENNReal.ofReal_mul' (by positivity)]
  congr 1
  push_cast
  ring

/-- N17 and NB1, lines 655–660 and 822–826. The integrated pivotal
inequality, with all factors on the right evaluated at the upper level. -/
theorem pivotal (hb : Tails.ConnectionBK nnSteps q) (p : unitInterval) :
    positiveTau nnSteps q ≤ positiveTau nnSteps p +
      fun x => amount p q * conv J (convPow (positiveTau nnSteps q) 2) x := by
  classical
  intro x
  let H := fun a z : Point => if z ∈ nnSteps then marked nnSteps p q x a (z+a) else ∅
  let event := fun p => atLevel nnSteps p ⁻¹' connection 0 x
  have he (r) : positiveTau nnSteps r x = uniforms 10 (event r) := by
    rw [positiveTau,tau,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← law,Measure.map_apply (measurable_level _ _) (measurableSet_connection _ _)]
  have hs : event q ⊆ event p ∪ ⋃ a, ⋃ z, H a z := by
    intro u hu
    by_cases hlo : u ∈ event p
    · exact Or.inl hlo
    right
    obtain ⟨w,hw⟩ := (show (Percolation.openGraph (atLevel nnSteps q u)).Reachable 0 x from hu).exists_isPath
    obtain ⟨a,b,hab,hn,A,B,hd,hA,hB,ha,hb'⟩ :=
      Pivotal.split w hw.isTrail (show atLevel nnSteps p u ∉ connection 0 x from hlo)
    have hh := (Tails.witness w).1
    obtain ⟨hhi,hadj⟩ := mem_level.mp (hh (List.mem_toFinset.mpr hab))
    have hstep := (graph_adj nn.nonzero nn.symmetric a b).mp ((graph nnSteps).mem_edgeSet.mp hadj)
    refine Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b-a,?_⟩⟩
    simp only [H,ite_eq_left hstep,sub_add_cancel]
    exact ⟨⟨le_of_not_gt fun h' => hn (mem_level.mpr ⟨h',hadj⟩),hhi⟩,
      A,B,hd,fun _ hx => ⟨hh (hA hx).1,(hA hx).2⟩,
      fun _ hx => ⟨hh (hB hx).1,(hB hx).2⟩,ha,hb'⟩
  rw [Pi.add_apply,he,he]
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

theorem difference {f g h : PositiveKernel 10} (hm : g ≤ f) (hu : f ≤ g+h) :
    convPow f 3 ≤ convPow g 3 +
      fun x => 3 * conv h (convPow f 2) x := by
  have step (F : PositiveKernel 10) : conv f F ≤ conv g F + conv h F := by
    rw [conv_comm f,conv_comm g,conv_comm h,← Spread.conv_add]
    exact conv_mono le_rfl hu
  have hs : convPow f 2 ≤ convPow g 2 + (conv h f + conv h f) := by
    rw [Spread.pow_two,Spread.pow_two,← add_assoc]
    apply (step f).trans
    refine add_le_add ?_ le_rfl
    rw [conv_comm g f]
    exact (step g).trans (add_le_add le_rfl (conv_mono le_rfl hm))
  change conv (convPow f 2) f ≤ conv (convPow g 2) g + _
  rw [conv_comm _ f,conv_comm _ g]
  apply (step _).trans
  apply le_trans (add_le_add (conv_mono (le_refl g) hs) le_rfl)
  rw [Spread.conv_add,Spread.conv_add]
  have he : conv g (conv h f) ≤ conv h (convPow f 2) := by
    rw [← conv_assoc,conv_comm g,conv_assoc,Spread.pow_two]
    exact conv_mono le_rfl (conv_mono hm le_rfl)
  intro x
  simp only [Pi.add_apply]
  rw [show (3:ℝ≥0∞) = 1+1+1 by norm_num,add_mul,add_mul,one_mul,add_assoc]
  exact add_le_add le_rfl (add_le_add (add_le_add (he x) (he x)) le_rfl)

/-- NB1, lines 822–826. Telescoping the product gives factor 60 and
the fourth convolution, without differentiability at the critical point. -/
theorem triple (hp : p ≤ q) (hb : Tails.ConnectionBK nnSteps q) :
    cube q ≤ cube p +
      fun x => 3 * (amount p q * conv J (convPow (positiveTau nnSteps q) 4) x) := by
  have hh := difference (Diagrams.tau_mono hp) (pivotal hb p)
  rw [conv_scale,conv_assoc,Prefixes.add_steps] at hh
  exact hh

end C710.Triangle
