import Insertion.PositiveTests
import C710.Proofs.PivotalMeasure

/-! S12 and S14 (lines 450–456 and 491–506). Order zero of the
positive estimates. Extract the two different first edges *before*
applying BK to the remaining finite witnesses. -/
noncomputable section
namespace C710.HKS.Double

open MeasureTheory ProbabilityTheory Percolation Coupling Tails Lace Finset
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {x a b : Site d}

private theorem depart {x y : Site d} {ω : Configuration d}
    (hn : x ≠ y) (hc : ω ∈ connection x y) :
    ∃ v, s(x,v) ∈ ω ∧ x ≠ v ∧ ∀ b, ω \ {s(x,b)} ∈ connection v y := by
  obtain ⟨w, hw⟩ := (show (openGraph ω).Reachable x y from hc).exists_isPath
  cases w with
  | nil => exact (hn rfl).elim
  | @cons x v y h w =>
    obtain ⟨he, hv⟩ := (openGraph_adj _ _ _).mp h
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
    refine ⟨v, he, hv, fun b => ⟨w.transfer _ ?_⟩⟩
    intro e he
    have ht := w.edges_subset_edgeSet he
    rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet] at ht ⊢
    refine ⟨⟨ht.1, ?_⟩, ht.2⟩
    intro hmem
    have heq : e = s(x,b) := hmem
    subst e
    exact hw.1 (w.fst_mem_support_of_mem_edges he)

private abbrev coord (e : Sym2 (Site d)) : MeasurableSpace (Labels d) :=
  MeasurableSpace.comap (fun u : Labels d => u e) inferInstance

private theorem coord_le (e : Sym2 (Site d)) : coord e ≤ MeasurableSpace.pi :=
  measurable_iff_comap_le.mp (measurable_pi_apply e)

private theorem single (p : unitInterval) (e : Sym2 (Site d)) (E : Set (Labels d))
    (hE : MeasurableSet[⨆ b ∈ ({e} : Configuration d)ᶜ, coord b] E) :
    uniforms d ({u | u e < p} ∩ E) = ENNReal.ofReal (p : ℝ) * uniforms d E := by
  have hi : iIndep (fun b : Sym2 (Site d) => coord b) (uniforms d) :=
    (iIndepFun_infinitePi (P := fun _ : Sym2 (Site d) => (volume : Measure unitInterval))
      (X := fun _ u => u) (fun _ => measurable_id)).iIndep
  have h := indep_iSup_of_disjoint (m := fun b : Sym2 (Site d) => coord b)
    (S := {e}) (T := {e}ᶜ) coord_le hi disjoint_compl_right
  have ha : MeasurableSet[⨆ b ∈ ({e} : Configuration d), coord b]
      {u : Labels d | u e < p} := by
    have hle : coord e ≤ ⨆ b ∈ ({e} : Configuration d), coord b :=
      le_iSup₂_of_le e (Set.mem_singleton e) le_rfl
    exact hle _ ⟨Set.Iio p, measurableSet_Iio, rfl⟩
  have he : uniforms d {u : Labels d | u e < p} = ENNReal.ofReal (p : ℝ) := by
    change uniforms d ((fun u : Labels d => u e) ⁻¹' Set.Iio p) = _
    rw [← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio, uniforms,
      Measure.infinitePi_map_eval, unitInterval.volume_Iio]
  rw [(Indep_iff _ _ _).mp h _ _ ha hE,he]

def rest (S : Set (Site d)) (p : unitInterval) (x a b : Site d) : Set (Labels d) :=
  {u | (atLevel S p u \ {s(0,a),s(0,b)}) ∈ separated a x b x}

def event (S : Set (Site d)) (p : unitInterval) (x a b : Site d) : Set (Labels d) :=
  {u | u s(0,a) < p} ∩ ({u | u s(0,b) < p} ∩ rest S p x a b)

private theorem measurable_rest {e : Sym2 (Site d)}
    (he : e ∈ ({s(0,a),s(0,b)} : Configuration d)) :
    MeasurableSet[⨆ r ∈ ({e} : Configuration d)ᶜ, coord r] (rest S p x a b) := by
  classical
  let F : Configuration d := {s(0,a),s(0,b)}
  let m := ⨆ r ∈ ({e} : Configuration d)ᶜ, coord r
  let mask := fun u : Labels d => fun r => if r ∈ F then (1:unitInterval) else u r
  have hmask : @Measurable _ _ m MeasurableSpace.pi mask := by
    apply Measurable.of_eval
    intro r
    by_cases hr : r ∈ F
    · simp only [mask,hr,ite_true]
      exact measurable_const
    simp only [mask,hr,ite_false]
    exact measurable_iff_comap_le.mpr (show coord r ≤ m from le_iSup₂_of_le r
      (show r ∈ ({e} : Configuration d)ᶜ from fun (heq : r = e) => hr (heq.symm ▸ he)) le_rfl)
  have heq (u) : atLevel S p (mask u) = atLevel S p u \ F := by
    ext r
    by_cases hr : r ∈ F
    · simp [mem_level,mask,hr,not_lt.mpr (show p ≤ 1 from p.property.2)]
    simp [mem_level,mask,hr]
  change MeasurableSet[m] {u | (atLevel S p u \ F) ∈ separated a x b x}
  simp_rw [← heq]
  exact ((measurable_level _ _).comp hmask) (Pivotal.measured _ _ _ _)

theorem extracted (h : Admissible S) (hb : ConnectionBK S p) (hne : a ≠ b) (x : Site d) :
    uniforms d (event S p x a b) ≤
      (ENNReal.ofReal (p:ℝ) * positiveTau S p (x-a)) *
        (ENNReal.ofReal (p:ℝ) * positiveTau S p (x-b)) := by
  have he : s(0,b) ≠ s(0,a) := by
    simp
    exact ⟨Ne.symm hne,fun h₁ h₂ => hne (h₁.symm.trans h₂.symm)⟩
  have ht : MeasurableSet[⨆ r ∈ ({s(0,a)} : Configuration d)ᶜ, coord r]
      {u : Labels d | u s(0,b) < p} := by
    have hle : coord s(0,b) ≤ ⨆ r ∈ ({s(0,a)} : Configuration d)ᶜ, coord r :=
      le_iSup₂_of_le _ (show s(0,b) ∈ ({s(0,a)} : Configuration d)ᶜ from he) le_rfl
    exact hle _ ⟨Set.Iio p,measurableSet_Iio,rfl⟩
  rw [event,single p _ _ (ht.inter (measurable_rest (by simp))),
    single p _ _ (measurable_rest (by simp))]
  have hsub : rest S p x a b ⊆ atLevel S p ⁻¹' separated a x b x := by
    rintro u ⟨A,B,hd,ha,hb',hA,hB⟩
    exact ⟨A,B,hd,fun _ ht' => (ha ht').1,fun _ ht' => (hb' ht').1,hA,hB⟩
  have hu := measure_mono (μ := uniforms d) hsub
  rw [← Measure.map_apply (measurable_level _ _) (Pivotal.measured _ _ _ _),law,
    ← ENNReal.ofReal_toReal (measure_ne_top (bondLaw S p) (separated a x b x))] at hu
  have hh := hb a x b x
  rw [translate h p a x,translate h p b x] at hh
  have hu' : uniforms d (rest S p x a b) ≤ positiveTau S p (x-a) * positiveTau S p (x-b) := by
    rw [positiveTau,positiveTau,← ENNReal.ofReal_mul (show 0 ≤ tau S p (x-a) from measureReal_nonneg)]
    exact hu.trans (ENNReal.ofReal_le_ofReal hh)
  refine (mul_le_mul_right (mul_le_mul_right hu' _) _).trans_eq ?_
  ac_rfl

private theorem decompose (h : Admissible S) (hx : x ≠ 0) {u : Labels d}
    (hu : atLevel S p u ∈ separated 0 x 0 x) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ u ∈ event S p x a b := by
  classical
  obtain ⟨A,B,hd,ha,hb,hA,hB⟩ := hu
  obtain ⟨a,ha0,_,ha'⟩ := depart hx.symm hA
  obtain ⟨b,hb0,_,hb'⟩ := depart hx.symm hB
  obtain ⟨hpa,hadj⟩ := mem_level.mp (ha ha0)
  obtain ⟨hpb,hbadj⟩ := mem_level.mp (hb hb0)
  have h₁ : a ∈ S := by
    simpa [graph_adj h.nonzero h.symmetric] using (graph S).mem_edgeSet.mp hadj
  have h₂ : b ∈ S := by
    simpa [graph_adj h.nonzero h.symmetric] using (graph S).mem_edgeSet.mp hbadj
  have hh := Finset.disjoint_left.mp hd
  refine ⟨a,b,h₁,h₂,fun he => hh ha0 (he.symm ▸ hb0),hpa,hpb,
    A.erase s(0,a),B.erase s(0,b),Disjoint.mono (erase_subset _ _) (erase_subset _ _) hd,
    ?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨hn,hm⟩ := mem_erase.mp he
    refine ⟨ha hm,?_⟩
    rintro (h'|h')
    · exact hn h'
    exact hh hm ((show e = s(0,b) from h').symm ▸ hb0)
  · intro e he
    obtain ⟨hn,hm⟩ := mem_erase.mp he
    refine ⟨hb hm,?_⟩
    rintro (h'|h')
    · exact hh (h'.symm ▸ ha0) hm
    exact hn h'
  · simpa [coe_erase] using ha' a
  · simpa [coe_erase] using hb' b

private theorem exchange {u : Labels d} (hu : u ∈ event S p x a b) :
    u ∈ event S p x b a := by
  obtain ⟨ha,hb,A,B,hd,hs,ht,hu',hv⟩ := hu
  refine ⟨hb,ha,B,A,hd.symm,?_,?_,hv,hu'⟩
  · rwa [Set.pair_comm]
  · rwa [Set.pair_comm]

private theorem ordered (w : Site d → ℝ≥0∞) (i : Site d → ℕ) :
    2 * (∑' a, ∑' b, if i a < i b then w a * w b else 0) ≤ (∑' a, w a)^2 := by
  rw [two_mul,sq]
  conv_lhs => rhs; rw [ENNReal.tsum_comm]
  rw [← ENNReal.tsum_add,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← ENNReal.tsum_add,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with ha hb
  · omega
  · simp
  · simp [mul_comm]
  simp

/-- HKS (5.35), lines 450–456. The factor of two is obtained by
counting just one ordering of the distinct exit directions. -/
theorem half (h : Admissible S) (hb : ConnectionBK S p) (hx : x ≠ 0) :
    2 * (bondLaw S p) (doubleEvent x) ≤ (smeared S p x)^2 := by
  classical
  obtain ⟨i,hi⟩ := exists_injective_nat (Site d)
  let A (a b : Site d) := if a ∈ S ∧ b ∈ S ∧ i a < i b then event S p x a b else ∅
  have hs : atLevel S p ⁻¹' separated 0 x 0 x ⊆ ⋃ a, ⋃ b, A a b := by
    intro u hu
    obtain ⟨a,b,ha,hb',hne,he⟩ := decompose h hx hu
    rcases lt_or_gt_of_ne (hi.ne hne) with hl|hl
    · exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,by simpa [A,ha,hb',hl] using he⟩⟩
    exact Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨a,by simpa [A,ha,hb',hl] using exchange he⟩⟩
  let w (a : Site d) := ENNReal.ofReal (z S p) * (positiveStep S a * positiveTau S p (x-a))
  have hw (a : Site d) (ha : a ∈ S) :
      w a = ENNReal.ofReal (p:ℝ) * positiveTau S p (x-a) := by
    have hd := Symbol.card_pos h.finite ⟨a,ha⟩
    have hz : z S p * (degree S : ℝ)⁻¹ = p := by unfold z; field_simp
    unfold w
    rw [positiveStep,stepKernel,Set.indicator_of_mem ha,← mul_assoc,
      ← ENNReal.ofReal_mul (show 0 ≤ z S p from mul_nonneg hd.le p.property.1),hz]
  have hm : smeared S p x = ∑' a, w a := by
    simp only [smeared,conv,w,ENNReal.tsum_mul_left]
  change 2 * (bondLaw S p) (separated 0 x 0 x) ≤ _
  rw [hm,← Coupling.law,Measure.map_apply (measurable_level _ _) (Pivotal.measured _ _ _ _)]
  apply le_trans _ (ordered w i)
  apply mul_le_mul_right
  apply ((measure_mono hs).trans (measure_iUnion_le (fun a => ⋃ b, A a b))).trans
  refine ENNReal.tsum_le_tsum fun a => (measure_iUnion_le (A a)).trans ?_
  refine ENNReal.tsum_le_tsum fun b => ?_
  unfold A
  split
  next hh =>
    rw [ite_eq_left hh.2.2,hw _ hh.1,hw _ hh.2.1]
    exact extracted h hb (fun he => hh.2.2.ne (congrArg i he)) _
  simp

end C710.HKS.Double
