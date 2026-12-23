module

public import C710.Proofs.Spread
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section


/-! Edge deletion and independence in the bond model, lines 513 and 580–595. -/

noncomputable section
namespace C710.Deletion

open MeasureTheory ProbabilityTheory Percolation Coupling
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- Line 580. Connectivity with a specified set of forbidden bonds on the label space. -/
def event (S : Set (Site d)) (p : unitInterval) (F : Configuration d)
    (x y : Site d) : Set (Labels d) :=
  {u | atLevel S p u \ F ∈ connection x y}

/-- R00, line 580. Deleted connectivity Tₑ(x,y) when F = {e}. -/
def prob (S : Set (Site d)) (p : unitInterval) (F : Configuration d)
    (x y : Site d) : ℝ≥0∞ := uniforms d (event S p F x y)

abbrev coord (e : Sym2 (Site d)) : MeasurableSpace (Labels d) :=
  MeasurableSpace.comap (fun u : Labels d => u e) inferInstance

theorem coord_le (e : Sym2 (Site d)) : coord e ≤ MeasurableSpace.pi :=
  measurable_iff_comap_le.mp (measurable_pi_apply e)

theorem measurable_event {m : MeasurableSpace (Labels d)} {F : Configuration d}
    (hm : ∀ e ∉ F, coord e ≤ m) (x y : Site d) : MeasurableSet[m] (event S p F x y) := by
  classical
  let mask := fun u : Labels d => fun e => if e ∈ F then (1 : unitInterval) else u e
  have hmask : @Measurable _ _ m MeasurableSpace.pi mask := by
    apply Measurable.of_eval
    intro e
    by_cases he : e ∈ F
    · simp only [mask, he, ite_true]
      exact measurable_const
    · simp only [mask, he, ite_false]
      exact measurable_iff_comap_le.mpr (hm e he)
  have heq : event S p F x y = (atLevel S p ∘ mask) ⁻¹' connection x y := by
    ext u
    have h : atLevel S p (mask u) = atLevel S p u \ F := by
      ext e
      by_cases he : e ∈ F
      · simp [mem_level, mask, he, not_lt.mpr (show p ≤ 1 from p.property.2)]
      · simp [mem_level, mask, he]
    simp only [Set.mem_preimage, Function.comp_apply, h, event, Set.mem_ofPred_eq]
  rw [heq]
  exact ((measurable_level _ _).comp hmask) (measurableSet_connection x y)

set_option maxHeartbeats 600000 in
/-- Lines 513 and 595. The indicator of one bond is independent of every
connection in the configuration with that bond removed. -/
theorem independent (S : Set (Site d)) (p : unitInterval) (e : Sym2 (Site d)) (x y : Site d) :
    uniforms d ({u | u e < p} ∩ event S p {e} x y) =
      ENNReal.ofReal (p : ℝ) * prob S p {e} x y := by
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
  have hb : MeasurableSet[⨆ b ∈ ({e} : Configuration d)ᶜ, coord b] (event S p {e} x y) :=
    measurable_event (fun b hb => le_iSup₂_of_le b hb le_rfl) x y
  have he : uniforms d {u : Labels d | u e < p} = ENNReal.ofReal (p : ℝ) := by
    change uniforms d ((fun u : Labels d => u e) ⁻¹' Set.Iio p) = _
    rw [← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio, uniforms,
      Measure.infinitePi_map_eval, unitInterval.volume_Iio]
  rw [(Indep_iff _ _ _).mp h _ _ ha hb, he]
  rfl

/-- Lines 513 and 595. A vertex symmetry preserving the graph and the forbidden
edges preserves deleted connection probabilities, by reindexing the labels. -/
theorem reindex (a : Equiv.Perm (Site d))
    (hadj : ∀ x y, (graph S).Adj (a x) (a y) ↔ (graph S).Adj x y)
    {F : Configuration d} (hF : ∀ x y, s(a x,a y) ∈ F ↔ s(x,y) ∈ F)
    (x y : Site d) : prob S p F (a x) (a y) = prob S p F x y := by
  let r := fun u : Labels d => fun e => u (Sym2.map a e)
  have hmap : (uniforms d).map r = uniforms d :=
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ => (volume : Measure unitInterval)) (Sym2.map.injective a.injective)
  have he : event S p F (a x) (a y) = r ⁻¹' event S p F x y := by
    ext u
    let g : SimpleGraph.Iso (openGraph (atLevel S p (r u) \ F))
        (openGraph (atLevel S p u \ F)) :=
      { toEquiv := a
        map_rel_iff' := by
          intro v w
          simp only [openGraph_adj, Set.mem_sdiff, mem_level, SimpleGraph.mem_edgeSet,
            hadj, hF, ne_eq, a.injective.eq_iff, r, Sym2.map_mk] }
    exact SimpleGraph.Iso.reachable_iff (φ := g)
  rw [prob, prob, he, ← Measure.map_apply (show Measurable r by unfold r; fun_prop)
    (measurable_event (fun e _ => coord_le e) _ _), hmap]

/-- Lines 513 and 580. Translation gives the unrestricted connection function. -/
theorem unrestricted (h : Admissible S) (p : unitInterval) (x y : Site d) :
    prob S p ∅ x y = positiveTau S p (y - x) := by
  have ht := reindex (S := S) (p := p) (F := ∅) (Equiv.addLeft x)
    (by intro v w; simp [graph_adj h.nonzero h.symmetric]) (by simp) 0 (y - x)
  have hxy : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  simp only [Equiv.coe_addLeft, add_zero, hxy] at ht
  have he (z : Site d) : prob S p ∅ 0 z = positiveTau S p z := by
    rw [positiveTau, tau, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← law, Measure.map_apply (measurable_level _ _) (measurableSet_connection _ _)]
    simp [prob, event, Set.preimage]
  exact ht.trans (he _)

theorem leave {x y : Site d} {ω : Configuration d}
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

/-- R04, line 595. Conditioning at a single edge bounds the original
probability by a deleted connection from each endpoint, with factor p. -/
theorem split_edge (S : Set (Site d)) (p : unitInterval) (x z y : Site d) :
    prob S p ∅ x y ≤ prob S p {s(x,z)} x y +
      ENNReal.ofReal (p : ℝ) * prob S p {s(x,z)} z y := by
  rw [← independent]
  apply le_trans _ (measure_union_le _ _)
  apply measure_mono
  intro u hu
  change atLevel S p u \ ∅ ∈ connection x y at hu
  rw [Set.sdiff_empty] at hu
  by_cases h : x = y
  · subst y
    exact Or.inl (SimpleGraph.Reachable.refl _)
  obtain ⟨v, he, hv, htail⟩ := leave h hu
  by_cases hz : v = z
  · subst v
    exact Or.inr ⟨(mem_level.mp he).1, htail z⟩
  have ha : (openGraph (atLevel S p u \ {s(x,z)})).Adj x v := by
    rw [openGraph_adj]
    exact ⟨⟨he, by simp [hz, hv.symm]⟩, hv⟩
  exact Or.inl (ha.reachable.trans (htail z))

/-- R04, line 595. Reflection around the midpoint of the edge identifies
the two deleted endpoint susceptibilities. Summing the conditional bound
gives χ ≤ χₑ(x) + pχₑ(z). -/
theorem endpoint_sums (h : Admissible S) (p : unitInterval) (x z : Site d) :
    (∑' y, prob S p {s(x,z)} x y) = (∑' y, prob S p {s(x,z)} z y) ∧
    (∑' y, positiveTau S p y) ≤ (∑' y, prob S p {s(x,z)} x y) +
      ENNReal.ofReal (p : ℝ) * ∑' y, prob S p {s(x,z)} z y := by
  let a := Equiv.subLeft (x + z)
  have hx : a x = z := by simp [a]
  have hz : a z = x := by simp [a]
  constructor
  · rw [← a.tsum_eq (fun y => prob S p {s(x,z)} z y)]
    apply tsum_congr
    intro y
    have he := reindex (S := S) (p := p) (F := {s(x,z)}) a (by
      intro u v
      have hsub : a v - a u = u - v := by simp [a, sub_sub_sub_cancel_left]
      rw [graph_adj h.nonzero h.symmetric, hsub, ← graph_adj h.nonzero h.symmetric]
      exact (graph S).adj_comm v u) (by
      intro u v
      have heq : Sym2.map a s(x,z) = s(x,z) := by rw [Sym2.map_mk, hx, hz, Sym2.eq_swap]
      change Sym2.map a s(u,v) = s(x,z) ↔ s(u,v) = s(x,z)
      exact (congrArg (fun b => Sym2.map a s(u,v) = b) heq.symm).to_iff.trans
        (Sym2.map.injective a.injective).eq_iff) x y
    rw [hx] at he
    exact he.symm
  · rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add,
      ← (Equiv.subRight x).tsum_eq (positiveTau S p)]
    exact ENNReal.tsum_le_tsum fun y => by
      rw [Equiv.subRight_apply, ← unrestricted h]
      exact split_edge S p x z y

/-- S16, line 513. A simple open path leaves 0 along one bond and then
avoids it. Independence and a union bound give T ≤ δ₀ + zD*T. -/
theorem first_step (h : Admissible S) (p : unitInterval) :
    positiveTau S p ≤ Spread.atom d + smeared S p := by
  classical
  intro x
  by_cases hx : x = 0
  · subst x
    have h0 : connection (0 : Site d) 0 = Set.univ :=
      Set.eq_univ_of_forall fun _ => SimpleGraph.Reachable.refl _
    simp [positiveTau, tau, h0, Spread.atom]
  simp only [Pi.add_apply, Spread.atom, ite_eq_right hx, zero_add]
  have he : prob S p ∅ 0 x = positiveTau S p x := by simpa using unrestricted h p 0 x
  rw [← he, prob, smeared, conv, ← ENNReal.tsum_mul_left]
  let A := fun v : Site d => if v ∈ S then
    {u : Labels d | u s(0,v) < p} ∩ event S p {s(0,v)} v x else ∅
  have sub : event S p ∅ 0 x ⊆ ⋃ v, A v := by
    intro u hu
    change atLevel S p u \ ∅ ∈ connection 0 x at hu
    rw [Set.sdiff_empty] at hu
    obtain ⟨v, hv, _, ht⟩ := leave (Ne.symm hx) hu
    obtain ⟨hop, hadj⟩ := mem_level.mp hv
    have hs : v ∈ S := by
      simpa [graph_adj h.nonzero h.symmetric] using (graph S).mem_edgeSet.mp hadj
    exact Set.mem_iUnion.mpr ⟨v, by dsimp only [A]; rw [ite_eq_left hs]; exact ⟨hop, ht v⟩⟩
  refine ((measure_mono sub).trans (measure_iUnion_le A)).trans (ENNReal.tsum_le_tsum ?_)
  intro v
  dsimp only [A]
  split_ifs with hv
  · have hd := Symbol.card_pos h.finite ⟨v, hv⟩
    have hz : z S p * (degree S : ℝ)⁻¹ = p := by unfold z; field_simp
    have hz' : 0 ≤ z S p := mul_nonneg hd.le p.property.1
    rw [independent, positiveStep, stepKernel, Set.indicator_of_mem hv, ← mul_assoc,
      ← ENNReal.ofReal_mul hz', hz, ← unrestricted h]
    apply mul_le_mul' le_rfl
    apply measure_mono
    intro u hu
    have hsub : atLevel S p u \ {s(0,v)} ⊆ atLevel S p u \ ∅ := by
      rw [Set.sdiff_empty]
      exact Set.sdiff_subset
    exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono hsub) hu
  · simp

end C710.Deletion
