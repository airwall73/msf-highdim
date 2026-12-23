module

public import C710.Statements
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section


/-! A simultaneous construction of the bond laws in lines 50–51 and 135–147. -/

noncomputable section

namespace C710.Coupling

open Filter MeasureTheory ProbabilityTheory Percolation
open scoped ENNReal Topology

variable {d : ℕ}

def coin (a : Prop) (p u : unitInterval) : Prop := if u < p then a else False

theorem coin_measurable (a : Prop) (p : unitInterval) : Measurable (coin a p) :=
  Measurable.ite (measurableSet_Iio (a := p)) measurable_const measurable_const

theorem coin_law (a : Prop) (p : unitInterval) :
    (volume : Measure unitInterval).map (coin a p) = bernoulliMeasure a False p := by
  classical
  ext s hs
  rw [Measure.map_apply (coin_measurable _ _) hs, bernoulliMeasure_apply p hs]
  by_cases ha : a ∈ s <;> by_cases hf : False ∈ s
  · have h : coin a p ⁻¹' s = Set.univ := by
      ext u
      by_cases hu : u < p <;> simp [coin, hu, ha, hf]
    simp [h, ha, hf]
  · have h : coin a p ⁻¹' s = Set.Iio p := by
      ext u
      by_cases hu : u < p <;> simp [coin, hu, ha, hf]
    simp only [h, unitInterval.volume_Iio, ha, hf, ite_true, ite_false]
    exact ENNReal.ofReal_eq_coe_nnreal p.property.1
  · have h : coin a p ⁻¹' s = Set.Ici p := by
      ext u
      by_cases hu : u < p <;> simp [coin, hu, ha, hf, ← not_lt]
    simp only [h, unitInterval.volume_Ici, ha, hf, ite_true, ite_false]
    exact ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.property.2)
  · have h : coin a p ⁻¹' s = ∅ := by
      ext u
      by_cases hu : u < p <;> simp [coin, hu, ha, hf]
    simp [h, ha, hf]

abbrev Labels (d : ℕ) := Sym2 (Site d) → unitInterval

/-- T04, lines 135–147. Each unordered pair has an independent uniform label. -/
def uniforms (d : ℕ) : Measure (Labels d) :=
  Measure.infinitePi fun _ => (volume : Measure unitInterval)

instance (d : ℕ) : IsProbabilityMeasure (uniforms d) := by unfold uniforms; infer_instance

/-- Strict thresholds make a finite open path persist just below its current parameter. -/
def atLevel (S : Set (Site d)) (p : unitInterval) (u : Labels d) : Configuration d :=
  {b | coin (b ∈ (graph S).edgeSet) p (u b)}

theorem choices_measurable (S : Set (Site d)) (p : unitInterval) :
    Measurable (fun u : Labels d => fun b => coin (b ∈ (graph S).edgeSet) p (u b)) := by
  apply Measurable.of_eval
  intro b
  exact (coin_measurable (b ∈ (graph S).edgeSet) p).comp
    (show Measurable (fun u : Labels d => u b) from measurable_pi_apply b)

theorem measurable_level (S : Set (Site d)) (p : unitInterval) :
    Measurable (atLevel S p) :=
  measurable_setOfPred.comp (choices_measurable S p)

/-- T04, lines 135–147. The threshold configuration has exactly the given Bernoulli law. -/
theorem law (S : Set (Site d)) (p : unitInterval) :
    (uniforms d).map (atLevel S p) = bondLaw S p := by
  let f (b : Sym2 (Site d)) := coin (b ∈ (graph S).edgeSet) p
  have hm : Measurable (fun u : Labels d => fun b => f b (u b)) :=
    choices_measurable S p
  rw [bondLaw, bondPercolation, setBernoulli_eq_map]
  change (uniforms d).map ((fun v : Sym2 (Site d) → Prop => {b | v b}) ∘
    (fun u : Labels d => fun b => f b (u b))) = _
  rw [← Measure.map_map measurable_setOfPred hm, uniforms,
    Measure.infinitePi_map_pi _ (f := f) (fun _ => coin_measurable _ _)]
  simp only [f, coin_law]

theorem mem_level {S : Set (Site d)} {p : unitInterval} {u : Labels d}
    {b : Sym2 (Site d)} : b ∈ atLevel S p u ↔ u b < p ∧ b ∈ (graph S).edgeSet := by
  simp only [atLevel, Set.mem_ofPred_eq, coin]
  split <;> simp_all

/-- T04, lines 135–147. All open paths persist when the parameter increases. -/
theorem event_mono (S : Set (Site d)) (x : Site d) :
    Monotone fun p => atLevel S p ⁻¹' connection 0 x := by
  intro p q hpq u h
  have sub : atLevel S p u ⊆ atLevel S q u := by
    intro b hb
    obtain ⟨hlt, he⟩ := mem_level.mp hb
    exact mem_level.mpr ⟨hlt.trans_le hpq, he⟩
  exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono sub) h

theorem measured_event (S : Set (Site d)) (p : unitInterval) (x : Site d) :
    uniforms d (atLevel S p ⁻¹' connection 0 x) = bondLaw S p (connection 0 x) := by
  rw [← law, connection, Measure.map_apply (measurable_level _ _) (measurableSet_openConn _ _)]

/-- T04, lines 135, 147 and 310. The two-point function increases with p. -/
theorem tau_mono (S : Set (Site d)) {p q : unitInterval} (h : p ≤ q) :
    tau S p ≤ tau S q := by
  intro x
  unfold tau
  rw [measureReal_def, measureReal_def, ← measured_event, ← measured_event]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (event_mono S x h))

theorem persists {S : Set (Site d)} {u : Labels d} {x y : Site d}
    {p : ℕ → unitInterval} {q : unitInterval} (hp : Tendsto p atTop (𝓝 q))
    (h : (openGraph (atLevel S q u)).Reachable x y) :
    ∀ᶠ n in atTop, (openGraph (atLevel S (p n) u)).Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Eventually.of_forall fun _ => SimpleGraph.Reachable.refl _
  | @tail b c _ he ih =>
    obtain ⟨hb, hne⟩ := (openGraph_adj _ _ _).mp he
    obtain ⟨hl, hg⟩ := mem_level.mp hb
    filter_upwards [ih, hp.eventually_const_lt hl] with n hn hn'
    exact hn.trans ((openGraph_adj _ _ _).mpr ⟨mem_level.mpr ⟨hn', hg⟩, hne⟩).reachable

/-- T04, lines 135, 147 and 310. At any increasing limit, including p_c, the
two-point functions tend to their value at the limit by finite path witnesses. -/
theorem tau_tendsto (S : Set (Site d)) {p : ℕ → unitInterval} {q : unitInterval}
    (hm : Monotone p) (hp : Tendsto p atTop (𝓝 q)) (x : Site d) :
    Tendsto (fun n => tau S (p n) x) atTop (𝓝 (tau S q x)) := by
  let A := fun r => atLevel S r ⁻¹' connection 0 x
  have he : (⋃ n, A (p n)) = A q := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => event_mono S x (hm.ge_of_tendsto hp n)
    · intro u hu
      obtain ⟨n, hn⟩ := (persists (u := u) (S := S) (x := 0) (y := x) hp hu).exists
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := uniforms d)
    (s := fun n => A (p n)) ((event_mono S x).comp hm)
  rw [he] at ht
  simp only [A, Function.comp_def, measured_event] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- T04, lines 147, 163 and 310. Monotone convergence of arbitrary nonnegative
lattice sums, including sums that diverge at criticality. -/
theorem tsum_tendsto {f : ℕ → PositiveKernel d} {g : PositiveKernel d}
    (hm : Monotone f) (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∑' x, f n x) atTop (𝓝 (∑' x, g x)) := by
  have hsup (x) : ⨆ n, f n x = g x :=
    iSup_eq_of_tendsto (fun _ _ h => hm h x) (ht x)
  have h := lintegral_iSup (μ := Measure.count) (f := f)
    (fun _ => measurable_of_countable _) hm
  simp only [lintegral_count, hsup] at h
  rw [h]
  exact tendsto_atTop_iSup (fun _ _ h => ENNReal.tsum_le_tsum (hm h))

end C710.Coupling
