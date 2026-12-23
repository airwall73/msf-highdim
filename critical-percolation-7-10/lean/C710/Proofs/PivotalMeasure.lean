module

public import C710.Proofs.PivotalLabels

@[expose] public section


/-! Independence of the newly admitted label and the two deleted witnesses. -/
noncomputable section
namespace C710.Pivotal

open MeasureTheory ProbabilityTheory Percolation Coupling Tails
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q : unitInterval} {a b x y : Site d}
  {ω ω' : Configuration d}

abbrev coord (e : Sym2 (Site d)) : MeasurableSpace (Labels d) :=
  MeasurableSpace.comap (fun u : Labels d => u e) inferInstance

theorem coord_le (e : Sym2 (Site d)) : coord e ≤ MeasurableSpace.pi :=
  measurable_iff_comap_le.mp (measurable_pi_apply e)

def marked (S : Set (Site d)) (p q : unitInterval) (x a b : Site d) : Set (Labels d) :=
  {u | u s(a,b) ∈ Set.Ico p q} ∩
    {u | (atLevel S q u \ {s(a,b)}) ∈ separated 0 a b x}

set_option maxHeartbeats 600000 in
/-- NB1, lines 822–826. The pivotal edge carries a factor q−p.
Independence is used only after deleting its coordinate. -/
theorem marked_measure (S : Set (Site d)) (p q : unitInterval) (x a b : Site d) :
    uniforms d (marked S p q x a b) = ENNReal.ofReal ((q:ℝ)-p) *
      uniforms d {u | (atLevel S q u \ {s(a,b)}) ∈ separated 0 a b x} := by
  classical
  let e := s(a,b)
  have hi : iIndep (fun b : Sym2 (Site d) => coord b) (uniforms d) :=
    (iIndepFun_infinitePi (P := fun _ : Sym2 (Site d) => (volume : Measure unitInterval))
      (X := fun _ u => u) (fun _ => measurable_id)).iIndep
  have hh := indep_iSup_of_disjoint (m := fun b : Sym2 (Site d) => coord b)
    (S := {e}) (T := {e}ᶜ) coord_le hi disjoint_compl_right
  have ha : MeasurableSet[⨆ b ∈ ({e} : Configuration d), coord b]
      {u : Labels d | u e ∈ Set.Ico p q} := by
    have hle : coord e ≤ ⨆ b ∈ ({e} : Configuration d), coord b :=
      le_iSup₂_of_le e (Set.mem_singleton e) le_rfl
    exact hle _ ⟨Set.Ico p q,measurableSet_Ico,rfl⟩
  let m := ⨆ b ∈ ({e} : Configuration d)ᶜ, coord b
  let mask := fun u : Labels d => fun b => if b = e then (1:unitInterval) else u b
  have hmask : @Measurable _ _ m MeasurableSpace.pi mask := by
    apply Measurable.of_eval
    intro b
    by_cases he : b = e
    · simp only [mask,he,ite_true]
      exact measurable_const
    simp only [mask,he,ite_false]
    exact measurable_iff_comap_le.mpr (show coord b ≤ m from
      le_iSup₂_of_le b (show b ∈ ({e}:Configuration d)ᶜ from he) le_rfl)
  have hb : MeasurableSet[m] {u | (atLevel S q u \ {e}) ∈ separated 0 a b x} := by
    have he (u) : atLevel S q (mask u) = atLevel S q u \ {e} := by
      ext r
      by_cases hr : r = e
      · simp [mem_level,mask,hr,not_lt.mpr (show q ≤ 1 from q.property.2)]
      simp [mem_level,mask,hr]
    simp_rw [← he]
    exact ((measurable_level _ _).comp hmask) (measured _ _ _ _)
  have he : uniforms d {u : Labels d | u e ∈ Set.Ico p q} = ENNReal.ofReal ((q:ℝ)-p) := by
    change uniforms d ((fun u : Labels d => u e) ⁻¹' Set.Ico p q) = _
    rw [← Measure.map_apply (measurable_pi_apply e) measurableSet_Ico,uniforms,
      Measure.infinitePi_map_eval,unitInterval.volume_Ico]
  exact ((Indep_iff _ _ _).mp hh _ _ ha hb).trans (congrArg (· * _) he)

/-- NB1, lines 822–826. Drop the deletion after extracting its cost and
apply the same two-witness BK hypothesis as in the criterion. -/
theorem marked_bound (h : Admissible S) (hb : ConnectionBK S q) (x a b : Site d) :
    uniforms d (marked S p q x a b) ≤
      ENNReal.ofReal ((q:ℝ)-p) * (positiveTau S q a * positiveTau S q (x-b)) := by
  rw [marked_measure]
  apply mul_le_mul_right
  have hh : {u | (atLevel S q u \ {s(a,b)}) ∈ separated 0 a b x} ⊆
      atLevel S q ⁻¹' separated 0 a b x := by
    rintro u ⟨A,B,hd,ha,hb',hA,hB⟩
    exact ⟨A,B,hd,fun _ ht => (ha ht).1,fun _ ht => (hb' ht).1,hA,hB⟩
  apply (measure_mono hh).trans
  rw [← Measure.map_apply (measurable_level _ _) (measured _ _ _ _),law,
    ← ENNReal.ofReal_toReal (measure_ne_top (bondLaw S q) (separated 0 a b x)),
    positiveTau,positiveTau,← ENNReal.ofReal_mul (show 0 ≤ tau S q a from measureReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  have ht := hb 0 a b x
  rw [Lace.translate h q b x] at ht
  exact ht

end C710.Pivotal
