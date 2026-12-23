module

public import C710.Proofs.SquareStates

@[expose] public section


/-! First-step inequalities with a deleted history. -/
noncomputable section
namespace C710.NoSquare

open MeasureTheory Percolation Coupling Orbit Numeric Finset
open scoped ENNReal

variable {x y a b : Point} {p : unitInterval} {A : Set Point}

open ProbabilityTheory Deletion
variable {d : ℕ}

abbrev coord (e : Sym2 (Site d)) : MeasurableSpace (Labels d) :=
  MeasurableSpace.comap (fun u : Labels d => u e) inferInstance

theorem coord_le (e : Sym2 (Site d)) : coord e ≤ MeasurableSpace.pi :=
  measurable_iff_comap_le.mp (measurable_pi_apply e)

set_option maxHeartbeats 600000 in
/-- B01 and B04, lines 921–935. The first bond is independent of the
remaining connection when all edges incident to the current vertex have
been removed. This extends the single-bond argument in Deletion. -/
theorem independent (S : Set (Site d)) (p : unitInterval) {F : Configuration d}
    (e : Sym2 (Site d)) (heF : e ∈ F) (x y : Site d) :
    uniforms d ({u | u e < p} ∩ event S p F x y) =
      ENNReal.ofReal (p : ℝ) * prob S p F x y := by
  classical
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
  let m := ⨆ b ∈ ({e} : Configuration d)ᶜ, coord b
  have hb : MeasurableSet[m] (event S p F x y) := by
    let mask := fun u : Labels d => fun b => if b ∈ F then (1 : unitInterval) else u b
    have hm : @Measurable _ _ m MeasurableSpace.pi mask := by
      apply Measurable.of_eval
      intro b
      by_cases h' : b ∈ F
      · simp only [mask,h',ite_true]
        exact measurable_const
      simp only [mask,h',ite_false]
      exact measurable_iff_comap_le.mpr (show coord b ≤ m from
        le_iSup₂_of_le b (show b ∈ ({e}:Configuration d)ᶜ from
          fun he => h' ((show b = e from he).symm ▸ heF)) le_rfl)
    have he (u) : atLevel S p (mask u) = atLevel S p u \ F := by
      ext b
      by_cases hh : b ∈ F
      · simp [mask,mem_level,hh,not_lt.mpr (show p ≤ 1 from p.property.2)]
      simp [mask,mem_level,hh]
    unfold event
    simp_rw [← he]
    exact ((measurable_level S p).comp hm) (measurableSet_connection _ _)
  have he : uniforms d {u : Labels d | u e < p} = ENNReal.ofReal (p : ℝ) := by
    change uniforms d ((fun u : Labels d => u e) ⁻¹' Set.Iio p) = _
    rw [← Measure.map_apply (measurable_pi_apply e) measurableSet_Iio, uniforms,
      Measure.infinitePi_map_eval, unitInterval.volume_Iio]
  rw [(Indep_iff _ _ _).mp h _ _ ha hb, he]
  rfl

def blocked (A : Set Point) : Configuration 10 := {e | ∃ z ∈ A, z ∈ e}

def mass (p : unitInterval) (A : Set Point) (x y : Point) :=
  (uniforms 10).real (event nnSteps p (blocked A) x y)

theorem first_step (p : unitInterval) (A : Set Point) (x y : Point) (D : Finset Point)
    (hd : ∀ z ∈ nnSteps, x+z ∉ A → z ∈ D) :
    mass p A x y ≤ (if y = x then 1 else 0) +
      (p:ℝ)*∑ z ∈ D, mass p (insert x A) (x+z) y := by
  classical
  by_cases hxy : y = x
  · rw [ite_eq_left hxy]
    exact (show mass p A x y ≤ 1 from measureReal_le_one).trans (le_add_of_nonneg_right
      (mul_nonneg p.property.1 (sum_nonneg fun _ _ => measureReal_nonneg)))
  let H (z : Point) := {u : Labels 10 | u s(x,x+z) < p} ∩
    event nnSteps p (blocked (insert x A)) (x+z) y
  have hu : event nnSteps p (blocked A) x y ⊆ ⋃ z ∈ D, H z := by
    intro u ht
    let ω := atLevel nnSteps p u \ blocked A
    obtain ⟨w,hw⟩ := (show (openGraph ω).Reachable x y from ht).exists_isPath
    cases w with
    | nil => exact (hxy rfl).elim
    | @cons x z y he w =>
      have hω : s(x,z) ∈ ω := ((openGraph_adj _ _ _).mp he).1
      obtain ⟨hp,ha⟩ := mem_level.mp hω.1
      have hz := (graph_adj nn.nonzero nn.symmetric x z).mp ((graph nnSteps).mem_edgeSet.mp ha)
      have hza : z ∉ A := fun h' => hω.2 ⟨z,h',by simp⟩
      refine Set.mem_iUnion₂.mpr ⟨z-x,hd _ hz (by simpa using hza),?_⟩
      simp only [H,add_sub_cancel]
      refine ⟨hp,⟨w.transfer _ ?_⟩⟩
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hw
      intro e hem
      have ht := w.edges_subset_edgeSet hem
      rw [openGraph,SimpleGraph.edgeSet_fromEdgeSet] at ht ⊢
      refine ⟨⟨ht.1.1,?_⟩,ht.2⟩
      rintro ⟨b,hb,hbe⟩
      rcases hb with rfl|hb
      · obtain ⟨c,rfl⟩ := Sym2.mem_iff_exists.mp hbe
        exact hw.1 (w.fst_mem_support_of_mem_edges hem)
      exact ht.1.2 ⟨b,hb,hbe⟩
  rw [ite_eq_right hxy,zero_add,mul_sum]
  apply (measureReal_mono hu (measure_ne_top (uniforms 10) _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  refine sum_le_sum fun z _ => ?_
  unfold H mass
  rw [measureReal_def,independent (F := blocked (insert x A)) _ _ _
    ⟨x,Set.mem_insert _ _,by simp⟩,ENNReal.toReal_mul, ENNReal.toReal_ofReal p.property.1]
  exact le_rfl

end C710.NoSquare
