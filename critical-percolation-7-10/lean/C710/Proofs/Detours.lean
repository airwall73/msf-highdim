import C710.Proofs.Numeric

/-! The independent three-bond detours of §4, line 543. -/

namespace C710.Detours

open MeasureTheory Numeric Percolation

section Cylinders

variable {V ι : Type*}

/-- The edges in K must be open, while each specified block must have a closed bond. -/
def avoid (F : ι → Finset (Sym2 V)) (s : Finset ι) (K : Finset (Sym2 V)) :
    Set (BondConfig V) :=
  {ω | (K : Set (Sym2 V)) ⊆ ω ∧ ∀ i ∈ s, ¬ (F i : Set (Sym2 V)) ⊆ ω}

private theorem measurable_open (K : Finset (Sym2 V)) :
    MeasurableSet {ω : BondConfig V | (K : Set (Sym2 V)) ⊆ ω} := by
  have he : {ω : BondConfig V | (K : Set (Sym2 V)) ⊆ ω} =
      ⋂ e ∈ (K : Set (Sym2 V)), {ω | e ∈ ω} := by
    ext ω
    simp [Set.subset_def]
  rw [he]
  exact MeasurableSet.biInter K.countable_toSet fun _ _ => measurableSet_mem _

private theorem measurable_avoid (F : ι → Finset (Sym2 V)) (s : Finset ι)
    (K : Finset (Sym2 V)) : MeasurableSet (avoid F s K) := by
  have he : avoid F s K = {ω | (K : Set (Sym2 V)) ⊆ ω} ∩
      ⋂ i ∈ (s : Set ι), {ω | (F i : Set (Sym2 V)) ⊆ ω}ᶜ := by
    ext ω
    simp [avoid]
  rw [he]
  exact (measurable_open K).inter
    (MeasurableSet.biInter s.countable_toSet fun i _ => (measurable_open _).compl)

/-- Line 543. Finite cylinder independence for avoiding disjoint open blocks of size r,
even with a disjoint set K of required open bonds. -/
theorem avoid_probability (G : SimpleGraph V) (p : unitInterval) (F : ι → Finset (Sym2 V))
    (r : ℕ) (hsize : ∀ i, (F i).card = r)
    (hF : ∀ i, (F i : Set (Sym2 V)) ⊆ G.edgeSet)
    (hd : Pairwise (fun i j => Disjoint (F i) (F j)))
    (s : Finset ι) (K : Finset (Sym2 V)) (hK : (K : Set (Sym2 V)) ⊆ G.edgeSet)
    (hk : ∀ i ∈ s, Disjoint K (F i)) :
    (bondPercolation G p).real (avoid F s K) =
      (p : ℝ) ^ K.card * (1 - (p : ℝ) ^ r) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    simpa [avoid] using bondPercolation_real_setOf_subset G p K hK
  | @insert i s hi ih =>
    have hk' (j) (hj : j ∈ s) := hk j (Finset.mem_insert_of_mem hj)
    have hkc : (↑(K ∪ F i) : Set (Sym2 V)) ⊆ G.edgeSet := by
      rw [Finset.coe_union]
      exact Set.union_subset hK (hF i)
    have hkd (j) (hj : j ∈ s) : Disjoint (K ∪ F i) (F j) :=
      Finset.disjoint_union_left.mpr ⟨hk' j hj, hd (by rintro rfl; contradiction)⟩
    have he : avoid F (insert i s) K = avoid F s K \ avoid F s (K ∪ F i) := by
      ext ω
      simp only [avoid, Set.mem_ofPred_eq, Finset.coe_union, Set.union_subset_iff,
        Set.mem_sdiff, Finset.forall_mem_insert]
      tauto
    have hsub : avoid F s (K ∪ F i) ⊆ avoid F s K := by
      intro ω h
      exact ⟨Set.Subset.trans (by simp) h.1, h.2⟩
    rw [he, measureReal_sdiff hsub (measurable_avoid _ _ _), ih K hK hk', ih _ hkc hkd,
      Finset.card_union_of_disjoint (hk i (Finset.mem_insert_self _ _)), hsize,
      Finset.card_insert_of_notMem hi, pow_add, pow_succ]
    ring

end Cylinders

/-! Each transverse unit vector u labels the route 0, u, e + u, e. -/

abbrev Direction := Bool × Fin 9

def e : Site 10 := Pi.single 0 1

def shift (i : Direction) : Site 10 :=
  Pi.single i.2.succ (if i.1 then 1 else -1)

def bonds (i : Direction) : Finset (Sym2 (Site 10)) :=
  {s(0, shift i), s(shift i, e + shift i), s(e + shift i, e)}

def offAxis (x : Site 10) : Site 10 := x - Pi.single 0 (x 0)

private theorem e_ne : e ≠ 0 := by
  intro h
  simpa [e] using congrFun h 0

private theorem shift_ne (i : Direction) : shift i ≠ 0 := by
  intro h
  have := congrFun h i.2.succ
  cases i with
  | mk b j => cases b <;> simp [shift] at this

private theorem shift_inj : Function.Injective shift := by
  rintro ⟨a, i⟩ ⟨b, j⟩ he
  have h := congrFun he i.succ
  by_cases hij : i = j
  · subst j
    cases a <;> cases b <;> simp_all [shift]
  · cases a <;> simp [shift, hij] at h

private theorem off_e : offAxis e = 0 := by simp [offAxis, e]

private theorem off_shift (i : Direction) : offAxis (shift i) = shift i := by
  simp [offAxis, shift, Ne.symm (Fin.succ_ne_zero i.2)]

private theorem off_sum (i : Direction) : offAxis (e + shift i) = shift i := by
  have h0 : shift i 0 = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm _
  simp [offAxis, h0, e]

private theorem bond_labels {i : Direction} {b : Sym2 (Site 10)} (h : b ∈ bonds i) :
    (∃ x ∈ b, offAxis x = shift i) ∧ (∀ x ∈ b, offAxis x = 0 ∨ offAxis x = shift i) := by
  have hz : offAxis 0 = 0 := by simp [offAxis]
  simp only [bonds, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;>
    simp [Sym2.mem_iff, or_imp, hz, off_e, off_shift, off_sum] <;>
    intro x <;> constructor <;> rintro rfl <;> simp [hz, off_e, off_shift, off_sum]

/-- E04, line 543. Distinct transverse directions label disjoint sets of unordered bonds. -/
theorem disjoint_bonds : Pairwise (fun i j => Disjoint (bonds i) (bonds j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro b hi hj
  obtain ⟨x, hx, he⟩ := (bond_labels hi).1
  rcases (bond_labels hj).2 x hx with hz | h
  · exact shift_ne i (he.symm.trans hz)
  · exact hij (shift_inj (he.symm.trans h))

/-- E04, line 543. None of the detours uses the bond conditioned to be vacant. -/
theorem avoids_first (i : Direction) : Disjoint {s(0, e)} (bonds i) := by
  apply Finset.disjoint_left.mpr
  intro b hb hi
  obtain rfl := Finset.mem_singleton.mp hb
  obtain ⟨x, hx, he⟩ := (bond_labels hi).1
  apply shift_ne i
  rw [← he]
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · simp [offAxis]
  · exact off_e

/-- E04, line 543. Each square detour contains exactly three different bonds. -/
theorem three_bonds (i : Direction) : (bonds i).card = 3 := by
  have h1 : shift i ≠ e := fun h => shift_ne i
    ((off_shift i).symm.trans ((congrArg offAxis h).trans off_e))
  have h2 : e + shift i ≠ 0 := by
    intro h
    have h' := congrArg offAxis h
    rw [off_sum] at h'
    exact shift_ne i (by simpa [offAxis] using h')
  simp [bonds, Finset.card_insert_of_notMem, shift_ne i, (shift_ne i).symm,
    e_ne, e_ne.symm, h1, h2.symm]

private theorem nn_edge (x y : Site 10) (hd : l1 (y - x) = 1) :
    s(x, y) ∈ (graph nnSteps).edgeSet := by
  rw [SimpleGraph.mem_edgeSet, graph_adj]
  · exact ⟨by rw [hd]; decide, hd.le⟩
  · simp [nnSteps, ballSteps, l1]
  · intro z hz
    simpa [nnSteps, ballSteps, l1] using hz

private theorem first_edge : s(0, e) ∈ (graph nnSteps).edgeSet := by
  apply nn_edge
  simp [l1, e, Pi.single_apply, apply_ite Int.natAbs]

private theorem bonds_edges (i : Direction) : (bonds i : Set _) ⊆ (graph nnSteps).edgeSet := by
  have hs : l1 (shift i) = 1 := by
    obtain ⟨b, j⟩ := i
    cases b <;> simp [l1, shift, Pi.single_apply, apply_ite Int.natAbs]
  intro b hb
  simp only [Finset.mem_coe, bonds, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact nn_edge _ _ (by simpa using hs)
  · apply nn_edge
    simp [l1, e, Pi.single_apply, apply_ite Int.natAbs]
  · apply nn_edge
    simpa [l1] using hs

/-- E04, line 543. Opening a complete detour produces an open path between the endpoints. -/
theorem detour_connects {ω : Configuration 10} {i : Direction}
    (hi : (bonds i : Set _) ⊆ ω) : ω ∈ connection 0 e := by
  have reach {x y : Site 10} (h : s(x, y) ∈ bonds i) : (openGraph ω).Reachable x y := by
    by_cases he : x = y
    · subst y
      exact SimpleGraph.Reachable.refl _
    exact ((openGraph_adj ω _ _).mpr ⟨hi h, he⟩).reachable
  exact (reach (x := 0) (y := shift i) (by simp [bonds])).trans
    ((reach (y := e + shift i) (by simp [bonds])).trans (reach (by simp [bonds])))

/-- E04, line 543. The exact joint probability of vacancy and no complete detour. -/
theorem vacant_avoid_probability (p : unitInterval) :
    (bondLaw nnSteps p).real (firstBondVacant ∩ avoid bonds Finset.univ ∅) =
    (1 - (p : ℝ)) * (1 - (p : ℝ) ^ 3) ^ 18 := by
  have sub : avoid bonds Finset.univ {s(0, e)} ⊆ avoid bonds Finset.univ ∅ :=
    fun _ h => ⟨by simp, h.2⟩
  have he : firstBondVacant ∩ avoid bonds Finset.univ ∅ =
      avoid bonds Finset.univ ∅ \ avoid bonds Finset.univ {s(0, e)} := by
    ext ω
    constructor
    · rintro ⟨hv, ha⟩
      exact ⟨ha, fun hk => hv (hk.1 (Finset.mem_singleton_self _))⟩
    · rintro ⟨ha, hn⟩
      exact ⟨fun h => hn ⟨by simpa using (show s(0, e) ∈ ω from h), ha.2⟩, ha⟩
  have hp := avoid_probability (graph nnSteps) p bonds 3 three_bonds bonds_edges
    disjoint_bonds Finset.univ
  rw [he, measureReal_sdiff sub (measurable_avoid _ _ _), bondLaw,
    hp ∅ (by simp) (by simp), hp {s(0, e)} (by simpa using first_edge) (fun i _ => avoids_first i)]
  norm_num [Direction]
  ring

/-- E04, line 543. The conditional disconnection probability given vacancy is at most
(1 − p³)¹⁸. Only p < 1 is needed for the conditioning event to have positive probability. -/
theorem disconnection_given_vacancy (p : unitInterval) (hp : (p : ℝ) < 1) :
    (bondLaw nnSteps p).real (firstBondVacant ∩ (connection 0 e)ᶜ) /
      (bondLaw nnSteps p).real firstBondVacant ≤ (1 - (p : ℝ) ^ 3) ^ 18 := by
  have hden : (bondLaw nnSteps p).real firstBondVacant = 1 - (p : ℝ) := by
    change (bondLaw nnSteps p).real {ω | s(0, e) ∈ ω}ᶜ = _
    rw [measureReal_compl (measurableSet_mem _), probReal_univ, bondLaw,
      bondPercolation_cylinder _ _ first_edge]
  rw [hden, div_le_iff₀ (sub_pos.mpr hp), mul_comm, ← vacant_avoid_probability]
  refine measureReal_mono ?_
  intro ω h
  exact ⟨h.1, by simp, fun _ _ hi => h.2 (detour_connects hi)⟩

/-- E04, line 543. On [p₂,p_c), the independent squares give μₚ ≤ p(1 − p₂³)¹⁸. -/
theorem mu_le (p : unitInterval) (hl : pTwo ≤ (p : ℝ)) (hu : p < pc nnSteps) :
    mu p ≤ (p : ℝ) * (1 - pTwo ^ 3) ^ 18 := by
  have hp : (p : ℝ) < 1 := lt_of_lt_of_le hu (pc nnSteps).property.2
  apply mul_le_mul_of_nonneg_left _ p.property.1
  apply (disconnection_given_vacancy p hp).trans
  have h0 : 0 ≤ pTwo := by norm_num [pTwo]
  have h1 : (p : ℝ) ^ 3 ≤ 1 := pow_le_one₀ p.property.1 hp.le
  exact pow_le_pow_left₀ (sub_nonneg.mpr h1) (sub_le_sub_left (pow_le_pow_left₀ h0 hl 3) 1) 18

/-- E05, line 543. The first bootstrap function is 19p on the whole subcritical interval. -/
theorem first_eq (p : unitInterval) (hl : pTwo ≤ (p : ℝ)) (hu : p < pc nnSteps) :
    F1 p = 19 * (p : ℝ) :=
  F1_eq p hl (mu_le p hl hu)

end C710.Detours
