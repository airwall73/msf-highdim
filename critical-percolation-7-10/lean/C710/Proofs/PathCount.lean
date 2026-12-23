module

public import C710.Proofs.Geometry

@[expose] public section


/-! Nonbacktracking path counting in lines 102 and 504. -/

noncomputable section
namespace C710.PathCount

open MeasureTheory ProbabilityTheory Percolation Numeric Filter
open scoped ENNReal Topology

variable {d : ℕ} {S : Set (Site d)}

def neighbors (h : Admissible S) (x : Site d) : Finset (Site d) :=
  h.finite.toFinset.image (fun u => u + x)

theorem mem_neighbors {h : Admissible S} {x y : Site d} :
    y ∈ neighbors h x ↔ (graph S).Adj x y := by
  rw [neighbors, Finset.mem_image, graph_adj h.nonzero h.symmetric]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [add_sub_cancel_right]
    exact h.finite.mem_toFinset.mp hv
  · intro hv
    exact ⟨y - x, h.finite.mem_toFinset.mpr hv, sub_add_cancel _ _⟩

theorem card_neighbors (h : Admissible S) (x : Site d) : (neighbors h x).card = degree S := by
  rw [neighbors, Finset.card_image_of_injective _ (fun _ _ hxy => add_right_cancel hxy),
    degree, Set.ncard_eq_toFinset_card _ h.finite]

/-- Lines 102 and 504. Bond sets of trails from x, excluding the last vertex a
as a first step. Filtering out reused edges keeps every cylinder of size n. -/
def trails (h : Admissible S) : ℕ → Site d → Site d → Finset (Finset (Sym2 (Site d)))
  | 0, _, _ => {∅}
  | n + 1, x, a =>
    ((neighbors h x).erase a).biUnion fun y =>
      ((trails h n y x).filter (fun F => s(x, y) ∉ F)).image (insert s(x, y))

theorem trails_card_aux (h : Admissible S) (n : ℕ) (x a : Site d) :
    (trails h (n + 1) x a).card ≤ ((neighbors h x).erase a).card * (degree S - 1) ^ n := by
  induction n generalizing x a with
  | zero =>
    rw [trails]
    refine Finset.card_biUnion_le.trans ?_
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro y _
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp [trails]
  | succ n ih =>
    rw [trails]
    refine Finset.card_biUnion_le.trans ?_
    rw [← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro y hy
    have hadj := mem_neighbors.mp (Finset.mem_erase.mp hy).2
    have hback : x ∈ neighbors h y := mem_neighbors.mpr hadj.symm
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simpa only [Finset.card_erase_of_mem hback, card_neighbors, pow_succ'] using ih y x

/-- G15, line 504. At most m(m−1)^n unoriented bond sets can arise from n+1 steps. -/
theorem trails_card (h : Admissible S) (n : ℕ) (x : Site d) :
    (trails h (n + 1) x x).card ≤ degree S * (degree S - 1) ^ n := by
  refine (trails_card_aux h n x x).trans (Nat.mul_le_mul_right _ ?_)
  exact (Finset.card_le_card (Finset.erase_subset x _)).trans (card_neighbors h x).le

theorem trail_size (h : Admissible S) (n : ℕ) (x a : Site d)
    (F : Finset (Sym2 (Site d))) (hF : F ∈ trails h n x a) :
    F.card = n ∧ (F : Set _) ⊆ (graph S).edgeSet := by
  induction n generalizing x a F with
  | zero =>
    simp only [trails, Finset.mem_singleton] at hF
    simp [hF]
  | succ n ih =>
    rw [trails, Finset.mem_biUnion] at hF
    obtain ⟨y, hy, hyF⟩ := hF
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp hyF
    obtain ⟨hk', he⟩ := Finset.mem_filter.mp hk
    obtain ⟨hc, hs⟩ := ih y x K hk'
    have hadj := mem_neighbors.mp (Finset.mem_erase.mp hy).2
    rw [Finset.card_insert_of_notMem he, hc, Finset.coe_insert]
    exact ⟨rfl, Set.insert_subset ((graph S).mem_edgeSet.mpr hadj) hs⟩

theorem realize {ω : Configuration d} (h : Admissible S)
    (hω : ω ⊆ (graph S).edgeSet) {x y : Site d}
    (w : (openGraph ω).Walk x y) (hw : w.edges.Nodup) (a : Site d)
    (ha : a = x ∨ s(a, x) ∉ w.edges) (n : ℕ) (hn : n ≤ w.length) :
    ∃ F ∈ trails h n x a, (F : Set _) ⊆ ω ∧ ∀ b ∈ F, b ∈ w.edges := by
  induction n generalizing x a with
  | zero => exact ⟨∅, by simp [trails], by simp⟩
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | @cons x z y hx w =>
      rw [SimpleGraph.Walk.length_cons] at hn
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hw
      obtain ⟨he, hne⟩ := (openGraph_adj _ _ _).mp hx
      have hz : z ∈ neighbors h x := mem_neighbors.mpr ((graph S).mem_edgeSet.mp (hω he))
      have hza : z ≠ a := by
        rintro rfl
        rcases ha with rfl | ha
        · exact hne rfl
        · exact ha (by rw [Sym2.eq_swap]; simp)
      obtain ⟨F, hf, hfo, htail⟩ := ih w hw.2 x (Or.inr hw.1) (Nat.le_of_succ_le_succ hn)
      refine ⟨insert s(x,z) F, ?_, ?_, ?_⟩
      · rw [trails]
        refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hza, hz⟩,
          Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨hf, ?_⟩, rfl⟩⟩
        exact fun hmem => hw.1 (htail _ hmem)
      · rw [Finset.coe_insert]
        exact Set.insert_subset he hfo

      · intro b hb
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons.mpr ((Finset.mem_insert.mp hb).imp_right (htail b))

theorem walk_bound {ω : Configuration d} (h : Admissible S)
    (hω : ω ⊆ (graph S).edgeSet) {M : ℕ} (hM : ∀ z ∈ S, l1 z ≤ M)
    {x y : Site d} (w : (openGraph ω).Walk x y) : l1 (y - x) ≤ M * w.length := by
  induction w with
  | nil => simp [l1]
  | @cons x z y hx w ih =>
    have he := ((openGraph_adj _ _ _).mp hx).1
    have hz := hM _ ((graph_adj h.nonzero h.symmetric _ _).mp ((graph S).mem_edgeSet.mp (hω he)))
    rw [SimpleGraph.Walk.length_cons, Nat.mul_succ, ← sub_add_sub_cancel y z x]
    refine le_trans ?_ (Nat.add_le_add ih hz)
    unfold l1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

/-- Line 504. An infinite open cluster contains trails of every finite length. -/
theorem infinite_trail (h : Admissible S) {ω : Configuration d}
    (hω : ω ⊆ (graph S).edgeSet) (hinf : ω ∈ percolatesAt 0) (n : ℕ) :
    ∃ F ∈ trails h n 0 0, (F : Set _) ⊆ ω := by
  obtain ⟨M, hM⟩ := (h.finite.image l1).bddAbove
  obtain ⟨y, hy, hy'⟩ := Set.Infinite.exists_notMem_finite
    (show (openCluster ω 0).Infinite from hinf) (fullBall_finite d (M * n))
  obtain ⟨w, hw⟩ := (show (openGraph ω).Reachable 0 y from hy).exists_isPath
  have hlen : n ≤ w.length := by
    by_contra! hn
    have hl := walk_bound h hω (M := M) (fun z hz => hM (Set.mem_image_of_mem _ hz)) w
    rw [sub_zero] at hl
    exact hy' (hl.trans (Nat.mul_le_mul_left M hn.le))
  obtain ⟨F, hf, hs, _⟩ := realize h hω w hw.isTrail.edges_nodup 0 (Or.inl rfl) n hlen
  exact ⟨F, hf, hs⟩

/-- G15, line 504. Union bound on the infinite-cluster probability using n+1 bonds. -/
theorem theta_bound (h : Admissible S) (p : unitInterval) (n : ℕ) :
    theta (graph S) 0 p ≤ (degree S : ℝ) * (p : ℝ) *
      (((degree S - 1 : ℕ) : ℝ) * (p : ℝ)) ^ n := by
  let A := trails h (n + 1) 0 0
  let event := fun F : Finset (Sym2 (Site d)) => {ω : Configuration d | (F : Set _) ⊆ ω}
  have he : percolatesAt (0 : Site d) ≤ᵐ[bondLaw S p] ⋃ F ∈ A, event F := by
    have hao : ∀ᵐ ω ∂bondLaw S p, ω ⊆ (graph S).edgeSet := setBernoulli_ae_subset
    filter_upwards [hao] with ω hω
    intro hinf
    obtain ⟨F, hf, hs⟩ := infinite_trail h hω hinf (n + 1)
    exact Set.mem_iUnion₂.mpr ⟨F, hf, hs⟩
  calc
    _ ≤ (bondLaw S p).real (⋃ F ∈ A, event F) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
    _ ≤ ∑ F ∈ A, (bondLaw S p).real (event F) := measureReal_biUnion_finset_le _ _
    _ = ∑ _F ∈ A, (p : ℝ) ^ (n + 1) := by
      apply Finset.sum_congr rfl
      intro F hF
      obtain ⟨hc, hs⟩ := trail_size h (n + 1) 0 0 F hF
      exact (bondPercolation_real_setOf_subset _ p F hs).trans (by rw [hc])
    _ = (A.card : ℝ) * (p : ℝ) ^ (n + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((degree S * (degree S - 1) ^ n : ℕ) : ℝ) * (p : ℝ) ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (trails_card h n 0)) (pow_nonneg p.property.1 _)
    _ = _ := by rw [Nat.cast_mul, Nat.cast_pow, mul_pow, pow_succ]; ring

/-- G15, lines 102 and 504. The geometric bound forces p_c ≥ 1/(m−1) for m > 2. -/
theorem critical_lower (h : Admissible S) (hm : 2 < degree S) :
    1 / ((degree S : ℝ) - 1) ≤ (pc S : ℝ) := by
  have hm' : (2 : ℝ) < degree S := by exact_mod_cast hm
  have hden : 0 < (degree S : ℝ) - 1 := by linarith
  simp only [pc, criticalProb]
  refine le_csInf ?_ ?_
  · exact ⟨1, Or.inr rfl⟩
  rintro r (⟨hr, hpos⟩ | heq)
  · by_contra! hlt
    let p : unitInterval := ⟨r, hr⟩
    have hp : (p : ℝ) * ((degree S : ℝ) - 1) < 1 := (lt_div_iff₀ hden).mp hlt
    have hq : ((degree S - 1 : ℕ) : ℝ) * (p : ℝ) < 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ degree S), Nat.cast_one, mul_comm]
      exact hp
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (Nat.cast_nonneg _) p.property.1) hq).const_mul ((degree S : ℝ) * (p : ℝ))
    rw [mul_zero] at ht
    exact hpos.not_ge (ge_of_tendsto ht (Eventually.of_forall (theta_bound h p)))
  · rw [Set.mem_singleton_iff] at heq
    rw [heq, div_le_iff₀ hden]
    linarith

/-- G15, line 504. The rescaled critical parameter is strictly above one. -/
theorem zc_gt_one (h : Admissible S) (hm : 2 < degree S) : 1 < zc S := by
  have hm' : (2 : ℝ) < degree S := by exact_mod_cast hm
  have hp := critical_lower h hm
  unfold zc z
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  rw [← mul_div_assoc, lt_div_iff₀ (by linarith : 0 < (degree S : ℝ) - 1)]
  linarith

/-- G15, line 102. Every prescribed finite set of allowed bonds, in particular
the edges of any chosen finite path, has positive opening probability at p_c. -/
theorem finite_open_pos (h : Admissible S) (hm : 2 < degree S)
    (F : Finset (Sym2 (Site d))) (hF : (F : Set _) ⊆ (graph S).edgeSet) :
    0 < (bondLaw S (pc S)).real {ω | (F : Set _) ⊆ ω} := by
  rw [bondLaw, bondPercolation_real_setOf_subset _ _ _ hF]
  have hm' : (2 : ℝ) < degree S := by exact_mod_cast hm
  exact pow_pos ((one_div_pos.mpr (by linarith)).trans_le (critical_lower h hm)) _

end C710.PathCount
