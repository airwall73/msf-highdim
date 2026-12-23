module

public import C710.Proofs.CriterionCut
public import C710.Proofs.LineCapacity

@[expose] public section


/-! Passage from induced finite graphs to the lattice in §2.2. -/

noncomputable section
namespace C710.Exhaustion

open Filter Topology MeasureTheory Percolation Lace Finset
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}
  {V W : Finset (Site d)} {x y : Site d}

/-- L02, lines 176–195. Restrict the same Bernoulli configuration to
the induced subgraph on V. In particular boundary edges are absent. -/
def inside (V : Finset (Site d)) (ω : Configuration d) : Configuration d :=
  {e | e ∈ ω ∧ ∃ u ∈ V, ∃ v ∈ V, e = s(u,v)}

def region (d n : ℕ) := Deconvolution.box d n

/-- L02, line 195. Every site eventually belongs to the finite volume. -/
theorem enters (x : Site d) : ∀ᶠ n in atTop, x ∈ region d n := by
  simpa [region,Deconvolution.box,Metric.mem_closedBall] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖x‖)

/-- L02, line 195. These finite volumes are nested. -/
theorem nested (d : ℕ) : Monotone (region d) := by
  intro m n h x hx
  simp only [region,Deconvolution.box,Set.Finite.mem_toFinset,Metric.mem_closedBall,
    dist_zero_right] at hx ⊢
  exact hx.trans (by exact_mod_cast h)

/-- L02, line 195. A connecting path uses only finitely many sites. -/
theorem path {ω : Configuration d} (h : ω ∈ connection x y) :
    ∀ᶠ n in atTop, inside (region d n) ω ∈ connection x y := by
  change (openGraph ω).Reachable x y at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Eventually.of_forall fun _ => SimpleGraph.Reachable.refl _
  | @tail b c _ he ih =>
    obtain ⟨hb,hne⟩ := (openGraph_adj _ _ _).mp he
    filter_upwards [ih,enters b,enters c] with n hn h1 h2
    change (openGraph _).Reachable _ _ at hn
    exact hn.trans ((openGraph_adj (inside (region d n) ω) b c).mpr ⟨⟨hb,b,h1,c,h2,rfl⟩,hne⟩).reachable

/-- L02, line 195. The finite-volume connection probability in the
induced graph. Unused isolated vertices do not affect connections in V. -/
def prob (S : Set (Site d)) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) :=
  (bondLaw S p).real (inside V ⁻¹' connection x y)

/-- L02, line 195. The finite-volume probabilities increase to the true
two-point function by continuity from below. -/
theorem prob_limit (h : Admissible S) (p : unitInterval) (x y : Site d) :
    Tendsto (fun n => prob S p (region d n) x y) atTop (𝓝 (tau S p (y-x))) := by
  let A := fun n => inside (region d n) ⁻¹' connection x y
  have hm : Monotone A := by
    intro m n hmn ω hω
    refine SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono ?_) hω
    rintro e ⟨he,u,hu,v,hv,rfl⟩
    exact ⟨he,u,nested d hmn hu,v,nested d hmn hv,rfl⟩
  have hu : (⋃ n, A n) = connection x y := by
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro n ω hω
      exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono
        (show inside (region d n) ω ⊆ ω from fun _ he => he.1)) hω
    · exact fun _ hω => Set.mem_iUnion.mpr (path hω).exists
  have ht := tendsto_measure_iUnion_atTop (μ := bondLaw S p) hm
  rw [hu] at ht
  rw [← translate h]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

/-- L02, line 195. Domination is uniform over the finite volumes. -/
theorem prob_le (h : Admissible S) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) :
    prob S p V x y ≤ tau S p (y-x) := by
  rw [← translate h]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  exact SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono
    (show inside V ω ⊆ ω from fun _ he => he.1)) hω

/-- L02, lines 187 and 195. Finite-volume Jτ, with both endpoints
of the first bond in V. The sum is over displacements from x. -/
def step (hs : S.Finite) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) : ℝ :=
  p * ∑ z ∈ hs.toFinset, if x ∈ V ∧ x+z ∈ V then prob S p V (x+z) y else 0

def tail (hs : S.Finite) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) : ℝ :=
  (if y-x = 0 then 1 else 0) + step hs p V x y

/-- L02, lines 187 and 195. Both Jτ and the continuation are nonnegative. -/
theorem step_nonneg (hs : S.Finite) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) :
    0 ≤ step hs p V x y := by
  apply mul_nonneg p.property.1
  apply sum_nonneg
  intro z _
  split
  · exact measureReal_nonneg
  exact le_rfl

/-- L02, lines 187 and 195. The finite smeared function is bounded by
its lattice counterpart, even at sites on the boundary. -/
theorem step_le (h : Admissible S) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) :
    step h.finite p V x y ≤ (p : ℝ) * ∑ z ∈ h.finite.toFinset, tau S p (y-x-z) := by
  apply mul_le_mul_of_nonneg_left _ p.property.1
  apply sum_le_sum
  intro z _
  split
  · simpa [sub_add_eq_sub_sub] using prob_le h p V (x+z) y
  exact measureReal_nonneg

/-- L02, lines 195–199. The lattice continuation equals δ + Jτ,
including the normalization z = p times the degree. -/
theorem continuation_eq (h : Admissible S) (hne : S.Nonempty) (p : unitInterval) (x : Site d) :
    continuation S p x =
      (if x = 0 then 1 else 0) + (p:ℝ) * ∑ z ∈ h.finite.toFinset, tau S p (x-z) := by
  rw [continuation,numerator,average_sum h.finite,← mul_assoc,
    show z S p * (degree S : ℝ)⁻¹ = (p:ℝ) by
      have hd := Symbol.card_pos h.finite hne
      unfold z
      field_simp]

/-- L02, line 195. A single summable majorant controls all finite
continuations at a fixed subcritical parameter. -/
theorem tail_le (h : Admissible S) (hne : S.Nonempty) (p : unitInterval)
    (V : Finset (Site d)) (x y : Site d) :
    |tail h.finite p V x y| ≤ continuation S p (y-x) := by
  rw [continuation_eq h hne,tail,abs_of_nonneg (add_nonneg
    (by split <;> norm_num) (step_nonneg _ _ _ _ _))]
  exact add_le_add le_rfl (step_le h p V x y)

/-- L02, lines 195–199. The finite continuation converges without
an assumption of translation invariance at the finite boundary. -/
theorem tail_limit (h : Admissible S) (hne : S.Nonempty) (p : unitInterval) (x y : Site d) :
    Tendsto (fun n => tail h.finite p (region d n) x y) atTop (𝓝 (continuation S p (y-x))) := by
  simp only [continuation_eq h hne,tail,step]
  apply Tendsto.const_add
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro z _
  have ht := prob_limit h p (x+z) y
  rw [sub_add_eq_sub_sub] at ht
  refine ht.congr' ?_
  filter_upwards [enters x,enters (x+z)] with n hx hz
  simp [hx,hz]

end C710.Exhaustion
