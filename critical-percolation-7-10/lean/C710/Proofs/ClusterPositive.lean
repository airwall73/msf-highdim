module

public import C710.Proofs.Taylor

@[expose] public section


/-! Positivity of the Fourier transform of connectivity, §2.3. -/

noncomputable section
namespace C710.Lace

open Finset Symbol MeasureTheory Filter Topology

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- K03, line 310. Translation invariance for the bond law itself. -/
theorem translate (h : Admissible S) (p : unitInterval) (x y : Site d) :
    (bondLaw S p).real (connection x y) = tau S p (y-x) := by
  have he : (bondLaw S p) (connection x y) = Deletion.prob S p ∅ x y := by
    rw [← Coupling.law, Measure.map_apply (Coupling.measurable_level _ _)
      (measurableSet_connection _ _)]
    simp [Deletion.prob, Deletion.event, Set.preimage]
  rw [measureReal_def, he, Deletion.unrestricted h, positiveTau,
    ENNReal.toReal_ofReal (show 0 ≤ tau S p (y-x) from measureReal_nonneg)]

/-- K03, line 310. Group a real quadratic form by the open components
of a fixed configuration. Each group contributes a square. -/
theorem component_form (s : Finset (Site d)) (v : Site d → ℝ) (ω : Configuration d) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, (connection x y).indicator (fun _ => v y * v x) ω := by
  classical
  let c := (Percolation.openGraph ω).connectedComponentMk
  have hh : ∀ x ∈ s, c x ∈ s.image c := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_nonneg fun a _ => ?_
  let t := s.filter fun y => c y = a
  have he (x : Site d) (hx : x ∈ t) :
      (∑ y ∈ s, (connection x y).indicator (fun _ => v y * v x) ω) = (∑ y ∈ t, v y) * v x := by
    rw [sum_mul]
    unfold t
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have hm : ω ∈ connection x y ↔ c y = a := by
      change (Percolation.openGraph ω).Reachable x y ↔ _
      rw [← SimpleGraph.ConnectedComponent.eq]
      change c x = c y ↔ _
      rw [(mem_filter.mp hx).2, eq_comm]
    by_cases hy : c y = a
    · rw [Set.indicator_of_mem (hm.mpr hy), ite_eq_left hy]
    rw [Set.indicator_of_notMem (mt hm.mp hy), ite_eq_right hy]
  rw [sum_congr rfl he, ← mul_sum]
  exact mul_self_nonneg _

/-- K03, line 310. Integrating the finite quadratic form proves positive
semidefiniteness of the actual percolation kernel. -/
theorem positive_form (h : Admissible S) (p : unitInterval) (s : Finset (Site d))
    (v : Site d → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, tau S p (y-x) * (v y * v x) := by
  let A := fun x y : Site d => (connection x y).indicator (fun _ => v y * v x)
  have hi (x y) : Integrable (A x y) (bondLaw S p) :=
    (integrable_const _).indicator (measurableSet_connection _ _)
  have hp : 0 ≤ ∫ ω, ∑ x ∈ s, ∑ y ∈ s, A x y ω ∂bondLaw S p :=
    integral_nonneg (component_form s v)
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))] at hp
  simp_rw [integral_finsetSum s (fun y _ => hi _ y), A,
    integral_indicator_const _ (measurableSet_connection _ _), translate h, smul_eq_mul] at hp
  exact hp

/-- K03, line 310. Cosine and sine test vectors give a finite-volume
nonnegative trigonometric polynomial. -/
theorem positive_box (h : Admissible S) (p : unitInterval) (s : Finset (Site d))
    (k : Frequency d) : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, tau S p (y-x) * Real.cos (phase k (y-x)) := by
  have ht := add_nonneg (positive_form h p s (fun y => Real.cos (phase k y)))
    (positive_form h p s (fun y => Real.sin (phase k y)))
  simpa only [phase, Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib, Real.cos_sub,
    mul_add, sum_add_distrib] using ht

/-- K03, line 310. Lattice cubes and normalized overlap with their translate. -/
def cube (d n : ℕ) : Finset (Site d) := Icc 0 (fun _ => n)

def overlap (n : ℕ) (x : Site d) : ℝ :=
  ((cube d n).filter fun y => y + x ∈ cube d n).card / ((cube d n).card : ℝ)

/-- K03, line 310. Number of sites in the cube. -/
theorem cube_card (d n : ℕ) : (cube d n).card = (n+1)^d := by
  simp [cube, Pi.card_Icc, Int.card_Icc]

/-- K03, line 310. Overlap fractions are bounded by one. -/
theorem overlap_bounds (n : ℕ) (x : Site d) : 0 ≤ overlap n x ∧ overlap n x ≤ 1 := by
  unfold overlap
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (by positivity)⟩

/-- K03, line 310. A cube with m layers removed at each face is in the
intersection when every coordinate of the shift is bounded by m. -/
theorem overlap_lower (n m : ℕ) (x : Site d) (hx : ∀ i, |x i| ≤ m) :
    (((n : ℝ)+1)/(n+1+2*m))^d ≤ overlap (n+2*m) x := by
  let t : Finset (Site d) := Icc (fun _ => m) (fun _ => ↑(n+m))
  have hs : t ⊆ (cube d (n+2*m)).filter (fun y => y + x ∈ cube d (n+2*m)) := by
    intro y hy
    obtain ⟨ha,hb⟩ := mem_Icc.mp hy
    rw [mem_filter, cube, mem_Icc, mem_Icc]
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩ <;>
      have hi : (m : ℤ) ≤ y i := ha i <;>
      have hj : y i ≤ ↑(n+m) := hb i <;>
      have hk := abs_le.mp (hx i) <;> simp only [Pi.zero_apply, Pi.add_apply] <;> omega
  have ht : t.card = (n+1)^d := by
    simp [t, Pi.card_Icc, Int.card_Icc]
    congr 1
    omega
  unfold overlap
  rw [div_pow, cube_card, Nat.cast_pow, show (↑(n+2*m+1) : ℝ) = n+1+2*m by push_cast; ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := card_le_card hs
  rw [ht] at hh
  exact_mod_cast hh

/-- K03, line 310. The relative boundary vanishes at every fixed displacement. -/
theorem overlap_limit (x : Site d) : Tendsto (fun n => overlap n x) atTop (𝓝 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  have hx (i : Fin d) : |x i| ≤ m := by
    have hi := (norm_le_pi_norm x i).trans hm.le
    rw [Int.norm_eq_abs] at hi
    exact_mod_cast hi
  have hh := ((tendsto_natCast_div_add_atTop (2 * (m : ℝ))).comp
    (tendsto_add_atTop_nat 1)).pow d
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_pow] at hh
  apply (tendsto_add_atTop_iff_nat (2*m)).mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
    (fun n => overlap_lower n m x hx) (fun _ => (overlap_bounds _ x).2)

/-- K03, line 310. Count ordered pairs by displacement. -/
theorem pair_average (g : Site d → ℝ) (n : ℕ) :
    (∑' z, overlap n z * g z) =
      (∑ x ∈ cube d n, ∑ y ∈ cube d n, g (y-x)) / (cube d n).card := by
  let s := cube d n
  let A := fun x z => if x + z ∈ s then g z else 0
  have h (x : Site d) : HasSum (A x) (∑ y ∈ s, g (y-x)) := by
    let B := fun y => if y ∈ s then g (y-x) else 0
    have hb : HasSum B (∑ y ∈ s, g (y-x)) := by
      have hs : Summable B := summable_of_ne_finset_zero (s := s) fun y hy => by simp [B, hy]
      rw [← show ∑' y, B y = ∑ y ∈ s, g (y-x) by
        rw [tsum_eq_sum (s := s) (fun y hy => by simp [B,hy])]
        exact sum_congr rfl fun y hy => by simp [B,hy]]
      exact hs.hasSum
    exact ((Equiv.addLeft x).hasSum_iff.mpr hb).congr_fun
      fun z => by simp [A,B,add_comm x z]
  apply HasSum.tsum_eq
  refine ((hasSum_sum (s := s) (f := A) (a := fun x => ∑ y ∈ s, g (y-x))
    (fun x _ => h x)).div_const (s.card : ℝ)).congr_fun fun z => ?_
  have he : (∑ x ∈ s, A x z) = ((s.filter fun x => x+z ∈ s).card : ℝ) * g z := by
    rw [← sum_boole, sum_mul]
    exact sum_congr rfl fun x _ => by by_cases ht : x+z ∈ s <;> simp [A,ht]
  rw [he, overlap]
  unfold s
  ring

/-- K03, lines 310 and 602. Under subcritical summability the Fourier
transform is nonnegative, by the limit of its finite positive forms. -/
theorem positive_fourier (h : Admissible S) (hs : Summable (tau S p))
    (k : Frequency d) : 0 ≤ (fourier (tau S p) k).re := by
  let g := fun x => tau S p x * Real.cos (phase k x)
  have hg : HasSum g (fourier (tau S p) k).re := Criterion.cosine_sum hs k
  have ht : Tendsto (fun n => ∑' x, overlap n x * g x) atTop (𝓝 (∑' x, g x)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun n x => overlap n x * g x)
      hg.summable.norm (fun x => by simpa using (overlap_limit x).mul_const (g x)) ?_
    filter_upwards with n x
    rw [norm_mul, Real.norm_eq_abs (overlap _ _), abs_of_nonneg (overlap_bounds _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (overlap_bounds n x).2
  rw [← hg.tsum_eq]
  apply ge_of_tendsto ht
  filter_upwards with n
  rw [pair_average]
  exact div_nonneg (positive_box h p _ k) (Nat.cast_nonneg _)

end C710.Lace
