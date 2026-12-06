import MSF.Highdim.StatementsA
import MSF.Highdim.StatementsB

/-! Logical dependencies of the main theorem and the critical two-point criterion. -/

namespace MSF.Highdim

open WP2 (Site rad)

/-- Fitzner and van der Hofstad, *Mean-field behavior for nearest-neighbor percolation
in d > 10* (arXiv:1506.07977v2), Theorem 1.4 (two-point function asymptotics).
The manuscript uses this input at lines 3041–3043. -/
structure FitznerVanderHofstadInput : Prop where
  meanField : ∀ d : ℕ, 11 ≤ d → MeanField d 1

/-- Hara, van der Hofstad and Slade, *Critical two-point functions and the lace expansion
for spread-out high-dimensional percolation and related models* (arXiv:math-ph/0011046),
Definition 1.1 and the percolation case of Theorem 1.2. The manuscript takes the uniform
step distribution on the punctured ℓ¹ ball at lines 3044–3049. -/
structure HaraVanderHofstadSladeInput : Prop where
  meanField : ∀ d : ℕ, 6 < d → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → MeanField d R

open private fullPrimNext fullPrimVisited from MSF.Highdim.StatementsA in
open private ordinaryPrimNext ordinaryPrimSites from MSF.Highdim.StatementsB in
/-- The two Prim recursions agree, since their common seed is always visited. -/
private theorem fullPrimVisited_eq_ordinaryPrimSites {d R : ℕ}
    (ω : SpreadWgt d R) (o : Site d) (n : ℕ) :
    fullPrimVisited ω o n = ordinaryPrimSites ω {o} n := by
  have seed_mem (m : ℕ) : o ∈ fullPrimVisited ω o m := by
    induction m with
    | zero => exact Finset.mem_singleton_self o
    | succ m ih => exact Finset.mem_insert_of_mem ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullPrimVisited, ordinaryPrimSites, ← ih]
    dsimp only [fullPrimNext, ordinaryPrimNext]
    split
    · rfl
    · simp only [Finset.insert_eq_of_mem (seed_mem n)]

open private mainConclusion invasionProb invasionSites forestProb from MSF.Highdim.StatementsA in
/-- The upper bounds and the two lower bounds imply the criterion (lines 3033–3039). -/
theorem criterion_of_upper_and_lowers :
    paperPropUpper → paperPropForestLower → paperPropInvasionLower → paperThmCriterion := by
  intro upper forestLower invasionLower
  unfold paperPropUpper at upper
  unfold paperPropForestLower at forestLower
  unfold paperPropInvasionLower at invasionLower
  unfold paperThmCriterion
  intro d R mf
  unfold mainConclusion
  obtain ⟨⟨C, hC, upperBounds⟩, hTrees⟩ := upper d R mf
  obtain ⟨cForest, hcForest, forestBounds⟩ := forestLower d R mf
  obtain ⟨cInvasion, hcInvasion, invasionBounds⟩ := invasionLower d R mf
  have k_pos (j : ℝ) (x : Site d) : 0 < k j x :=
    Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + (rad x : ℝ)) _
  refine ⟨⟨min cInvasion cForest, lt_min hcInvasion hcForest, C, hC,
    fun x => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, hTrees⟩
  · have hx : cInvasion * k 4 x ≤ invasionProb d R x := by
      simpa only [invasionProb, invasionSites, Set.mem_ofPred_eq,
        fullPrimVisited_eq_ordinaryPrimSites] using invasionBounds x
    have hmin := mul_le_mul_of_nonneg_right (min_le_left cInvasion cForest) (k_pos 4 x).le
    linarith only [hmin, hx]
  · exact (upperBounds x).1
  · have hx : cForest * k 6 x ≤ forestProb d R x := forestBounds x
    have hmin := mul_le_mul_of_nonneg_right (min_le_right cInvasion cForest) (k_pos 6 x).le
    linarith only [hmin, hx]
  · exact (upperBounds x).2

/-- The two external inputs give the two cases of the main theorem (lines 3041–3050). -/
theorem main_of_criterion :
    FitznerVanderHofstadInput → HaraVanderHofstadSladeInput → paperThmCriterion → paperThmMain := by
  intro nearestNeighbor spreadOut criterion
  unfold paperThmMain
  constructor
  · intro d hd
    exact criterion d 1 (nearestNeighbor.meanField d hd)
  · intro d hd
    obtain ⟨R₀, meanField⟩ := spreadOut.meanField d (Nat.lt_of_succ_le hd)
    refine ⟨R₀, ?_⟩
    intro R _ hR
    exact criterion d R (meanField R hR)

end MSF.Highdim
