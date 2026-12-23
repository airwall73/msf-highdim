module

public import C710.Proofs.Numeric

@[expose] public section


/-! The step sets of the main theorem satisfy all the standing lattice hypotheses. -/

namespace C710.Geometry

open Numeric

variable {d : ℕ}

theorem generates_of_units (S : Set (Site d))
    (hu : ∀ i, Pi.single i 1 ∈ S) : AddSubgroup.closure S = ⊤ := by
  apply top_unique
  intro x _
  have he : x = ∑ i, x i • (Pi.single i 1 : Site d) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he]
  exact AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (hu i)) _

theorem l1_invariant (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d) :
    l1 (signedPerm σ ε x) = l1 x := by
  simpa [l1, signedPerm, apply_ite Int.natAbs] using Equiv.sum_comp σ (fun i => (x i).natAbs)

/-- G14, lines 49–55 and 108. Every positive-radius punctured ball is admissible. -/
theorem ball_admissible (d R : ℕ) (hR : 0 < R) : Admissible (ballSteps d R) where
  finite := (fullBall_finite d R).subset fun _ h => h.2
  nonzero := by simp [ballSteps, l1]
  symmetric := by
    intro x hx
    simpa [ballSteps, l1] using hx
  generates := by
    apply generates_of_units
    intro i
    simpa [ballSteps, l1, Pi.single_apply, apply_ite Int.natAbs] using (show 1 ≤ R from hR)
  invariant := by
    intro σ ε x
    simp only [ballSteps, Set.mem_ofPred_eq, l1_invariant]

theorem cube_eq (d : ℕ) :
    cubeSteps d = Set.Icc (fun _ => -1) (fun _ => 1) \ {0} := by
  ext x
  change (x ≠ 0 ∧ ∀ i, (x i).natAbs ≤ 1) ↔
    ((∀ i, -1 ≤ x i) ∧ (∀ i, x i ≤ 1)) ∧ x ≠ 0
  constructor
  · rintro ⟨hne, hx⟩
    exact ⟨⟨fun i => by have := hx i; omega, fun i => by have := hx i; omega⟩, hne⟩
  · rintro ⟨⟨hl, hu⟩, hne⟩
    exact ⟨hne, fun i => by have := hl i; have := hu i; omega⟩

/-- G14, lines 49–55 and 108. The punctured ternary cube is admissible in every dimension. -/
theorem cube_admissible (d : ℕ) : Admissible (cubeSteps d) where
  finite := by rw [cube_eq]; exact (Set.finite_Icc _ _).sdiff
  nonzero := by simp [cubeSteps]
  symmetric := by
    intro x hx
    simpa [cubeSteps] using hx
  generates := by
    apply generates_of_units
    intro i
    constructor
    · intro h
      simpa using congrFun h i
    · intro j
      by_cases h : j = i <;> simp [h]
  invariant := by
    intro σ ε x
    have he : signedPerm σ ε x = 0 ↔ x = 0 := by
      rw [← l1_eq_zero, ← l1_eq_zero (x := x), l1_invariant]
    simp only [cubeSteps, Set.mem_ofPred_eq, ne_eq, he]
    have ha (i) : (signedPerm σ ε x i).natAbs = (x (σ i)).natAbs := by
      simp [signedPerm, apply_ite Int.natAbs]
    simp only [ha]
    exact and_congr_right' (σ.surjective.forall (p := fun j => (x j).natAbs ≤ 1)).symm

/-- Lines 434–437 and 916. The punctured cube has exactly 3^d − 1 steps. -/
theorem degree_cube (d : ℕ) : degree (cubeSteps d) = 3 ^ d - 1 := by
  rw [degree, cube_eq, Set.ncard_sdiff_singleton_of_mem, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Pi.card_Icc]
  · norm_num [Int.card_Icc]
  · exact ⟨fun _ => by change (-1 : ℤ) ≤ 0; decide, fun _ => by change (0 : ℤ) ≤ 1; decide⟩

end C710.Geometry
