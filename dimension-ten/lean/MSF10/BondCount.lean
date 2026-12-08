import MSF10.JpowBridge

/-! The factorial walk count in the third conjunct of `claim25`. -/

noncomputable section

namespace MSF10

open WP2 (Site)
open MSF.Highdim (spreadAdj)
open scoped BigOperators

open private bondAvoidingCount from MSF10.Statements
open private adj_iff_unit_sub unitStep_iff_signed from MSF10.Subcritical

namespace BondCount

/-- The endpoint of the walks in the count. -/
def endpoint : Site dd := fun i => if i.val < 9 then 1 else 0

/-- The set whose cardinality is the third-conjunct count. -/
def walks : Set (Fin (9 + 1) → Site dd) :=
  {w | w 0 = 0 ∧ w (Fin.last 9) = endpoint ∧
    (∀ i : Fin 9, spreadAdj 1 (w i.castSucc) (w i.succ)) ∧
    Function.Injective (fun i : Fin 9 => s(w i.castSucc, w i.succ))}

/-- [PROVED] The walks in the count lie in the finite set of adjacent walks from zero. -/
theorem walks_finite : walks.Finite :=
  (finite_walks 9).subset fun _ hw => ⟨hw.1, hw.2.2.1⟩

/-- [PROVED] The sum of the step displacements is the endpoint displacement. -/
theorem sum_displacements {n : ℕ} (w : Fin (n + 1) → Site dd) :
    (∑ i : Fin n, (w i.succ - w i.castSucc)) = w (Fin.last n) - w 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  have h := (Fin.sum_univ_succ w).symm.trans (Fin.sum_univ_castSucc w)
  simpa only [add_comm] using h

/-- [PROVED] The ordered steps of a walk to `endpoint` are a permutation of the first nine
positive coordinate steps. -/
theorem exists_step_perm {w : Fin (9 + 1) → Site dd} (h0 : w 0 = 0)
    (hlast : w (Fin.last 9) = endpoint)
    (hadj : ∀ i : Fin 9, spreadAdj 1 (w i.castSucc) (w i.succ)) :
    ∃ σ : Equiv.Perm (Fin 9),
      ∀ i : Fin 9, w i.succ = w i.castSucc + basisSite (σ i).castSucc := by
  have hstep (i : Fin 9) := unitStep_iff_signed.mp (adj_iff_unit_sub.mp (hadj i))
  choose coord sign hsign hdiff using hstep
  have hsum : (∑ i : Fin 9, Pi.single (coord i) (sign i)) = endpoint := by
    simp_rw [← hdiff]
    rw [sum_displacements, hlast, h0, sub_zero]

  -- The signed coordinate sum rises by nine in nine steps, each contributing at most one.
  have hend : (∑ j : Fin dd, endpoint j) = (9 : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    have hfirst (j : Fin 9) : endpoint j.castSucc = 1 := ite_eq_left j.isLt
    have hzero : endpoint (Fin.last 9) = 0 := rfl
    rw [hzero]
    simp [hfirst]
  have hsigned : (∑ i : Fin 9, sign i) = (9 : ℤ) := by
    calc
      _ = ∑ i : Fin 9, ∑ j : Fin dd, Pi.single (coord i) (sign i) j := by
        simp [Pi.single_apply]
      _ = ∑ j : Fin dd, (∑ i : Fin 9, Pi.single (coord i) (sign i)) j := by
        simp_rw [Finset.sum_apply]
        rw [Finset.sum_comm]
      _ = 9 := by rw [hsum, hend]
  have hle (i : Fin 9) (_ : i ∈ Finset.univ) : sign i ≤ (1 : ℤ) := by
    rcases hsign i with hi | hi <;> omega
  have hpositive (i : Fin 9) : sign i = 1 :=
    (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa using hsigned) i (Finset.mem_univ _)

  -- Each endpoint coordinate now counts the steps that used it.
  have hfiber (j : Fin dd) :
      ((Finset.univ.filter (fun i : Fin 9 => j = coord i)).card : ℤ) = endpoint j := by
    simpa only [Finset.sum_apply, hpositive, Pi.single_apply, Finset.sum_boole]
      using congrFun hsum j
  have hrange (i : Fin 9) : (coord i).val < 9 := by
    have hmem : i ∈ Finset.univ.filter (fun k : Fin 9 => coord i = coord k) := by simp
    have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
    by_contra hi
    have h := hfiber (coord i)
    rw [endpoint, ite_eq_right hi] at h
    omega
  have hinj : Function.Injective coord := by
    intro i j hij
    have h := hfiber (coord i)
    rw [endpoint, ite_eq_left (hrange i)] at h
    have hcard : (Finset.univ.filter (fun k : Fin 9 => coord i = coord k)).card ≤ 1 := by
      omega
    exact Finset.card_le_one_iff.mp hcard (by simp) (by simp [hij])
  let step (i : Fin 9) : Fin 9 := ⟨(coord i).val, hrange i⟩
  have hstep_inj : Function.Injective step := by
    intro i j hij
    exact hinj (Fin.ext (congrArg (fun k : Fin 9 => k.val) hij))
  refine ⟨Equiv.ofBijective step ((Fintype.bijective_iff_injective_and_card step).mpr
    ⟨hstep_inj, rfl⟩), fun i => ?_⟩
  change w i.succ = w i.castSucc + basisSite (coord i)
  simpa [basisSite, hpositive i, add_comm] using (sub_eq_iff_eq_add.mp (hdiff i))

/-- The permutation that records the coordinate of each step. -/
def stepPerm (w : walks) : Equiv.Perm (Fin 9) :=
  (exists_step_perm w.property.1 w.property.2.1 w.property.2.2.1).choose

/-- [PROVED] Each walk step is the basis site specified by `stepPerm`. -/
theorem stepPerm_spec (w : walks) (i : Fin 9) :
    w.val i.succ = w.val i.castSucc + basisSite (stepPerm w i).castSucc :=
  (exists_step_perm w.property.1 w.property.2.1 w.property.2.2.1).choose_spec i

/-- The vertex reached by summing the first `j` steps in the given coordinate order. -/
def prefixWalk (step : Fin 9 → Fin dd) (j : Fin (9 + 1)) : Site dd :=
  ∑ i : Fin j.val, basisSite (step (i.castLE (Nat.lt_succ_iff.mp j.isLt)))

/-- [PROVED] The next prefix adds exactly one basis site. -/
theorem prefixWalk_succ (step : Fin 9 → Fin dd) (i : Fin 9) :
    prefixWalk step i.succ = prefixWalk step i.castSucc + basisSite (step i) :=
  Fin.sum_univ_castSucc (fun j : Fin (i.val + 1) =>
    basisSite (step (j.castLE (Nat.succ_le_of_lt i.isLt))))

/-- The walk obtained by taking the positive coordinate steps in permutation order. -/
def permWalk (σ : Equiv.Perm (Fin 9)) : walks := by
  let w := prefixWalk fun i => (σ i).castSucc
  have h0 : w 0 = 0 := by simp [w, prefixWalk]
  have hlast : w (Fin.last 9) = endpoint := by
    change (∑ i : Fin 9, basisSite (σ i).castSucc) = endpoint
    rw [Equiv.sum_comp σ (fun i : Fin 9 => basisSite i.castSucc)]
    funext k
    rw [Finset.sum_apply]
    by_cases hk : k.val < 9
    · let k' : Fin 9 := ⟨k.val, hk⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      rw [endpoint, ite_eq_left hk, Finset.sum_eq_single k']
      · simp [basisSite, ← hcast]
      · intro i _ hi
        have hne : k ≠ i.castSucc := fun h =>
          hi (Fin.castSucc_injective _ (h.symm.trans hcast.symm))
        rw [basisSite, Pi.single_eq_of_ne hne]
      · simp
    · rw [endpoint, ite_eq_right hk]
      apply Finset.sum_eq_zero
      intro i _
      have hne : k ≠ i.castSucc := fun h => hk (by rw [h]; exact i.isLt)
      rw [basisSite, Pi.single_eq_of_ne hne]
  have hadj (i : Fin 9) : spreadAdj 1 (w i.castSucc) (w i.succ) := by
    have hstep : w i.succ = w i.castSucc + basisSite (σ i).castSucc := prefixWalk_succ _ i
    apply adj_iff_unit_sub.mpr
    rw [hstep, add_sub_cancel_left]
    exact unitStep_iff_signed.mpr ⟨(σ i).castSucc, 1, Or.inl rfl, rfl⟩
  have hend : latticeL1 endpoint = 9 := by
    unfold latticeL1
    rw [Fin.sum_univ_castSucc]
    have hfirst (i : Fin 9) : (endpoint i.castSucc).natAbs = 1 :=
      congrArg Int.natAbs (show endpoint i.castSucc = 1 from ite_eq_left i.isLt)
    have hzero : (endpoint (Fin.last 9)).natAbs = 0 := rfl
    rw [hzero]
    simp [hfirst]
  have hnorm : ∀ j : Fin (9 + 1), latticeL1 (w j) = j.val :=
    latticeL1_walk_tight w h0 hadj (by rw [hlast, hend])
  refine ⟨w, h0, hlast, hadj, ?_⟩
  intro i j h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Fin.ext (by simpa only [hnorm, Fin.val_castSucc] using congrArg latticeL1 h.1)
  · have h₁ := congrArg latticeL1 h.1
    have h₂ := congrArg latticeL1 h.2
    simp only [hnorm, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega

/-- [PROVED] The walk from a permutation has the prescribed next step. -/
theorem permWalk_step (σ : Equiv.Perm (Fin 9)) (i : Fin 9) :
    (permWalk σ).val i.succ = (permWalk σ).val i.castSucc + basisSite (σ i).castSucc :=
  prefixWalk_succ (fun j => (σ j).castSucc) i

/-- [PROVED] Step order and partial sums give inverse maps between the walks and permutations. -/
def walkEquivPerm : walks ≃ Equiv.Perm (Fin 9) where
  toFun := stepPerm
  invFun := permWalk
  left_inv w := by
    apply Subtype.ext
    funext j
    induction j using Fin.induction with
    | zero => exact (permWalk (stepPerm w)).property.1.trans w.property.1.symm
    | succ i ih => rw [permWalk_step, stepPerm_spec w i, ih]
  right_inv σ := by
    apply Equiv.ext
    intro i
    have hstep := (stepPerm_spec (permWalk σ) i).symm.trans (permWalk_step σ i)
    have hsite := add_left_cancel hstep
    apply Fin.castSucc_injective 9
    by_contra hne
    have h := congrFun hsite (stepPerm (permWalk σ) i).castSucc
    simp [basisSite, Pi.single_eq_of_ne hne] at h

end BondCount

/-- [PROVED] The third conjunct of `claim25`. -/
theorem claim25_bondAvoidingCount :
    bondAvoidingCount 9 (fun i => if i.val < 9 then 1 else 0) = Nat.factorial 9 := by
  change BondCount.walks.ncard = Nat.factorial 9
  let _ : Fintype BondCount.walks := BondCount.walks_finite.fintype
  calc
    _ = Fintype.card BondCount.walks := (Set.fintypeCard_eq_ncard _).symm
    _ = Fintype.card (Equiv.Perm (Fin 9)) := Fintype.card_congr BondCount.walkEquivPerm
    _ = Nat.factorial 9 := by rw [Fintype.card_perm, Fintype.card_fin]

end MSF10
