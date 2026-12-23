module

public import C710.Proofs.Returns
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section


/-! Signed coordinate orbits used for uniform endpoint estimates in §4.3. -/

noncomputable section
namespace C710.Orbit

open Finset Numeric

variable {d : ℕ}

/-- N27, line 744. The coordinates on which x is nonzero. -/
def support (x : Site d) : Finset (Fin d) := univ.filter fun i => x i ≠ 0

/-- N26–N27, lines 740–744. Distinct sites in the signed permutation orbit. -/
def sites (x : Site d) : Finset (Site d) :=
  univ.image (fun a : Equiv.Perm (Fin d) × (Fin d → Bool) => signedPerm a.1 a.2 x)

theorem mem_sites (x y : Site d) :
    y ∈ sites x ↔ ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool), signedPerm σ ε x = y := by
  simp [sites]

/-- N27, line 744. Permutations transport the support, and sign choices preserve it. -/
theorem support_eq (x : Site d) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
    support (signedPerm σ ε x) = (support x).map σ.symm.toEmbedding := by
  ext i
  rw [mem_map_equiv]
  unfold support
  rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  change (if ε i then -x (σ i) else x (σ i)) ≠ 0 ↔ x (σ i) ≠ 0
  split <;> simp

/-- N27, line 744. Every k-element support occurs with at least 2^k distinct signs. -/
theorem signs (x : Site d) (s : Finset (Fin d)) (hs : s.card = (support x).card) :
    2 ^ s.card ≤ ((sites x).filter fun y => support y = s).card := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (support x) s hs.symm
  let f := fun t : Finset (Fin d) => signedPerm σ.symm (fun i => decide (i ∈ t)) x
  have hf (t) : support (f t) = s := by simpa [f, support_eq] using hσ
  rw [← card_powerset]
  apply card_le_card_of_injOn f
  · intro t _
    exact mem_filter.mpr ⟨(mem_sites _ _).mpr ⟨_, _, rfl⟩, hf t⟩
  intro t ht u hu he
  have ht' := mem_powerset.mp ht
  have hu' := mem_powerset.mp hu
  ext i
  by_cases hi : i ∈ s
  · have hn : x (σ.symm i) ≠ 0 := by
      rw [← hσ, mem_map_equiv] at hi
      exact (mem_filter.mp hi).2
    have hh := congrFun he i
    by_cases hit : i ∈ t <;> by_cases hiu : i ∈ u <;>
      simp [f, signedPerm, hit, hiu] at hh ⊢ <;> omega
  · exact iff_of_false (mt (@ht' i) hi) (mt (@hu' i) hi)

/-- N27, line 744. Sum over support fibres to get 2^k times binom(d,k). -/
theorem card_lower (x : Site d) :
    2 ^ (support x).card * d.choose (support x).card ≤ (sites x).card := by
  let A := powersetCard (support x).card (univ : Finset (Fin d))
  have hm : Set.MapsTo (support (d := d)) ↑(sites x) ↑A := by
    intro y hy
    obtain ⟨σ, ε, rfl⟩ := (mem_sites x y).mp hy
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [support_eq, card_map]⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _t ∈ A, 2 ^ (support x).card := by
      rw [sum_const, smul_eq_mul, mul_comm]
      simp [A]
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      have he := (mem_powersetCard.mp ht).2
      simpa only [he] using signs x t he

/-- N27, line 744. The smallest bound over 2 ≤ k ≤ 10 is 180. -/
theorem at_least_180 (x : Site 10) (hx : 2 ≤ (support x).card) : 180 ≤ (sites x).card := by
  have hu : (support x).card ≤ 10 := by simpa using card_le_univ (support x)
  refine le_trans ?_ (card_lower x)
  generalize (support x).card = k at *
  interval_cases k <;> decide

/-- N27, line 744. The unique orbit point cancelling x is −x. -/
theorem cancel_site (x : Site d) :
    -x ∈ sites x ∧ (sites x).filter (fun y => x + y = 0) = {-x} := by
  have hm : -x ∈ sites x := by
    apply (mem_sites _ _).mpr
    exact ⟨Equiv.refl _, fun _ => true, rfl⟩
  refine ⟨hm, ?_⟩
  ext y
  rw [mem_filter, mem_singleton]
  exact ⟨fun hy => by simpa using congrArg (fun a => -x + a) hy.2,
    by rintro rfl; exact ⟨hm, add_neg_cancel _⟩⟩

/-- N27, line 744. The parity of the taxicab norm is additive. -/
theorem parity (x y : Site d) : l1 (x + y) % 2 = (l1 x + l1 y) % 2 := by
  unfold l1
  rw [← sum_add_distrib]
  generalize (univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Pi.add_apply, Nat.add_mod, ih,
      Nat.add_mod ((x i).natAbs + (y i).natAbs)]
    have he : (x i + y i).natAbs % 2 = ((x i).natAbs + (y i).natAbs) % 2 := by omega
    rw [he]

/-- N27, line 744. All displacements except the cancellation have positive
even ℓ¹ length, in particular at least two. -/
theorem other_lengths {x y : Site d} (hy : y ∈ sites x) (hn : y ≠ -x) :
    2 ≤ l1 (x + y) ∧ Even (l1 (x + y)) := by
  have hl : l1 y = l1 x := by
    obtain ⟨σ, ε, rfl⟩ := (mem_sites x y).mp hy
    exact Geometry.l1_invariant _ _ _
  have hne : l1 (x + y) ≠ 0 := by
    intro he
    apply hn
    simpa using congrArg (fun a => -x + a) (l1_eq_zero.mp he)
  have hh := parity x y
  rw [hl] at hh
  rw [Nat.even_iff]
  omega

end C710.Orbit
