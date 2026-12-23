module

public import C710.Proofs.Detours
public import C710.Proofs.Geometry

@[expose] public section


/-! Oriented squares for the insertion rules of lines 553–554 and 610. -/

namespace C710.Squares

open Finset Numeric

/-- A signed unit direction, represented by its axis and sign. -/
abbrev Axis := Fin 10 × Bool

def vector (a : Axis) : Site 10 := Pi.single a.1 (if a.2 then 1 else -1)

/-- Lines 553–554. Signed axes are exactly the twenty nearest-neighbour steps. -/
theorem axis_bijection : Set.BijOn vector Set.univ nnSteps := by
  have hi : Function.Injective vector := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have h := congrFun he i
    by_cases hij : i = j
    · subst j
      cases a <;> cases b <;> simp_all [vector]
    · cases a <;> simp [vector, hij] at h
  have hm : Set.MapsTo vector Set.univ nnSteps := by
    rintro ⟨i, a⟩ _
    cases a <;> simp [vector, nnSteps, ballSteps, l1, Pi.single_apply, apply_ite Int.natAbs]
  have hcard : (vector '' Set.univ).ncard = nnSteps.ncard := by
    rw [Set.ncard_image_of_injective _ hi, Set.ncard_univ, Nat.card_eq_fintype_card]
    change Fintype.card Axis = degree (ballSteps 10 1)
    rw [degree_eq_count, radius_one_count]
    simp [Axis]
  have he : vector '' Set.univ = nnSteps := Set.eq_of_subset_of_ncard_le
    hm.image_subset hcard.ge (Geometry.ball_admissible 10 1 (by decide)).finite
  exact ⟨hm, hi.injOn, he.ge⟩

def perpendicular (a : Axis) : Finset Axis := univ.filter fun b => b.1 ≠ a.1

theorem perp_card (a : Axis) : (perpendicular a).card = 18 := by
  have he : perpendicular a = (univ.erase a.1) ×ˢ (univ : Finset Bool) := by
    ext b
    simp [perpendicular]
  rw [he, card_product, card_erase_of_mem (mem_univ _)]
  simp

/-- Line 553. Each ordered perpendicular pair prescribes the increments a,b,−a,−b. -/
def pool (A : Finset Axis) : Finset (Axis × Axis) :=
  (A ×ˢ univ).filter fun v => v.2.1 ≠ v.1.1

theorem pool_card (A : Finset Axis) : (pool A).card = A.card * 18 := by
  rw [pool, card_filter, sum_product]
  simp only [← card_filter, show ∀ x : Axis, (univ.filter (fun y : Axis => y.1 ≠ x.1)).card = 18
    from fun x : Axis => perp_card x]
  simp

def blocked (A : Finset Axis) (b : Axis) : Finset (Axis × Axis) :=
  (A ∩ perpendicular b) ×ˢ {b}

/-- Line 553. A restricts the first direction, and the second must avoid u and w. -/
def choices (A : Finset Axis) (u w : Axis) : Finset (Axis × Axis) :=
  pool A \ (blocked A u ∪ blocked A w)

theorem choices_iff (A : Finset Axis) (u w : Axis) (v : Axis × Axis) :
    v ∈ choices A u w ↔ v.1 ∈ A ∧ v.2.1 ≠ v.1.1 ∧ v.2 ≠ u ∧ v.2 ≠ w := by
  simp only [choices, pool, blocked, perpendicular, mem_sdiff, mem_union, mem_filter,
    mem_inter, mem_product, mem_singleton, mem_univ, and_true]
  grind

theorem count_le (A : Finset Axis) (u w : Axis) :
    A.card * 18 ≤ (choices A u w).card + (A ∩ perpendicular u).card +
      (A ∩ perpendicular w).card := by
  have hs : pool A ⊆ choices A u w ∪ (blocked A u ∪ blocked A w) := by
    intro v hv
    by_cases h : v ∈ blocked A u ∪ blocked A w
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv, h⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have hh' := hh.trans (Nat.add_le_add_left (card_union_le _ _) _)
  simpa only [pool_card, blocked, card_product, card_singleton, mul_one, add_assoc] using hh'

theorem at_most_17 {a b : Axis} (hab : a.1 ≠ b.1) (c : Axis) :
    (((univ.erase a).erase b) ∩ perpendicular c).card ≤ 17 := by
  obtain ⟨i, hi, he⟩ : ∃ i ∈ perpendicular c, i ∉ (univ.erase a).erase b := by
    by_cases h : a.1 = c.1
    · exact ⟨b, by simp [perpendicular, show b.1 ≠ c.1 from fun e => hab (h.trans e.symm)], by simp⟩
    exact ⟨a, by simp [perpendicular, h], by simp⟩
  have hs : ((univ.erase a).erase b) ∩ perpendicular c ⊆ (perpendicular c).erase i := by
    intro v hv
    exact mem_erase.mpr ⟨by rintro rfl; exact he (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩
  exact (card_le_card hs).trans (by rw [card_erase_of_mem hi, perp_card])

/-- N07, line 554. With both forbidden axes there are at least K₁ = 290 first squares. -/
theorem first_two (a b w : Axis) (hab : a.1 ≠ b.1) :
    290 ≤ (choices ((univ.erase a).erase b) a w).card := by
  have h := count_le ((univ.erase a).erase b) a w
  have hba : b ≠ a := fun e => hab (congrArg Prod.fst e.symm)
  have hc : ((univ.erase a).erase b).card = 18 := by
    rw [card_erase_of_mem (by simp [hba]), card_erase_of_mem (mem_univ _)]
    simp [Axis]
  have h1 := at_most_17 hab a
  have h2 := at_most_17 hab w
  omega

/-- N07, line 554. With only A forbidden there are at least K₂ = 306 first squares. -/
theorem first_one (a w : Axis) : 306 ≤ (choices (univ.erase a) a w).card := by
  have h := count_le (univ.erase a) a w
  have hc : (univ.erase a).card = 19 := by rw [card_erase_of_mem (mem_univ _)]; simp [Axis]
  have he (c : Axis) : (univ.erase a ∩ perpendicular c).card ≤ 18 :=
    (card_le_card inter_subset_right).trans (perp_card c).le
  have h1 := he a
  have h2 := he w
  omega

/-- N07, line 554. Choosing b first, excluding w, leaves H = 342 later squares. -/
theorem later (w : Axis) : (pool (univ.erase w)).card = 342 := by
  rw [pool_card, card_erase_of_mem (mem_univ _)]
  simp [Axis]

/-! Translate the deleted edge so that its endpoints are 0 and vector a.
The transverse signed direction b selects a plaquette. Its orientation has two choices. -/

/-- Line 610. The two off-edge vertices of the plaquette with transverse direction b. -/
def corner (a : Axis) (v : Axis × Bool) : Site 10 :=
  if v.2 then vector a + vector v.1 else vector v.1

def transverse (a : Axis) := perpendicular a ×ˢ (univ : Finset Bool)
def otherBases (a : Axis) := (transverse a).image (corner a)

/-- Line 610. Each b specifies a square through the edge. The last Boolean
records which cyclic orientation is read from the given base x. -/
def throughEdge (a : Axis) (x : Site 10) : Finset (Axis × Bool) :=
  ((perpendicular a).filter fun b =>
    x = 0 ∨ x = vector a ∨ x = corner a (b, false) ∨ x = corner a (b, true)) ×ˢ univ

theorem vector_ne (a : Axis) : vector a ≠ 0 := by
  intro h
  exact (Geometry.ball_admissible 10 1 (by decide)).nonzero
    (h ▸ axis_bijection.1 (Set.mem_univ a))

theorem transverse_zero {a b : Axis} (h : b ∈ perpendicular a) : vector b a.1 = 0 := by
  have he : b.1 ≠ a.1 := (mem_filter.mp h).2
  exact Pi.single_eq_of_ne he.symm _

theorem shift_ne {a b c : Axis} (hb : b ∈ perpendicular a) (hc : c ∈ perpendicular a) :
    vector a + vector b ≠ vector c := by
  intro h
  have he := congrFun h a.1
  rw [Pi.add_apply, transverse_zero hb, transverse_zero hc, add_zero] at he
  unfold vector at he
  rw [Pi.single_eq_same] at he
  split at he <;> norm_num at he

theorem corner_inj (a : Axis) : Set.InjOn (corner a) (transverse a : Set _) := by
  rintro ⟨b, u⟩ hb ⟨c, v⟩ hc h
  have hb' : b ∈ perpendicular a := (mem_product.mp hb).1
  have hc' : c ∈ perpendicular a := (mem_product.mp hc).1
  have hi : Function.Injective vector :=
    fun _ _ e => axis_bijection.2.1 (Set.mem_univ _) (Set.mem_univ _) e
  cases u <;> cases v <;> simp only [corner, Bool.false_eq_true, ↓reduceIte] at h
  · rw [hi h]
  · exact False.elim (shift_ne hc' hb' h.symm)
  · exact False.elim (shift_ne hb' hc' h)
  · rw [hi (add_left_cancel h)]

/-- R08, line 610. The 18 transverse directions have 36 distinct off-edge vertices. -/
theorem other_bases (a : Axis) :
    (otherBases a).card = 36 ∧ 0 ∉ otherBases a ∧ vector a ∉ otherBases a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [otherBases, card_image_of_injOn (corner_inj a), transverse, card_product, perp_card]
    simp
  · intro h
    obtain ⟨⟨b, u⟩, hb, he⟩ := mem_image.mp h
    cases u
    · exact vector_ne b he
    · have hh := congrFun he a.1
      simp [corner, transverse_zero (mem_product.mp hb).1] at hh
      unfold vector at hh
      rw [Pi.single_eq_same] at hh
      split at hh <;> norm_num at hh
  · intro h
    obtain ⟨⟨b, u⟩, hb, he⟩ := mem_image.mp h
    cases u
    · have hh := congrFun he a.1
      simp [corner, transverse_zero (mem_product.mp hb).1] at hh
      unfold vector at hh
      rw [Pi.single_eq_same] at hh
      split at hh <;> norm_num at hh
    · exact vector_ne b (by simpa [corner] using he)

/-- R08, line 610. The exact losses at an endpoint, another corner, and elsewhere
are respectively 36, 2 and 0. -/
theorem loss_counts (a : Axis) (x : Site 10) :
    (throughEdge a x).card =
      if x = 0 ∨ x = vector a then 36 else if x ∈ otherBases a then 2 else 0 := by
  rw [throughEdge, card_product, card_univ, Fintype.card_bool]
  by_cases he : x = 0 ∨ x = vector a
  · rw [ite_eq_left he]
    rcases he with rfl | rfl <;> simp [perp_card]
  rw [ite_eq_right he]
  have h0 : x ≠ 0 := fun h => he (Or.inl h)
  have h1 : x ≠ vector a := fun h => he (Or.inr h)
  let K := (perpendicular a).filter fun b =>
    x = 0 ∨ x = vector a ∨ x = corner a (b, false) ∨ x = corner a (b, true)
  have hk (b) (hb : b ∈ K) : ∃ u, (b, u) ∈ transverse a ∧ corner a (b, u) = x := by
    obtain ⟨hp, hv⟩ := mem_filter.mp hb
    rcases hv with h | h | h | h
    · contradiction
    · contradiction
    · exact ⟨false, mem_product.mpr ⟨hp, mem_univ _⟩, h.symm⟩
    · exact ⟨true, mem_product.mpr ⟨hp, mem_univ _⟩, h.symm⟩
  change K.card * 2 = _
  by_cases hm : x ∈ otherBases a
  · rw [ite_eq_left hm]
    obtain ⟨⟨b, u⟩, hb, hbx⟩ := mem_image.mp hm
    have heq : K = {b} := by
      ext c
      rw [mem_singleton]
      constructor
      · intro hc
        obtain ⟨v, hv, hvx⟩ := hk c hc
        exact congrArg Prod.fst (corner_inj a hv hb (hvx.trans hbx.symm))
      · rintro rfl
        refine mem_filter.mpr ⟨(mem_product.mp hb).1, Or.inr (Or.inr ?_)⟩
        cases u
        · exact Or.inl hbx.symm
        · exact Or.inr hbx.symm
    rw [heq, card_singleton]
  · rw [ite_eq_right hm]
    have heq : K = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb => by
      obtain ⟨u, hu, hx⟩ := hk b hb
      exact hm (mem_image.mpr ⟨(b,u), hu, hx⟩)
    rw [heq, card_empty, zero_mul]

end C710.Squares
