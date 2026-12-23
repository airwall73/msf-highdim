module

public import C710.Proofs.Packing

@[expose] public section


/-! Exhaustion of unlabelled partitions for the capacity certificates in §2.2. -/

namespace C710.Packing

open Finset

/-- L14, lines 250–275. Only equality of the colours matters.
The first n entries of a colouring encode a partition of n vertices. -/
abbrev Colours := ℕ → ℕ

def addVertex (c : Colours) (i : ℕ) : Colours
  | 0 => i
  | j+1 => c j

def classes (n : ℕ) (c : Colours) : Finset ℕ := (range n).image c

/-- L14, line 274. A new vertex can have any of the h existing colours
or introduce colour h. No search over permutations of names is needed. -/
def enumerate : ℕ → (Colours → ℕ → Bool) → Bool
  | 0, test => test (fun _ => 0) 0
  | n+1, test => enumerate n fun c h =>
      (List.range (h+1)).all fun i => test (addVertex c i) (max h (i+1))

/-- L14, lines 250–275. Removing vertex zero and then restoring it
changes the set of classes by a single insertion. -/
theorem classes_succ (n : ℕ) (c : Colours) :
    classes (n+1) c = insert (c 0) (classes n fun i => c (i+1)) := by
  ext x
  simp only [classes,mem_image,mem_range,mem_insert]
  constructor
  · rintro ⟨_|i,hi,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,by omega,rfl⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨i+1,by omega,rfl⟩

/-- L14, lines 250–275. Every colouring of n vertices has the same
partition as a tested colouring. The counter h is its exact number
of nonempty classes. -/
theorem exhaustive (n : ℕ) (test : Colours → ℕ → Bool) (he : enumerate n test = true)
    (c : Colours) : ∃ q : Colours, test q (classes n c).card = true ∧
      (∀ i < n, q i < (classes n c).card) ∧
      (∀ i < n, ∀ j < n, q i = q j ↔ c i = c j) := by
  induction n generalizing test c with
  | zero =>
    refine ⟨fun _ => 0, ?_, by simp, by simp⟩
    simpa [classes,enumerate] using he
  | succ n ih =>
    let t : Colours := fun i => c (i+1)
    let h := (classes n t).card
    rw [enumerate] at he
    obtain ⟨q,ht,hb,heq⟩ := ih _ he t
    have hx : ∃ a ≤ h, max h (a+1) = (classes (n+1) c).card ∧
        ∀ j < n, a = q j ↔ c 0 = t j := by
      rw [classes_succ]
      by_cases hz : c 0 ∈ classes n t
      · obtain ⟨i,hi,hi'⟩ := mem_image.mp hz
        have hi := mem_range.mp hi
        have hq : q i < h := hb i hi
        refine ⟨q i,hq.le,?_,fun j hj => ?_⟩
        · change max h (q i+1) = (insert (c 0) (classes n t)).card
          rw [insert_eq_of_mem hz,max_eq_left hq]
        · rw [heq i hi j hj,hi']
      · refine ⟨h,le_rfl,?_,fun j hj => ?_⟩
        · change max h (h+1) = (insert (c 0) (classes n t)).card
          rw [card_insert_of_notMem hz,max_eq_right (Nat.le_succ h)]
        · have hj' : q j < h := hb j hj
          exact iff_of_false (ne_of_gt hj') fun e =>
            hz (mem_image.mpr ⟨j,mem_range.mpr hj,e.symm⟩)
    obtain ⟨a,ha,hh,he'⟩ := hx
    rw [← hh]
    refine ⟨addVertex q a,List.all_eq_true.mp ht a (List.mem_range.mpr (by omega)),?_,?_⟩
    · rintro (_|i) hi
      · exact Nat.lt_succ_self a |>.trans_le (le_max_right h (a+1))
      · exact (hb i (by omega)).trans_le (le_max_left _ _)
    · rintro (_|i) hi (_|j) hj
      · simp
      · exact he' j (by omega)
      · rw [eq_comm,eq_comm (a := c (i+1))]
        exact he' i (by omega)
      · exact heq i (by omega) j (by omega)

/-- L14 and L12, lines 232–239 and 274. Surjective colourings of the
vertex type have exactly h classes in the enumerator. -/
theorem classes_surjective {n h : ℕ} (c : Colours) (f : Fin n → Fin h)
    (hf : Function.Surjective f) (hc : ∀ i : Fin n, c i = f i) :
    (classes n c).card = h := by
  suffices classes n c = range h by rw [this,card_range]
  ext j
  rw [classes,mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [hc ⟨i,mem_range.mp hi⟩]
    exact (f _).isLt
  · intro hj
    obtain ⟨i,hi⟩ := hf ⟨j,hj⟩
    exact ⟨i,mem_range.mpr i.isLt,(hc i).trans (congrArg Fin.val hi)⟩

end C710.Packing
