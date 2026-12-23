module

public import C710.Proofs.Geometry

@[expose] public section


/-! Independent nonbacktracking segments, Appendix C. -/

namespace C710.Nonbacktracking

open Finset

variable {d : ℕ} {S : Set (Site d)}

/-- C14, lines 1109–1115. All nonbacktracking words of length n with first
step in t. At each following step remove the reverse of the preceding step. -/
def words (s : Finset (Site d)) : ℕ → Finset (Site d) → Finset (List (Site d))
  | 0, _ => {[]}
  | n+1, t => t.biUnion fun y => (words s n (s.erase (-y))).image (List.cons y)

/-- C14, lines 1110–1115. The action of the path-counting kernel on
an integer-valued function of the endpoint. -/
def action (s : Finset (Site d)) (n : ℕ) (t : Finset (Site d))
    (f : Site d → ℤ) (x : Site d) : ℤ :=
  ∑ w ∈ words s n t, f (x + w.sum)

/-- C14, line 1110. Application of the unnormalized adjacency matrix. -/
def adjacency (s : Finset (Site d)) (f : Site d → ℤ) (x : Site d) : ℤ :=
  ∑ y ∈ s, f (x+y)

variable (s : Finset (Site d)) (f : Site d → ℤ)

/-- C14, line 1113. There is a single empty word. -/
theorem zero (t : Finset (Site d)) (x : Site d) : action s 0 t f x = f x := by
  simp [action, words]

/-- C14, lines 1113–1115. The families for different initial directions
are disjoint, so a word can be counted by stripping its first letter. -/
theorem strip (n : ℕ) (t : Finset (Site d)) (x : Site d) :
    action s (n+1) t f x = ∑ y ∈ t, action s n (s.erase (-y)) f (x+y) := by
  rw [action, words, sum_biUnion]
  · apply sum_congr rfl
    intro y _
    rw [sum_image (show Function.Injective (List.cons y) from
      fun _ _ h => (List.cons.inj h).2).injOn]
    simp [action, add_assoc]
  intro y _ z _ hyz
  apply disjoint_left.mpr
  intro w hw hw'
  obtain ⟨a, _, rfl⟩ := mem_image.mp hw
  obtain ⟨b, _, he⟩ := mem_image.mp hw'
  exact hyz (List.cons.inj he.symm).1

/-- C14, line 1113. The one-step polynomial is A. -/
theorem one : action s 1 s f = adjacency s f := by
  ext x
  simp only [strip, zero, adjacency]

/-- C14, line 1115. Summing over the possible exclusions, a nonempty
word has exactly D−1 compatible directions. -/
theorem exclusions (n : ℕ) (x : Site d) :
    ∑ y ∈ s, action s (n+1) (s.erase y) f x =
      ((s.card : ℤ)-1) * action s (n+1) s f x := by
  simp only [strip]
  let g := fun z => action s n (s.erase (-z)) f (x+z)
  have he (y : Site d) (hy : y ∈ s) : ∑ z ∈ s.erase y, g z = (∑ z ∈ s, g z) - g y :=
    sum_erase_eq_sub hy
  change (∑ y ∈ s, ∑ z ∈ s.erase y, g z) = _
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold g
  ring

/-- C14, lines 1113–1115. The words added by unrestricted adjacency
are exactly those starting with a step and its reverse. -/
theorem backtrack (hs : ∀ y ∈ s, -y ∈ s) (n : ℕ) (x : Site d) :
    action s (n+2) s f x = adjacency s (action s (n+1) s f) x -
      ∑ y ∈ s, action s n (s.erase y) f x := by
  rw [strip, adjacency, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y hy
  rw [strip, sum_erase_eq_sub (hs y hy), strip (s := s) (t := s)]
  simp only [neg_neg, add_neg_cancel_right]

/-- C14, line 1113. The exceptional second step subtracts D copies of I. -/
theorem two (hs : ∀ y ∈ s, -y ∈ s) (x : Site d) :
    action s 2 s f x = adjacency s (adjacency s f) x - s.card * f x := by
  rw [backtrack s f hs 0, one]
  simp [zero]

/-- C14, line 1114. All subsequent corrections have coefficient D−1. -/
theorem recurrence (hs : ∀ y ∈ s, -y ∈ s) (n : ℕ) (x : Site d) :
    action s (n+3) s f x = adjacency s (action s (n+2) s f) x -
      ((s.card : ℤ)-1) * action s (n+1) s f x := by
  rw [backtrack s f hs (n+1), exclusions]

/-- C14, lines 1112–1114. The displayed polynomial evaluated on the
adjacency operator, with signed integer arithmetic. -/
def polynomial (s : Finset (Site d)) : ℕ → (Site d → ℤ) → Site d → ℤ
  | 0, g => g
  | 1, g => adjacency s g
  | 2, g => fun x => adjacency s (adjacency s g) x - s.card * g x
  | n+3, g => fun x => adjacency s (polynomial s (n+2) g) x -
      ((s.card : ℤ)-1) * polynomial s (n+1) g x

/-- C14, lines 1112–1115. The polynomial action is exactly the sum over
the unrestricted-initial-direction words for every length. -/
theorem action_eq (hs : ∀ y ∈ s, -y ∈ s) (n : ℕ) :
    action s n s f = polynomial s n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact funext (zero s f s)
    | 1 => exact one s f
    | 2 => exact funext (two s f hs)
    | m+3 =>
      ext x
      rw [recurrence s f hs m, ih (m+2) (by omega), ih (m+1) (by omega), polynomial]

/-- C13, lines 1109–1112. At joins the direction restriction resets. -/
def segments (s : Finset (Site d)) : List ℕ → (Site d → ℤ) → Site d → ℤ
  | [], g => g
  | n :: ns, g => action s n s (segments s ns g)

/-- C13, lines 1109–1112. For fixed lengths the independent count is the
ordered product of the polynomials. An endpoint indicator gives its (0,x) entry. -/
theorem segments_eq (hs : ∀ y ∈ s, -y ∈ s) (ns : List ℕ) :
    segments s ns f = ns.foldr (polynomial s) f := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [segments, ih, action_eq s _ hs]; rfl

/-- C14, lines 1110–1115. Specialization to the graph step set. The
(0,x) entry counts words of net displacement x as an integer. -/
theorem endpoint (h : Admissible S) (n : ℕ) (x : Site d) :
    let t := h.finite.toFinset
    polynomial t n (fun y => if y = x then 1 else 0) 0 =
      (((words t n t).filter (fun w => w.sum = x)).card : ℤ) := by
  let t := h.finite.toFinset
  have hs : ∀ y ∈ t, -y ∈ t :=
    fun y hy => h.finite.mem_toFinset.mpr (h.symmetric y (h.finite.mem_toFinset.mp hy))
  dsimp only
  rw [← action_eq _ _ hs]
  simp [action, t]

end C710.Nonbacktracking
