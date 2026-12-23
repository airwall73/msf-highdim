module

public import C710.Proofs.Marked

@[expose] public section


/-! The ordinary unweighted BCHSS blocks in §2.2. -/

noncomputable section
namespace C710.Blocks

open Diagrams Spread
open scoped ENNReal

abbrev Pair (d : ℕ) := Site d × Site d

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {ρ : ℝ≥0∞}
  {T : PositiveKernel d}

/-- L01, line 186. The end triangle with root x. -/
def triangle (T : PositiveKernel d) (x : Site d) (a : Pair d) : ℝ≥0∞ :=
  T (x-a.1) * T (x-a.2) * T (a.1-a.2)

/-- L01, line 187. The two entering lines, one of them smeared. -/
def first (P Q : PositiveKernel d) (a b : Pair d) : ℝ≥0∞ :=
  P (a.1-b.1) * Q (a.2-b.2)

/-- L01, line 188. The four-edge contribution Q. -/
def square (T : PositiveKernel d) (b c : Pair d) : ℝ≥0∞ :=
  T (b.1-b.2) * T (b.1-c.2) * T (b.2-c.1) * T (c.1-c.2)

/-- L01, line 189. The identified-site contribution H. -/
def identified (T : PositiveKernel d) (b c : Pair d) : ℝ≥0∞ :=
  if b.2 = c.1 then
    ∑' w, T (c.1-w) * T (w-b.1) * T (w-c.2) * T (b.1-c.2)
  else 0

/-- L01, lines 188–189. The second block B₂. -/
def second (T : PositiveKernel d) (b c : Pair d) := square T b c + identified T b c

/-- L03, lines 191–195. An intact pair with entering kernels P and Q. -/
def pair (T P Q : PositiveKernel d) (a c : Pair d) : ℝ≥0∞ :=
  ∑' b, first P Q a b * second T b c

/-- L03, lines 186–195. A change of variable in the nonnegative convolution. -/
theorem bridge (F G : PositiveKernel d) (s t : Site d) :
    ∑' y, F (s-y) * G (y-t) = conv F G (s-t) := by
  rw [conv, ← (Equiv.subLeft s).tsum_eq (fun y => F y * G (s-t-y))]
  simp only [Equiv.subLeft_apply, show ∀ y : Site d, s-t-(s-y) = y-t from fun y => by abel]

/-- L03, lines 186–195. Symmetry of the actual kernels, also after smearing. -/
theorem even_lines (h : Admissible S) (p : unitInterval) :
    (∀ x, positiveTau S p (-x) = positiveTau S p x) ∧
    ∀ x, smeared S p (-x) = smeared S p x := by
  have he (x) : -x ∈ S ↔ x ∈ S :=
    ⟨fun hx => by simpa using h.symmetric _ hx, h.symmetric _⟩
  have ht := Rotations.tau_invariant h p (AddEquiv.neg _) he
  have hj (x) : positiveStep S (-x) = positiveStep S x := by
    by_cases hx : x ∈ S
    · simp [positiveStep, stepKernel, hx, (he x).mpr hx]
    simp [positiveStep, stepKernel, hx, mt (he x).mp hx]
  exact ⟨ht, fun x => congrArg (fun v => ENNReal.ofReal (z S p) * v)
    (Rotations.conv_invariant (AddEquiv.neg _) hj ht x)⟩

theorem flip (h : ∀ x, T (-x) = T x) (x y : Site d) : T (x-y) = T (y-x) := by
  simpa using h (y-x)

/-- L03, line 195. Both free ends of the triangle sum to T³(0). -/
theorem triangle_sum (h : ∀ x, T (-x) = T x) (x : Site d) :
    ∑' a, triangle T x a = convPow T 3 0 := by
  rw [ENNReal.tsum_prod', convPow, Spread.pow_two, conv_comm, ← sub_self x, ← bridge]
  apply tsum_congr
  intro y
  rw [← bridge, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [triangle, flip h x z]
  ac_rfl

/-- L03, line 195. The single-site marginal of a triangle. -/
def bubble (T : PositiveKernel d) (r : Site d) := T r * conv T T r

theorem bubble_sum (h : ∀ x, T (-x) = T x) :
    ∑' r, bubble T r = convPow T 3 0 := by
  rw [convPow, Spread.pow_two, conv_comm, conv]
  simp only [bubble, zero_sub]
  apply tsum_congr
  intro y
  have he : conv T T (-y) = conv T T y :=
    Rotations.conv_invariant (AddEquiv.neg _) h h y
  rw [he]

/-- L03, lines 188–195. Sum the Q term by first contracting the three
lines between the two entering vertices. -/
theorem square_sum (h : ∀ x, T (-x) = T x) (b : Pair d) :
    ∑' c, square T b c = T (b.2-b.1) * convPow T 3 (b.2-b.1) := by
  rw [ENNReal.tsum_prod', convPow, Spread.pow_two, conv_comm, ← bridge,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro y
  rw [← bridge, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [square, flip h b.1 b.2, flip h b.1 z]
  ac_rfl

/-- L03, lines 189–195. Collapse the identification and sum first over
the remaining endpoint, leaving a convolution with the bubble marginal. -/
theorem identified_sum (h : ∀ x, T (-x) = T x) (b : Pair d) :
    ∑' c, identified T b c = conv T (bubble T) (b.2-b.1) := by
  rw [ENNReal.tsum_prod']
  rw [tsum_eq_single b.2]
  · simp only [identified, ite_true]
    rw [ENNReal.tsum_comm, ← bridge]
    apply tsum_congr
    intro w
    rw [bubble, ← bridge, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    rw [flip h b.1 z]
    ac_rfl
  intro y hy
  simp [identified, Ne.symm hy]

/-- L03, lines 191–195. Sum the entering lines against a kernel of
the displacement. The formula covers both assignments of the smeared line. -/
theorem entering {P : PositiveKernel d} (h : ∀ x, P (-x) = P x)
    (Q F : PositiveKernel d) (a : Pair d) :
    ∑' b, first P Q a b * F (b.2-b.1) = conv (conv Q F) P (a.2-a.1) := by
  rw [ENNReal.tsum_prod', ← bridge]
  apply tsum_congr
  intro y
  rw [← bridge, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro z
  simp only [first, flip h a.1 y]
  ac_rfl

/-- L03, lines 191–195. Each of Q and H costs at most v t. The H
estimate sums a displaced copy of the v-diagram against a bubble. -/
theorem pair_sum {P Q : PositiveKernel d} (h : ∀ x, T (-x) = T x)
    (hp : ∀ x, P (-x) = P x) {v t : ℝ≥0∞}
    (hv : ∀ x, conv (conv Q T) P x ≤ v) (ht : ∀ x, convPow T 3 x ≤ t) (a : Pair d) :
    (∑' c, pair T P Q a c) ≤ 2 * v * t := by
  unfold pair second
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add, square_sum h, identified_sum h, mul_add]
  rw [two_mul, add_mul]
  apply add_le_add
  · calc
      _ ≤ ∑' b, first P Q a b * (T (b.2-b.1) * t) :=
        ENNReal.tsum_le_tsum fun b => mul_le_mul_right (mul_le_mul_right (ht _) _) _
      _ = conv (conv Q T) P (a.2-a.1) * t := by
        rw [← entering hp]
        simp only [← mul_assoc, ENNReal.tsum_mul_right]
      _ ≤ _ := mul_le_mul_left (hv _) _
  rw [entering hp Q (conv T (bubble T)), ← conv_assoc, conv_assoc (conv Q T),
    conv_comm (bubble T) P, ← conv_assoc, conv_comm _ (bubble T), conv]
  refine le_trans (ENNReal.tsum_le_tsum (fun y => mul_le_mul_right (hv _) (bubble T y))) ?_
  rw [ENNReal.tsum_mul_right, bubble_sum h, mul_comm]
  exact mul_le_mul_right (ht 0) _

/-- L03, lines 191–195. Both ordinary explorations have uniform cost ρ,
and the end triangle has mass at most t_z. -/
theorem intact (h : Admissible S) (hb : blockBound S p ρ) :
    let T := positiveTau S p
    let X := smeared S p
    (∀ a, (∑' c, pair T T X a c) ≤ ρ) ∧
    (∀ a, (∑' c, pair T X T a c) ≤ ρ) ∧
    ∀ x, (∑' a, triangle T x a) ≤ tDiagram S p := by
  obtain ⟨ht, hx⟩ := even_lines h p
  have hu (x) : convPow (positiveTau S p) 3 x ≤ tDiagram S p := le_iSup _ x
  have hv (x) : conv (smeared S p) (convPow (positiveTau S p) 2) x ≤ vDiagram S p := le_iSup _ x
  refine ⟨fun a => (pair_sum ht ht ?_ hu a).trans hb,
    fun a => (pair_sum ht hx ?_ hu a).trans hb, ?_⟩
  · intro x
    rw [conv_assoc, ← Spread.pow_two]
    exact hv x
  · intro x
    rw [conv_comm, ← Spread.pow_two]
    exact hv x
  · intro x
    rw [triangle_sum ht]
    exact hu _

/-- L03, lines 193–195. Reversing the chain swaps both orders of
exposed sites in B₂. In particular the identified term also reverses. -/
theorem reverse_second (h : ∀ x, T (-x) = T x) (b c : Pair d) :
    second T c.swap b.swap = second T b c := by
  unfold second
  congr 1
  · simp only [square, Prod.fst_swap, Prod.snd_swap, flip h c.2 c.1,
      flip h c.2 b.1, flip h c.1 b.2, flip h b.2 b.1]
    ac_rfl
  simp only [identified, Prod.fst_swap, Prod.snd_swap]
  by_cases he : b.2 = c.1
  · rw [ite_eq_left he.symm, ite_eq_left he, he]
    apply tsum_congr
    intro w
    rw [flip h c.2 b.1]
    ac_rfl
  rw [ite_eq_right (Ne.symm he), ite_eq_right he]

/-- L03, lines 193–195. The reversed B₁ exchanges the roles of the
plain and smeared lines as in the second estimate of intact. -/
theorem reverse_first {X : PositiveKernel d}
    (ht : ∀ x, T (-x) = T x) (hx : ∀ x, X (-x) = X x) (a b : Pair d) :
    first T X b.swap a.swap = first X T a b := by
  simp only [first, Prod.fst_swap, Prod.snd_swap, flip ht b.2 a.2, flip hx b.1 a.1, mul_comm]

end C710.Blocks
