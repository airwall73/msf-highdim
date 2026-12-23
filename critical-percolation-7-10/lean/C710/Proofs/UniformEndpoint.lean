module

public import C710.Proofs.IntegralRecursion

@[expose] public section


/-! The three nonzero endpoint classes in §4.3. -/

noncomputable section
namespace C710.Orbit

open Finset MeasureTheory Symbol

attribute [local irreducible] sites

/-- N28, line 744. A nonzero point outside the large-orbit case is
a positive integer multiple of a signed unit vector. -/
theorem axis_class {x : Point} (hx : x ≠ 0) (hs : (support x).card ≤ 1) :
    ∃ y ∈ nnSteps, ∃ m : ℕ, 1 ≤ m ∧ x = m • y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let y := Returns.step (i, decide (0 < x i))
  have hy : y ∈ nnSteps := by
    rw [nnSteps, ← Returns.step_image]
    exact ⟨_, Set.mem_univ _, rfl⟩
  refine ⟨y, hy, (x i).natAbs, by omega, ?_⟩
  ext j
  by_cases hj : j = i
  · subst j
    by_cases h : 0 < x i
    · simp [y, Returns.step, h, abs_of_pos h]
    simp [y, Returns.step, h, abs_of_nonpos (le_of_not_gt h)]
  have hz : x j = 0 := by
    by_contra hn
    have he := card_le_one.mp hs j (mem_filter.mpr ⟨mem_univ _,hn⟩)
      i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact hj he
  simp [y, Returns.step, hj, hz]

/-- N26, line 744. Twice every neighbour has the same orbit and energy. -/
theorem twice (n : ℕ) {y : Point} (hy : y ∈ nnSteps) :
    energy n (2 • y) = energy n (Pi.single 0 2) := by
  have he : (2 : ℕ) • (Pi.single 0 1 : Point) = Pi.single 0 2 := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [← he]
  simp only [energy, mode, dilation, sites_neighbour hy, sites_neighbour (unit_mem 0)]

/-- N25 and N28, lines 740–744. The even integral at the origin is
nonnegative, so the square-root estimate is monotone in L_n. -/
theorem even_nonneg (n t : ℕ) : 0 ≤ coeff n (2*t) 0 := by
  rw [← even_cost]
  apply integral_nonneg
  intro k
  have hj := step_abs_le nn.finite ⟨_, unit_mem 0⟩ k
  have hd : 0 ≤ density n k :=
    pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ((le_abs_self _).trans hj))) _
  exact mul_nonneg hd (by positivity)

/-- N28, line 744. The maximum of the neighbour, long-axis and
off-axis bounds for Q, valid also at n = 0. -/
def uniformCost (n t : ℕ) : ℝ :=
  max (cost n (t+1) 0) (max
    (Real.sqrt (coeff n (2*t) 0 * energy n (Pi.single 0 2)))
    (Real.sqrt (coeff n (2*t) 0 * ((coeff n 0 0 + 179 * second (coeff n 0))/180))))

/-- N28, line 744. The three estimates together bound every nonzero
endpoint, using AUX2 only at the spatial comparison step. -/
theorem uniform_cost {n : ℕ} (hn : 2*n < 10) (h : Shape (coeff n 0))
    (t : ℕ) {x : Point} (hx : x ≠ 0) : cost n t x ≤ uniformCost n t := by
  rcases le_or_gt 2 (support x).card with hs | hs
  · refine le_max_of_le_right (le_max_of_le_right ((cost_le hn t x).trans ?_))
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (energy_off_axis hn h x hs)
      (even_nonneg n t))
  obtain ⟨y,hy,m,hm,rfl⟩ := axis_class hx (by omega)
  rcases eq_or_lt_of_le hm with he | hm'
  · subst m
    rw [one_smul, neighbour_cost _ _ hy]
    exact le_max_left _ _
  have hu := energy_axis hn h y m hm'
  rw [twice n hy] at hu
  refine le_max_of_le_right (le_max_of_le_left ((cost_le hn t _).trans ?_))
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu (even_nonneg n t))

/-- N28, line 744. In the delta case the bound has no remaining spatial input. -/
theorem uniform_zero (t : ℕ) {x : Point} (hx : x ≠ 0) : cost 0 t x ≤ uniformCost 0 t :=
  uniform_cost (by decide) shape_zero t hx

end C710.Orbit
