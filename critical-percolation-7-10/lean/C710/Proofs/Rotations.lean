module

public import C710.Proofs.Deletion
public import C710.Proofs.Squares

@[expose] public section


/-! Symmetry of the unrestricted convolution in §4.2. -/

namespace C710.Rotations

open Deletion Squares
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)}

/-- Lines 108 and 602. The two-point function is invariant under any additive
lattice symmetry preserving the steps. -/
theorem tau_invariant (h : Admissible S) (p : unitInterval) (a : Site d ≃+ Site d)
    (ha : ∀ x, a x ∈ S ↔ x ∈ S) (x : Site d) : positiveTau S p (a x) = positiveTau S p x := by
  have he := reindex (S := S) (p := p) (F := ∅) a.toEquiv (by
    intro v w
    simp [graph_adj h.nonzero h.symmetric, ← map_sub, ha]) (by simp) 0 x
  simpa [unrestricted h] using he

/-- Line 602. Lattice symmetries commute with extended nonnegative convolution. -/
theorem conv_invariant (a : Site d ≃+ Site d) {f g : PositiveKernel d}
    (hf : ∀ x, f (a x) = f x) (hg : ∀ x, g (a x) = g x) (x : Site d) :
    conv f g (a x) = conv f g x := by
  rw [conv, conv, ← a.toEquiv.tsum_eq (fun y => f y * g (a x - y))]
  apply tsum_congr
  intro y
  change f (a y) * g (a x - a y) = f y * g (x - y)
  rw [hf, ← map_sub, hg]

theorem axes (x y : Site 10) (hx : x ∈ nnSteps) (hy : y ∈ nnSteps) :
    ∃ a : Site 10 ≃+ Site 10, a x = y ∧ ∀ z, a z ∈ nnSteps ↔ z ∈ nnSteps := by
  obtain ⟨⟨i, s⟩, _, rfl⟩ := axis_bijection.surjOn hx
  obtain ⟨⟨j, t⟩, _, rfl⟩ := axis_bijection.surjOn hy
  let σ := Equiv.swap i j
  let ε := fun _ : Fin 10 => s != t
  let r := signedPerm σ ε
  have hi : Function.Involutive r := by
    intro z
    ext l
    simp only [r, signedPerm, σ, ε, Equiv.swap_apply_self]
    split <;> simp
  let a : Site 10 ≃+ Site 10 :=
    { toEquiv := hi.toPerm
      map_add' := by
        intro u v
        ext l
        change r (u + v) l = r u l + r v l
        simp only [r, signedPerm, Pi.add_apply]
        split <;> simp [add_comm] }
  refine ⟨a, ?_, (Geometry.ball_admissible 10 1 (by decide)).invariant σ ε⟩
  change r (vector (i,s)) = vector (j,t)
  ext l
  have he : σ l = i ↔ l = j := by
    rw [← σ.injective.eq_iff (a := l) (b := j), show σ j = i from Equiv.swap_apply_right _ _]
  cases s <;> cases t <;> simp [r, signedPerm, ε, vector, Pi.single_apply, he] <;>
    split <;> simp

theorem same_at_neighbours (p : unitInterval) {x y : Site 10}
    (hx : x ∈ nnSteps) (hy : y ∈ nnSteps) :
    conv (positiveStep nnSteps) (convPow (positiveTau nnSteps p) 4) x =
    conv (positiveStep nnSteps) (convPow (positiveTau nnSteps p) 4) y := by
  obtain ⟨a, hxy, ha⟩ := axes x y hx hy
  have hf := tau_invariant (S := nnSteps) (Geometry.ball_admissible _ _ (by decide)) p a ha
  have hp (n : ℕ) : ∀ z, convPow (positiveTau nnSteps p) n (a z) =
      convPow (positiveTau nnSteps p) n z := by
    induction n with
    | zero =>
      intro z
      simp [convPow, map_eq_zero_iff _ a.injective]
    | succ n ih => exact conv_invariant a ih hf
  have hj (z : Site 10) : positiveStep nnSteps (a z) = positiveStep nnSteps z := by
    by_cases hz : z ∈ nnSteps
    · simp [positiveStep, stepKernel, hz, (ha z).mpr hz]
    · simp [positiveStep, stepKernel, hz, mt (ha z).mp hz]
  rw [← hxy]
  exact (conv_invariant a hj (hp 4) x).symm

/-- R07, lines 599–602. At any specified neighbour, J*f⁴ equals its average
over the twenty neighbours, namely J²*f⁴ evaluated at the origin. -/
theorem neighbour_average (p : unitInterval) {x : Site 10} (hx : x ∈ nnSteps) :
    conv (positiveStep nnSteps) (convPow (positiveTau nnSteps p) 4) x =
      conv (convPow (positiveStep nnSteps) 2) (convPow (positiveTau nnSteps p) 4) 0 := by
  have h : Admissible nnSteps := Geometry.ball_admissible 10 1 (by decide)
  let F := conv (positiveStep nnSteps) (convPow (positiveTau nnSteps p) 4)
  have hd := Symbol.card_pos h.finite ⟨x, hx⟩
  rw [Spread.pow_two, Diagrams.conv_assoc]
  change F x = conv (positiveStep nnSteps) F 0
  rw [conv, tsum_eq_sum (s := h.finite.toFinset)]
  · have he : ∀ y ∈ h.finite.toFinset, positiveStep nnSteps y * F (0 - y) =
        ENNReal.ofReal (degree nnSteps : ℝ)⁻¹ * F x := by
      intro y hy
      have hm := h.finite.mem_toFinset.mp hy
      rw [positiveStep, stepKernel, Set.indicator_of_mem hm, zero_sub]
      exact congrArg (fun b => ENNReal.ofReal (degree nnSteps : ℝ)⁻¹ * b)
        (same_at_neighbours p (h.symmetric _ hm) hx)
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ h.finite, ← mul_assoc]
    change F x = (degree nnSteps : ℝ≥0∞) * ENNReal.ofReal (degree nnSteps : ℝ)⁻¹ * F x
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne',
      ENNReal.ofReal_one, one_mul]
  · intro y hy
    have hne : y ∉ nnSteps := fun hs => hy (h.finite.mem_toFinset.mpr hs)
    simp [positiveStep, stepKernel, hne]

end C710.Rotations
