module

public import C710.Proofs.Orbit

@[expose] public section


/-! Orbit estimates for the endpoint bounds in §4.3. -/

noncomputable section
namespace C710.Orbit

open Finset Numeric

attribute [local irreducible] sites

abbrev Point := Site 10
abbrev Axis := Fin 10

/-- AUX2, lines 566, 744 and 838–840. The spatial input on I_{n,0}.
Invariance under coordinate permutations and monotonicity in absolute
coordinates are needed before taking the uniform endpoint supremum. -/
structure Shape (I : Point → ℝ) : Prop where
  invariant : ∀ σ ε x, I (signedPerm σ ε x) = I x
  decreasing : ∀ x y, (∀ i, (x i).natAbs ≤ (y i).natAbs) → I y ≤ I x

/-- N26, lines 740–743. Spatial average of the inverse coefficients. -/
def mean (I : Point → ℝ) (x : Point) : ℝ :=
  (∑ y ∈ sites x, I (x+y)) / (sites x).card

/-- N28, line 744. The two representatives of taxicab length two. -/
def second (I : Point → ℝ) : ℝ :=
  max (I (Pi.single 0 2)) (I (Pi.single 0 1 + Pi.single 1 1))

variable {I : Point → ℝ}

/-- N28, line 744. The delta kernel meets the spatial hypotheses at n = 0. -/
theorem delta_shape : Shape (fun x => if x = 0 then 1 else 0) where
  invariant σ ε x := by
    have h : signedPerm σ ε x = 0 ↔ x = 0 := by
      rw [← l1_eq_zero, Geometry.l1_invariant, l1_eq_zero]
    simp only [h]
  decreasing x y h := by
    by_cases hy : y = 0
    · have hx : x = 0 := by
        ext i
        have := h i
        simp [hy] at this
        exact this
      simp [hy, hx]
    simp [hy]
    split <;> norm_num

/-- N28, line 744. Any site of length at least two either has a large
coordinate or dominates two unit coordinates after a permutation. -/
theorem second_le (h : Shape I) (x : Point) (hx : 2 ≤ l1 x) : I x ≤ second I := by
  by_cases hl : ∃ i, 2 ≤ (x i).natAbs
  · obtain ⟨i, hi⟩ := hl
    refine le_trans ?_ (le_max_left _ _)
    rw [← h.invariant (Equiv.swap 0 i) (fun _ => false) x]
    apply h.decreasing
    intro j
    by_cases hj : j = 0
    · simpa [hj, signedPerm] using hi
    simp [hj]
  push Not at hl
  have hs : 1 < (support x).card := by
    refine lt_of_lt_of_le (show 1 < l1 x from hx) ?_
    calc
      l1 x = ∑ i ∈ support x, (x i).natAbs := by
        apply (sum_subset (subset_univ _ ) ?_).symm
        intro i _ hi
        simp [support] at hi
        simp [hi]
      _ ≤ ∑ _i ∈ support x, 1 := sum_le_sum fun i _ => Nat.le_of_lt_succ (hl i)
      _ = _ := by simp
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hs
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq ({0,1} : Finset Axis)
    {i,j} (by simp [hij])
  have hc (k : Axis) (hk : k ∈ ({0,1} : Finset Axis)) : 1 ≤ (x (σ k)).natAbs := by
    have ht : σ k ∈ ({i,j} : Finset Axis) := hσ ▸ mem_map.mpr ⟨k,hk,rfl⟩
    have hd : σ k ∈ support x := (insert_subset hi (singleton_subset_iff.mpr hj)) ht
    have := (mem_filter.mp hd).2
    omega
  refine le_trans ?_ (le_max_right _ _)
  rw [← h.invariant σ (fun _ => false) x]
  apply h.decreasing
  intro k
  by_cases h0 : k = 0
  · subst k; simpa [signedPerm] using hc 0 (by simp)
  by_cases h1 : k = 1
  · subst k; simpa [signedPerm] using hc 1 (by simp)
  simp [h0, h1]

/-- N28, line 744. Separate the unique cancelling point in the finite average. -/
theorem average_bound (h : Shape I) (x : Point) (s : Finset Point)
    (hm : -x ∈ s) (hs : 180 ≤ s.card)
    (hy : ∀ y ∈ s, y ≠ -x → 2 ≤ l1 (x+y)) :
    (∑ y ∈ s, I (x+y)) / s.card ≤ (I 0 + 179 * second I) / 180 := by
  have htop : second I ≤ I 0 :=
    max_le (h.decreasing _ _ fun i => by simp) (h.decreasing _ _ fun i => by simp)
  have hc : (180 : ℝ) ≤ s.card := by exact_mod_cast hs
  have he : ((s.erase (-x)).card : ℝ) = s.card - 1 := by
    rw [card_erase_of_mem hm, Nat.cast_sub (card_pos.mpr ⟨_, hm⟩), Nat.cast_one]
  have hb : ∑ y ∈ s.erase (-x), I (x+y) ≤
      (s.card - 1 : ℝ) * second I := by
    rw [← he, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hmem
    obtain ⟨hne, hy'⟩ := mem_erase.mp hmem
    exact second_le h _ (hy _ hy' hne)
  rw [← add_sum_erase _ _ hm, add_neg_cancel]
  apply (div_le_iff₀ (show (0 : ℝ) < s.card by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr htop)]

/-- N28, line 744. Use N27 to bound all other summands by M_n. -/
theorem off_axis (h : Shape I) (x : Point) (hx : 2 ≤ (support x).card) :
    mean I x ≤ (I 0 + 179 * second I) / 180 := by
  unfold mean
  apply average_bound h x (sites x) _ (at_least_180 x hx)
  · exact fun _ hy hn => (other_lengths hy hn).1
  · exact (cancel_site x).1

/-- N26, lines 740–744. Signed permutation maps the orbit onto itself. -/
theorem orbit_map {d : ℕ} (x : Site d) (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
    ∀ f : Site d → ℝ, ∑ y ∈ sites x, f (signedPerm σ ε y) = ∑ y ∈ sites x, f y := by
  have hi : Function.Injective (signedPerm σ ε) := by
    intro y z he
    ext i
    have := congrFun he (σ.symm i)
    cases hb : ε (σ.symm i) <;> simpa [signedPerm, hb] using this
  have hm : (sites x).image (signedPerm σ ε) ⊆ sites x := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨τ, δ, rfl⟩ := (mem_sites _ _).mp hz
    apply (mem_sites _ _).mpr
    refine ⟨σ.trans τ, fun i => Bool.xor (ε i) (δ (σ i)), ?_⟩
    ext i
    cases ha : ε i <;> cases hb : δ (σ i) <;> simp [signedPerm, ha, hb]
  have he := eq_of_subset_of_card_le hm (card_image_of_injective _ hi).ge
  intro f
  exact (sum_image (f := f) hi.injOn).symm.trans (congrArg (fun s => ∑ y ∈ s, f y) he)

/-- N26, lines 740–744. Each row in the double orbit sum is equal. -/
theorem row_eq (h : Shape I) {x y : Point} (hy : y ∈ sites x) :
    ∑ z ∈ sites x, I (y+z) = ∑ z ∈ sites x, I (x+z) := by
  obtain ⟨σ, ε, rfl⟩ := (mem_sites _ _).mp hy
  rw [← orbit_map x σ ε (fun z => I (signedPerm σ ε x + z))]
  apply sum_congr rfl
  intro z _
  have he : signedPerm σ ε x + signedPerm σ ε z = signedPerm σ ε (x+z) := by
    ext i
    cases ha : ε i <;> simp [signedPerm, ha, add_comm]
  rw [he, h.invariant]

/-- N26, line 744. Dilating a nonzero axis orbit dilates every
displacement by the same factor. -/
theorem dilation {d : ℕ} (x : Site d) (m : ℕ) :
    sites (m • x) = (sites x).image (fun y => m • y) := by
  have he (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) :
      signedPerm σ ε (m • x) = m • signedPerm σ ε x := by
    ext i
    cases ha : ε i <;> simp [signedPerm, ha]
  ext y
  rw [mem_sites, mem_image]
  constructor
  · rintro ⟨σ, ε, rfl⟩
    exact ⟨_, (mem_sites _ _).mpr ⟨σ,ε,rfl⟩, (he σ ε).symm⟩
  rintro ⟨z, hz, rfl⟩
  obtain ⟨σ, ε, rfl⟩ := (mem_sites _ _).mp hz
  exact ⟨σ, ε, he σ ε⟩

/-- N26, line 744. Coordinate monotonicity compares a displacement
of m steps with the displacement of two steps in the same direction. -/
theorem along_axis (h : Shape I) (x : Point) (m : ℕ) (hm : 2 ≤ m) :
    mean I (m • x) ≤ mean I (2 • x) := by
  have ha (n : ℕ) (hn : 0 < n) :
      mean I (n • x) = (∑ y ∈ sites x, I (n • (x+y))) / (sites x).card := by
    have hi : Function.Injective (fun y : Point => n • y) := by
      intro y z he
      ext i
      have hh := congrFun he i
      simp only [Pi.smul_apply, nsmul_eq_mul] at hh
      exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) hh
    rw [mean, dilation, card_image_of_injective _ hi, sum_image hi.injOn]
    simp only [smul_add]
  rw [ha m (by omega), ha 2 (by decide)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro y _
  apply h.decreasing
  intro i
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ hm

end C710.Orbit
