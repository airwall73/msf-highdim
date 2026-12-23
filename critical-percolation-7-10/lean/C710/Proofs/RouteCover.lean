module

public import C710.Proofs.ChainMarks

@[expose] public section


/-! Uniform polynomial loss for summing over the two possible mark positions. -/

noncomputable section
namespace C710.Marks

open Isolation Blocks Routes Finset Lace
open scoped ENNReal

variable {d n : ℕ} {x : Site d} {a b : ℝ}

def positions (n : ℕ) := route n false ×ˢ route n true

def loss (n : ℕ) (a b : ℝ) := ENNReal.ofReal (((2*n+3:ℕ):ℝ) ^ ⌈a+b⌉₊)

/-- LADDER, lines 205–209. Positions have distinct tags even for two
edges joining coinciding lattice sites. -/
theorem position {e f : Tag} (hp : (e,f) ∈ positions n) :
    e.1 < 2*n+3 ∧ f.1 < 2*n+3 ∧ e ≠ f := by
  obtain ⟨he,hf⟩ := mem_product.mp hp
  have hn : e ≠ f := fun h => Finset.disjoint_left.mp (Routes.disjoint n) he (h.symm ▸ hf)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
  exact ⟨mem_range.mp hi,mem_range.mp hj,hn⟩

/-- LADDER, lines 205–209. An actual bracket weight can be charged to
a nonzero step of each rail, including at exponent zero. -/
theorem charge (D : Diagram n x) (hx : x ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ e f, (e,f) ∈ positions n ∧
      ENNReal.ofReal (bracket x ^ (a+b)) ≤ loss n a b *
        (mark a (Routes.step D e) * mark b (Routes.step D f)) := by
  obtain ⟨e,he,he',_,h₁⟩ := longest D hx false
  obtain ⟨f,hf,hf',_,h₂⟩ := longest D hx true
  refine ⟨e,f,mem_product.mpr ⟨he,hf⟩,?_⟩
  let L : ℝ := ((2*n+3:ℕ):ℝ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast (show 1 ≤ 2*n+3 by omega)
  have hL' : 0 < L := one_pos.trans_le hL
  have hh (y : Site d) (h : ‖x‖ ≤ L * ‖y‖) : bracket x ≤ L * bracket y := by
    unfold bracket
    linarith
  rw [loss,mark,mark,ite_eq_right he',ite_eq_right hf',
    ← ENNReal.ofReal_mul (weight_nonneg _ _),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_add (bracket_pos x)]
  refine (mul_le_mul (Real.rpow_le_rpow (bracket_pos _).le (hh _ h₁) ha)
    (Real.rpow_le_rpow (bracket_pos _).le (hh _ h₂) hb) (weight_nonneg _ _)
      (Real.rpow_nonneg (mul_nonneg hL'.le (bracket_pos _).le) _)).trans ?_
  rw [Real.mul_rpow hL'.le (bracket_pos _).le,Real.mul_rpow hL'.le (bracket_pos _).le,
    mul_mul_mul_comm,← Real.rpow_add hL']
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil _)

/-- LADDER, lines 201–209. Cover the weighted summand by the ordinary
one at the origin and at most (2n+3)² marked summands elsewhere. -/
theorem term_cover (K : Chain (Site d) (Pair d)) (n : ℕ) (x : Site d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (r : Rows (Pair d) n) :
    ENNReal.ofReal (bracket x ^ (a+b)) * K.term 0 x n r ≤
      K.term 0 x n r + loss n a b * ∑ z ∈ positions n,
        (insertions K n (both n a b z.1 z.2)).term 0 x n r := by
  by_cases hx : x = 0
  · simp [hx,bracket]
  obtain ⟨D,hD⟩ := diagram n x r
  obtain ⟨e,f,hp,hh⟩ := charge D hx ha hb
  obtain ⟨he,hf,_⟩ := position hp
  refine le_trans ?_ (le_add_of_nonneg_left bot_le)
  refine (mul_le_mul' hh le_rfl).trans ?_
  rw [mul_assoc,← both_product K D hD a b he hf]
  exact mul_le_mul' le_rfl (single_le_sum (f := fun z : Tag × Tag =>
    (insertions K n (both n a b z.1 z.2)).term 0 x n r) (fun _ _ => bot_le) hp)

/-- LADDER, lines 201–209. Sum the simultaneous cover over all rows,
with no interchange of conditionally convergent series. -/
theorem cover (S : Set (Site d)) (p : unitInterval) (n : ℕ) (x : Site d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal (bracket x ^ (a+b)) * majorant S p n x ≤
      majorant S p n x + loss n a b * ∑ z ∈ positions n,
        (insertions (original S p) n (both n a b z.1 z.2)).full n 0 x := by
  have h := ENNReal.tsum_le_tsum (term_cover (original S p) n x ha hb)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)] at h
  simpa only [Chain.sum_term,full_eq] using h

end C710.Marks
