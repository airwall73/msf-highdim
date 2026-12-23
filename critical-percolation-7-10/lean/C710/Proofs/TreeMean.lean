module

public import C710.Proofs.TreeInjection

@[expose] public section


/-! Products over the 100 trees of (8). Use a normalized arithmetic-geometric
mean estimate so that unused copies cost at most one. -/

noncomputable section
namespace C710.Packing

open Finset

variable {E V G : Type} [Fintype E] [Fintype V] [AddCommGroup G]
  {r : V} {u v : E → V} {k : E → ℕ}

abbrev Copies (k : E → ℕ) := Σ e, Fin (k e)

def liftEnd (k : E → ℕ) (u : E → V) (b : Copies k) := u b.1

/-- TREE, lines 238–243. An edge with norm bound M is represented by
a nonnegative weight of mass at most one, raised to its copy count.
At capacity zero only the supremum bound is needed. -/
structure Weight (k : ℕ) (f : G → ℝ) (M : ℝ) (w : G → ℝ) : Prop where
  bound : 0 ≤ M
  nonneg : ∀ y, 0 ≤ w y
  mass : ∀ s : Finset G, ∑ y ∈ s, w y ≤ 1
  dominates : ∀ y, |f y|^100 ≤ M^100 * w y^k

/-- TREE, lines 239–243. The product over all copies is bounded by the
product over the used copies because each weight lies in [0,1]. -/
theorem drop_copies (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (t : Fin 100 → Finset (Copies k)) (ht : Pairwise fun i j => Disjoint (t i) (t j)) :
    (∏ e, w e ^ k e) ≤ ∏ i, ∏ b ∈ t i, w b.1 := by
  classical
  have hd : (↑(univ : Finset (Fin 100)) : Set _).PairwiseDisjoint t := fun _ _ _ _ h => ht h
  have h := prod_le_prod_of_subset_of_le_one₀
    (f := fun b : Copies k => w b.1) (subset_univ (univ.biUnion t))
    (fun _ _ => hw _) (fun _ _ _ => hw' _)
  rw [prod_biUnion hd,Fintype.prod_sigma] at h
  simpa using h

/-- TREE, lines 239–243. The equal-weight arithmetic-geometric mean
inequality in the exact normalization of the 100 copies. -/
theorem mean_bound (z : Fin 100 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / 100) ^ 100 := by
  have hh := Real.geom_mean_le_arith_mean univ (fun _ => 1) z
    (fun _ _ => zero_le_one) (by simp) (fun i _ => hz i)
  simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,one_mul,Nat.cast_ofNat] at hh
  have hp : 0 ≤ ∏ i, z i := prod_nonneg fun i _ => hz i
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hh 100
  rw [← Real.rpow_mul_natCast hp] at h
  norm_num at h
  exact h

omit [Fintype V] [AddCommGroup G] in
/-- TREE, lines 238–243. Pointwise inequality before summation over sites.
Every copy of an edge receives the same normalized weight. -/
theorem pointwise (t : Fin 100 → Finset (Copies k))
    (ht : Pairwise fun i j => Disjoint (t i) (t j))
    (f w : E → G → ℝ) (M : E → ℝ) (hw : ∀ e, Weight (k e) (f e) (M e) (w e))
    (y : E → G) :
    ∏ e, |f e (y e)| ≤ (∏ e, M e) * ((∑ i, ∏ b ∈ t i, w b.1 (y b.1)) / 100) := by
  let z := fun i => ∏ b ∈ t i, w b.1 (y b.1)
  have hz (i) : 0 ≤ z i := prod_nonneg fun b _ => (hw _).nonneg _
  have hM : 0 ≤ ∏ e, M e := prod_nonneg fun e _ => (hw e).bound
  have h1 (e) : w e (y e) ≤ 1 := by simpa using (hw e).mass {y e}
  have hp := drop_copies (fun e => w e (y e)) (fun e => (hw e).nonneg _) h1 t ht
  have hA : 0 ≤ (∏ e, M e) * ((∑ i, z i) / 100) :=
    mul_nonneg hM (div_nonneg (sum_nonneg fun i _ => hz i) (by norm_num))
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) hA
  rw [mul_pow,← prod_pow]
  have hprod := prod_le_prod₀ (s := (univ : Finset E))
    (fun e _ => pow_nonneg (abs_nonneg (f e (y e))) 100)
    (fun e _ => (hw e).dominates (y e))
  rw [prod_mul_distrib,prod_pow (f := M)] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_left (hp.trans (mean_bound z hz)) (pow_nonneg hM 100))

/-- TREE, lines 228–243. On a finite set of rooted assignments sum the
100 single-tree inequalities after the pointwise comparison. -/
theorem finite_tree (hp : Packed (liftEnd k u) (liftEnd k v) 100)
    (c : E → G) (f w : E → G → ℝ) (M : E → ℝ)
    (hw : ∀ e, Weight (k e) (f e) (M e) (w e)) (s : Finset (Rooted G r)) :
    ∑ x ∈ s, ∏ e, |f e (delta u v c x e)| ≤ ∏ e, M e := by
  obtain ⟨t,ht,hd⟩ := hp
  refine (sum_le_sum (s := s) fun x _ => pointwise t hd f w M hw (delta u v c x)).trans ?_
  rw [← mul_sum,← sum_div,sum_comm]
  apply mul_le_of_le_one_right (prod_nonneg fun e _ => (hw e).bound)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100),one_mul]
  refine le_trans (b := ∑ _i : Fin 100, (1:ℝ)) (sum_le_sum ?_) (by simp)
  intro i _
  exact tree_sum (ht i) (fun e => c e.1) (fun e => w e.1)
    (fun e => (hw _).nonneg) (fun e => (hw _).mass) s

end C710.Packing
