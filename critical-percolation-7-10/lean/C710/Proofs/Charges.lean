module

public import C710.Proofs.Numeric
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-! Length accounting for rooted polygons in Appendix B. -/

noncomputable section
namespace C710.Charges

open Finset Numeric
open scoped ENNReal

/-- B09, lines 974–979. Weight of an oriented polygon before the factor p^ℓ. -/
def weight (p : ℝ) (l : ℕ) : ℝ := (l + 1 : ℝ) / 2 - p * (l / 2 - 1 : ℝ)

/-- B07–B09, lines 961–979. The split with shorter arm j and longer arm k,
after factoring out the price of the open coins. -/
def splitCost (p : ℝ) (k j : ℕ) : ℝ :=
  if k = j then 1 / 2 else if j + 4 ≤ k then 1 - p else 1

/-- B09, lines 974–979. Exactly n−1 long splits, one split with difference
two and one equal split contribute to a polygon of length 2n. -/
theorem split_sum (p : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ range (n + 1), splitCost p (2*n-j) j = weight p (2*n) := by
  have he : ∑ j ∈ range (n-1), splitCost p (2*n-j) j = (↑(n-1 : ℕ) : ℝ) * (1-p) := by
    rw [← nsmul_eq_mul, ← card_range (n-1), ← sum_const, card_range]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [splitCost, ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [sum_range_succ, show range n = range (n-1+1) by congr 1; omega,
    sum_range_succ, he, splitCost, ite_eq_right (by omega), ite_eq_right (by omega),
    splitCost, ite_eq_left (by omega), weight, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- B09, lines 974–979. The total charge bound B(p) for polygon counts a. -/
def budget (p : ℝ) (a : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, weight p (2*(n+2)) * a (2*(n+2)) * p ^ (2*(n+2))

/-- B09, lines 974–979. Summing all oriented even-length splits gives B(p). -/
theorem budget_eq (p : ℝ) (a : ℕ → ℕ) :
    (∑' n : ℕ, (∑ j ∈ range (n+2+1), splitCost p (2*(n+2)-j) j) *
      a (2*(n+2)) * p ^ (2*(n+2))) = budget p a := by
  exact tsum_congr fun n => by rw [split_sum _ _ (by omega)]

/-- B16, lines 1003–1004. A decoration cannot decrease the weight. -/
theorem weight_mono {p : ℝ} (hp : p ≤ 1) : Monotone (weight p) := by
  intro m n h
  have hh : (m : ℝ) ≤ n := by exact_mod_cast h
  unfold weight
  nlinarith

/-- B16, lines 1003–1004. For any family of decorations of a polygon, the
lower bound on their total mass survives weighting by the output lengths. -/
theorem decorated {ι : Type*} {p q : ℝ} (hp : p ≤ 1) (l : ℕ) (len : ι → ℕ)
    (hl : ∀ i, l ≤ len i) (hm : ENNReal.ofReal (p^l) ≤ ∑' i, ENNReal.ofReal (q ^ len i)) :
    ENNReal.ofReal (weight p l) * ENNReal.ofReal (p^l) ≤
      ∑' i, ENNReal.ofReal (weight p (len i)) * ENNReal.ofReal (q ^ len i) := by
  refine le_trans (mul_le_mul_right hm _) ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (weight_mono hp (hl i))) _

/-- B14–B15, line 1003. The outstanding decoder and decoration bounds.
Each source has a family of length-increasing images, disjoint between
sources. The q-mass bound is the product of the per-step lower bounds. -/
structure Decoration {α β : Type*} (a : α → ℕ) (b : β → ℕ) (p q : ℝ) where
  choices : α → Type
  encode : (Σ x, choices x) → β
  injective : Function.Injective encode
  longer : ∀ x i, a x ≤ b (encode ⟨x, i⟩)
  mass : ∀ x, ENNReal.ofReal (p ^ a x) ≤ ∑' i, ENNReal.ofReal (q ^ b (encode ⟨x, i⟩))

/-- B16, lines 1003–1007. Sum the weighted injection over the source
polygons, with the short lengths outside both indexing types. -/
theorem injection_bound {α β : Type*} {a : α → ℕ} {b : β → ℕ} {p q : ℝ}
    (hp : p ≤ 1) (D : Decoration a b p q) :
    (∑' x, ENNReal.ofReal (weight p (a x)) * ENNReal.ofReal (p ^ a x)) ≤
      ∑' y, ENNReal.ofReal (weight p (b y)) * ENNReal.ofReal (q ^ b y) := by
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective D.injective
    (fun y => ENNReal.ofReal (weight p (b y)) * ENNReal.ofReal (q ^ b y)))
  rw [ENNReal.tsum_sigma (β := D.choices) (fun x i =>
    ENNReal.ofReal (weight p (b (D.encode ⟨x,i⟩))) * ENNReal.ofReal (q ^ b (D.encode ⟨x,i⟩)))]
  exact ENNReal.tsum_le_tsum fun x =>
    decorated hp (a x) _ (D.longer x) (D.mass x)

open Filter Set Topology

/-- B13, B17, lines 995–1018. Finiteness of the cyclic return series and
its first moment at q. This is the input needed to differentiate at the
endpoint, where a two-sided neighbourhood of convergence is unavailable. -/
structure FiniteReturns (c : ℕ → ℕ) (q : ℝ) : Prop where
  mass : Summable fun n => (c n : ℝ) * q ^ n
  moment : Summable fun n => (c n : ℝ) * ((n : ℝ) * q ^ (n-1))

/-- B18, lines 1018–1019. The generating function C, with c 0 = 0
for the cyclic return counts. -/
def generating (c : ℕ → ℕ) (x : ℝ) := ∑' n, (c n : ℝ) * x ^ n

/-- B18, lines 1018–1019. Dominate the left difference quotients of the
generating function by the summable first moment. -/
theorem endpoint_derivative {c : ℕ → ℕ} {q : ℝ} (hq : 0 < q) (h : FiniteReturns c q) :
    HasDerivWithinAt (generating c) (∑' n, (c n : ℝ) * ((n : ℝ) * q ^ (n-1))) (Icc 0 q) q := by
  let F := fun (n : ℕ) (x : ℝ) => (c n : ℝ) * x ^ n
  let G := fun (n : ℕ) (x : ℝ) => (c n : ℝ) * ((n : ℝ) * x ^ (n-1))
  have hd (n : ℕ) (x : ℝ) : HasDerivAt (F n) (G n x) x :=
    (hasDerivAt_pow n x).const_mul _
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht : Tendsto (fun x => ∑' n, slope (F n) q x)
      (𝓝[Icc 0 q \ {q}] q) (𝓝 (∑' n, G n q)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun x n => slope (F n) q x)
      h.moment (fun n => (hd n q).tendsto_slope.mono_left
        (nhdsWithin_mono _ fun _ hx => hx.2)) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx n
    have hg (y : ℝ) (hy : y ∈ Icc 0 q) : ‖G n y‖ ≤ G n q := by
      have hy0 := hy.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold G; positivity)]
      unfold G
      gcongr
      exact hy.2
    have hb := (convex_Icc (0 : ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hd n y).hasDerivWithinAt) hg (right_mem_Icc.mpr hq.le) hx.1
    rw [slope_def_field, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx.2))).mpr hb
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 := hx.1.1
  have hs : Summable fun n => F n x := by
    apply h.mass.of_nonneg_of_le
    · intro n; unfold F; positivity
    intro n
    unfold F
    gcongr
    exact hx.1.2
  simp only [slope_def_field, F, generating, tsum_div_const]
  rw [hs.tsum_sub h.mass]

/-- B18, lines 1018–1019. Evaluate the infinite weighted sum as an
affine combination of C(q) and q times the left derivative C′(q). -/
theorem weighted_series (p : ℝ) {q : ℝ} {c : ℕ → ℕ} (hq : 0 < q) (h : FiniteReturns c q) :
    HasSum (fun n => weight p n * (c n : ℝ) * q ^ n)
      ((1 / 2 + p) * generating c q + (1-p) / 2 *
        (q * derivWithin (generating c) (Icc 0 q) q)) := by
  rw [(endpoint_derivative hq h).derivWithin (uniqueDiffOn_Icc hq q (right_mem_Icc.mpr hq.le))]
  refine ((h.mass.hasSum.mul_left (1/2+p)).add
    ((h.moment.hasSum.mul_left q).mul_left ((1-p)/2))).congr_fun ?_
  intro n
  unfold weight
  cases n with
  | zero => norm_num
  | succ n => rw [Nat.succ_sub_one, pow_succ]; push_cast; ring

/-- B05, lines 938–946. Expected generation sizes a (excluding the root),
open attempts o and rejections r. The cluster law and fresh coins are
outstanding. Generation n+1 tests the children of generation n. -/
structure Exploration (p χ : ℝ) (a o r : ℕ → ℝ) : Prop where
  cluster : HasSum a (χ - 1)
  positive : ∀ n, 0 ≤ a n
  first : o 0 = 20 * p
  fresh : ∀ n, o (n + 1) = 19 * p * a n
  partition : ∀ n, o n = r n + a n

variable {p χ B : ℝ} {a o r : ℕ → ℝ}

/-- BUDGET, lines 947–951. The expected number of successful attempts
has one root term and 19p times the expected nonroot population. -/
theorem open_sum (h : Exploration p χ a o r) :
    HasSum o (20*p + 19*p*(χ-1)) := by
  have ht : HasSum (fun n => o (n+1)) (19*p*(χ-1)) :=
    (h.cluster.mul_left _).congr_fun h.fresh
  have hs := (summable_nat_add_iff 1).mp ht.summable
  convert hs.hasSum using 1
  rw [hs.tsum_eq_zero_add, ht.tsum_eq, h.first]

/-- BUDGET, lines 947–951. Subtract the accepted vertices generation by
generation to obtain the exact expectation of J. -/
theorem rejection_sum (h : Exploration p χ a o r) :
    HasSum r (20*p + (19*p-1)*(χ-1)) := by
  rw [show 20*p + (19*p-1)*(χ-1) = 20*p + 19*p*(χ-1) - (χ-1) by ring]
  exact ((open_sum h).sub h.cluster).congr_fun fun n => by rw [h.partition]; ring

/-- B06 and CHARGE, lines 953–959 and 980–986. Regrouping by the last
common ancestor preserves the expected total. The root and nonroot
bounds require the fresh-coin argument and polygon estimates. -/
structure Allocation (a r : ℕ → ℝ) (B : ℝ) where
  root : ℝ
  byDepth : ℕ → ℝ
  conserved : HasSum byDepth ((∑' n, r n) - root)
  root_le : root ≤ B
  depth_le : ∀ n, byDepth n ≤ (20-2)*B/20 * a n

/-- B11, lines 986–992. Sum the nonroot charge bounds, allowing B to be
replaced by any upper bound before summation. -/
theorem total_le (h : Exploration p χ a o r) (A : Allocation a r B) {b : ℝ} (hb : B ≤ b) :
    (∑' n, r n) ≤ b + (20-2)*b/20 * (χ-1) := by
  have ht := hasSum_le (fun n => (A.depth_le n).trans
    (mul_le_mul_of_nonneg_right (show (20-2)*B/20 ≤ (20-2)*b/20 by linarith)
      (h.positive n))) A.conserved (h.cluster.mul_left ((20-2)*b/20))
  linarith [A.root_le]

/-- B11, lines 986–992. The susceptibility inequality for every upper
bound on B(p), in the degree-twenty specialization. -/
theorem susceptibility_bound (h : Exploration p χ a o r) (A : Allocation a r B) :
    ∀ b ≥ B, 20*p - b ≤ ((20-2)*b/20 - (19*p-1)) * (χ-1) := by
  intro b hb
  have ht := total_le h A hb
  rw [(rejection_sum h).tsum_eq] at ht
  linarith

/-- B11 and B23, lines 992 and 1038. The rejection inequality at p_*
has exactly the form used by the certified lower bound for χ. -/
theorem certified (h : Exploration pStar χ a o r) (A : Allocation a r B)
    (hB22 : B < budgetCeiling) : 15359 / 100 < χ :=
  susceptibility_gt (susceptibility_bound h A) hB22

end C710.Charges
