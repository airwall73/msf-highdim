import MSF10.FiniteSource
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-! Critical summability and the invasion argument for Dec6 `claim:summability-invasion`. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set OneSided
open WP2 (Site)
open scoped Classical ENNReal Topology

open private tau_nonneg tau_root from MSF10.Subcritical
open private tau_le_one sourceLqNorm_rpow sourceLqNorm_pos source_pc_pos from MSF10.FiniteSource

private theorem conv_nonneg {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : Site dd) : 0 ≤ conv f g x :=
  tsum_nonneg fun y => mul_nonneg (hf _) (hg y)

/-- [PROVED] Discrete Young inequality for nonnegative kernels at interior exponents.
Hölder splits the product into its powered convolution and a factor bounded uniformly in
the translation. Summing the powered convolution gives the product of the two power sums. -/
theorem invasion_young {f g : Site dd → ℝ} {p s r : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hr : 1 < r) (hpr : p < r) (hsr : s < r) (hexp : p⁻¹ + s⁻¹ = 1 + r⁻¹)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfp : Summable fun x => f x ^ p) (hgs : Summable fun x => g x ^ s) :
    (∀ x, Summable fun z => f (x - z) * g z) ∧
      (Summable fun x => conv f g x ^ r) ∧
      sourceLqNorm (conv f g) r ≤ sourceLqNorm f p * sourceLqNorm g s := by
  let a := 1 - p / r
  let b := 1 - s / r
  let A := ∑' x, f x ^ p
  let B := ∑' x, g x ^ s
  let F (x z : Site dd) := f (x - z) ^ p * g z ^ s
  let H (x : Site dd) := ∑' z, F x z
  let r' := r.conjExponent
  have hr₀ := zero_lt_one.trans hr
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hr₀).mpr hpr)
  have hb : 0 < b := sub_pos.mpr ((div_lt_one hr₀).mpr hsr)
  have hrr' : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr
  have hF (x z : Site dd) : 0 ≤ F x z :=
    mul_nonneg (Real.rpow_nonneg (hf _) _) (Real.rpow_nonneg (hg _) _)
  have hA : 0 ≤ A := tsum_nonneg fun x => Real.rpow_nonneg (hf x) _
  have hB : 0 ≤ B := tsum_nonneg fun x => Real.rpow_nonneg (hg x) _
  have hsumF (z : Site dd) : HasSum (fun x => F x z) (A * g z ^ s) :=
    ((Equiv.subRight z).hasSum_iff.mpr hfp.hasSum).mul_right _
  have hswap : Summable (fun zx : Site dd × Site dd => F zx.2 zx.1) := by
    apply (summable_prod_of_nonneg (fun zx => hF zx.2 zx.1)).mpr
    exact ⟨fun z => (hsumF z).summable,
      (hgs.mul_left A).congr fun z => (hsumF z).tsum_eq.symm⟩
  have hprod : Summable (fun xz : Site dd × Site dd => F xz.1 xz.2) :=
    (Equiv.prodComm _ _).summable_iff.mp hswap
  obtain ⟨hFsum, hHsum⟩ := (summable_prod_of_nonneg (fun xz => hF xz.1 xz.2)).mp hprod
  have hHtotal : ∑' x, H x = A * B := by
    change (∑' x, ∑' z, F x z) = _
    rw [← hprod.tsum_prod, ← (Equiv.prodComm (Site dd) (Site dd)).tsum_eq (fun xz => F xz.1 xz.2)]
    change (∑' zx : Site dd × Site dd, F zx.2 zx.1) = _
    rw [hswap.tsum_prod, ← tsum_mul_left]
    exact tsum_congr fun z => (hsumF z).tsum_eq
  have hab : (p / a).HolderTriple (s / b) r' := by
    refine ⟨?_, div_pos hp ha, div_pos hs hb⟩
    rw [show (p / a)⁻¹ = a * p⁻¹ by simp [div_eq_mul_inv, mul_comm],
      show (s / b)⁻¹ = b * s⁻¹ by simp [div_eq_mul_inv, mul_comm], ← hrr'.one_sub_inv]
    dsimp only [a, b]
    rw [sub_mul, sub_mul, one_mul, one_mul, show p / r * p⁻¹ = r⁻¹ by field,
      show s / r * s⁻¹ = r⁻¹ by field]
    linarith only [hexp]
  let K := A ^ (r / (p / a)) * B ^ (r / (s / b))
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  have hpoint (x : Site dd) : (Summable fun z => f (x - z) * g z) ∧ conv f g x ^ r ≤ K * H x := by
    let u (z : Site dd) := f (x - z) ^ a
    let v (z : Site dd) := g z ^ b
    let U (z : Site dd) := F x z ^ (1 / r)
    let V (z : Site dd) := u z * v z
    have hu (z : Site dd) : 0 ≤ u z := Real.rpow_nonneg (hf _) _
    have hv (z : Site dd) : 0 ≤ v z := Real.rpow_nonneg (hg _) _
    have huPow (z : Site dd) : u z ^ (p / a) = f (x - z) ^ p := by
      dsimp only [u]
      rw [← Real.rpow_mul (hf _), show a * (p / a) = p by field_simp]
    have hvPow (z : Site dd) : v z ^ (s / b) = g z ^ s := by
      dsimp only [v]
      rw [← Real.rpow_mul (hg _), show b * (s / b) = s by field_simp]
    have hU (z : Site dd) : 0 ≤ U z := Real.rpow_nonneg (hF x z) _
    have hV (z : Site dd) : 0 ≤ V z := mul_nonneg (hu z) (hv z)
    have hUPow (z : Site dd) : U z ^ r = F x z := by
      dsimp only [U]
      rw [← Real.rpow_mul (hF x z), one_div_mul_cancel hr₀.ne', Real.rpow_one]
    have hsplit (z : Site dd) : U z * V z = f (x - z) * g z := by
      dsimp only [U, F, V, u, v]
      rw [Real.mul_rpow (Real.rpow_nonneg (hf _) _) (Real.rpow_nonneg (hg _) _),
        ← Real.rpow_mul (hf _), ← Real.rpow_mul (hg _), mul_mul_mul_comm,
        ← Real.rpow_add_of_nonneg (hf _) (by positivity) ha.le,
        ← Real.rpow_add_of_nonneg (hg _) (by positivity) hb.le]
      rw [show p * (1 / r) + a = 1 by dsimp [a]; ring,
        show s * (1 / r) + b = 1 by dsimp [b]; ring, Real.rpow_one, Real.rpow_one]
    have hfs : HasSum (fun z => f (x - z) ^ p) A :=
      (Equiv.subLeft x).hasSum_iff.mpr hfp.hasSum
    have hVsum := Real.summable_and_Lr_rpow_le_Lp_mul_Lq_tsum_of_nonneg hab hu hv
      (hfs.summable.congr fun z => (huPow z).symm) (hgs.congr fun z => (hvPow z).symm)
    have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hrr' hU hV
      ((hFsum x).congr fun z => (hUPow z).symm) hVsum.1
    refine ⟨h.1.congr hsplit, ?_⟩
    have hVtotal : ∑' z, V z ^ r' ≤ A ^ (r' / (p / a)) * B ^ (r' / (s / b)) := by
      simpa only [V, huPow, hvPow, hfs.tsum_eq] using hVsum.2
    have hconv : conv f g x ≤ H x ^ (1 / r) *
        (A ^ (r' / (p / a)) * B ^ (r' / (s / b))) ^ (1 / r') := by
      simp only [hsplit, hUPow] at h
      exact h.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (tsum_nonneg fun z => Real.rpow_nonneg (hV z) _) hVtotal
          hrr'.symm.one_div_nonneg)
        (Real.rpow_nonneg (tsum_nonneg (hF x)) _))
    have hH : 0 ≤ H x := tsum_nonneg (hF x)
    refine (Real.rpow_le_rpow (conv_nonneg hf hg x) hconv hr₀.le).trans_eq ?_
    have hcancel (d : ℝ) : r' / d * (1 / r' * r) = r / d := by
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_one_div, div_self hrr'.symm.ne_zero, one_mul]
    rw [Real.mul_rpow (Real.rpow_nonneg hH _) (Real.rpow_nonneg (mul_nonneg
      (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)) _),
      ← Real.rpow_mul hH, one_div_mul_cancel hr₀.ne', Real.rpow_one,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)),
      Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
      ← Real.rpow_mul hA, ← Real.rpow_mul hB, hcancel, hcancel, mul_comm]
  have hRsum : Summable (fun x => conv f g x ^ r) :=
    (hHsum.mul_left K).of_nonneg_of_le (fun x => Real.rpow_nonneg (conv_nonneg hf hg x) _)
      (fun x => (hpoint x).2)
  refine ⟨fun x => (hpoint x).1, hRsum, ?_⟩
  have hsum := hRsum.tsum_le_tsum (fun x => (hpoint x).2) (hHsum.mul_left K)
  change ∑' x, conv f g x ^ r ≤ ∑' x, K * H x at hsum
  rw [tsum_mul_left, hHtotal] at hsum
  have hE (u d : ℝ) (hu : 0 < u) (hd : d = 1 - u / r) (hd₀ : 0 < d) :
      r / (u / d) + 1 = r / u := by
    rw [hd]
    field [hu.ne', hr₀.ne']
  have hKtotal : K * (A * B) = A ^ (r / p) * B ^ (r / s) := by
    dsimp only [K]
    rw [mul_mul_mul_comm]
    calc
      _ = A ^ (r / (p / a) + 1) * B ^ (r / (s / b) + 1) := by
        rw [Real.rpow_add_of_nonneg hA (by positivity) zero_le_one,
          Real.rpow_add_of_nonneg hB (by positivity) zero_le_one, Real.rpow_one, Real.rpow_one]
      _ = _ := by rw [hE p a hp rfl ha, hE s b hs rfl hb]
  rw [hKtotal] at hsum
  unfold sourceLqNorm
  calc
    _ ≤ (A ^ (r / p) * B ^ (r / s)) ^ (1 / r) :=
      Real.rpow_le_rpow (tsum_nonneg fun x => Real.rpow_nonneg (conv_nonneg hf hg x) _) hsum
        (one_div_nonneg.mpr hr₀.le)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _),
        ← Real.rpow_mul hA, ← Real.rpow_mul hB, show r / p * (1 / r) = 1 / p by field,
        show r / s * (1 / r) = 1 / s by field]

private theorem twice_lt_conjExponent {q : ℝ} (hq : CriticalSummability q) :
    2 * q < q.conjExponent := by
  have hpos : 0 < q := zero_lt_one.trans hq.1
  unfold Real.conjExponent
  apply (lt_div_iff₀ (sub_pos.mpr hq.1)).mpr
  have hlt : 0 < 1 - 2 * (q - 1) := by linarith [hq.2.1]
  nlinarith only [mul_pos hpos hlt]

private theorem critical_young {q : ℝ} (hq : CriticalSummability q) {f : Site dd → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfs : Summable fun x => f x ^ (q.conjExponent / 2)) :
    (∀ x, Summable fun z => tau pc (x - z) * f z) ∧
      (Summable fun x => conv (tau pc) f x ^ q.conjExponent) ∧
      sourceLqNorm (conv (tau pc) f) q.conjExponent ≤
        sourceLqNorm (tau pc) q * sourceLqNorm f (q.conjExponent / 2) := by
  let r := q.conjExponent
  have hc : q.HolderConjugate r := Real.HolderConjugate.conjExponent hq.1
  have hr := hc.symm.lt
  have hqr : q < r := by linarith only [twice_lt_conjExponent hq, hc.pos]
  apply invasion_young hc.pos (half_pos hc.symm.pos) hr hqr (by linarith) _ (tau_nonneg pc) hf hq.2.2 hfs
  rw [show (r / 2)⁻¹ = 2 * r⁻¹ by field]
  linarith only [hc.inv_add_inv_eq_one]

/-- [PROVED] A weight bounded by a translated critical kernel has a convolved leaf in
`ℓ^(q/(q-1))`, with a norm bound independent of the translation. -/
theorem invasion_weighted_leaf {q : ℝ} (hq : CriticalSummability q) (y : Site dd)
    {w : Site dd → ℝ} (hw : ∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z)) :
    (∀ x, Summable fun z => tau pc (x - z) * w z) ∧
      (Summable fun x => conv (tau pc) w x ^ q.conjExponent) ∧
      sourceLqNorm (conv (tau pc) w) q.conjExponent ≤
        sourceLqNorm (tau pc) q * sourceLqNorm (tau pc) q := by
  let s := q.conjExponent / 2
  have hs : q ≤ s := by dsimp only [s]; linarith only [twice_lt_conjExponent hq]
  have hs₀ : 0 < s := (zero_lt_one.trans hq.1).trans_le hs
  have hpow (z : Site dd) : w z ^ s ≤ tau pc (y - z) ^ q := calc
    _ ≤ tau pc (y - z) ^ s := Real.rpow_le_rpow (hw z).1 (hw z).2 hs₀.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' (tau_nonneg _ _) (tau_le_one _ _)
      (by linarith [hq.1]) hs
  have hk : HasSum (fun z => tau pc (y - z) ^ q) (∑' z, tau pc z ^ q) :=
    (Equiv.subLeft y).hasSum_iff.mpr hq.2.2.hasSum
  have hws := hk.summable.of_nonneg_of_le (fun z => Real.rpow_nonneg (hw z).1 s) hpow
  obtain ⟨hconv, hmem, hnorm⟩ := critical_young hq (fun z => (hw z).1) hws
  have hbase : 1 ≤ ∑' z, tau pc z ^ q := by
    have h0 := hq.2.2.le_tsum (0 : Site dd) fun z _ => Real.rpow_nonneg (tau_nonneg pc z) q
    simpa only [tau_root, Real.one_rpow] using h0
  have hnormw : sourceLqNorm w s ≤ sourceLqNorm (tau pc) q := calc
    _ ≤ (∑' z, tau pc z ^ q) ^ (1 / s) :=
      Real.rpow_le_rpow (tsum_nonneg fun z => Real.rpow_nonneg (hw z).1 s)
        ((hws.tsum_le_tsum hpow hk.summable).trans_eq hk.tsum_eq) (one_div_nonneg.mpr hs₀.le)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase
      (one_div_le_one_div_of_le (zero_lt_one.trans hq.1) hs)
  exact ⟨hconv, hmem, hnorm.trans (mul_le_mul_of_nonneg_left hnormw (sourceLqNorm_pos
    critical_sourceKernel hq.2.2).le)⟩

/-- [PROVED] A joined pair of branches belongs to the same `ℓ^(q/(q-1))` space.
The branch norm grows by at most the product of the two norms and the critical `ℓ^q` norm. -/
theorem invasion_weighted_join {q : ℝ} (hq : CriticalSummability q)
    {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfs : Summable fun x => f x ^ q.conjExponent)
    (hgs : Summable fun x => g x ^ q.conjExponent) :
    (∀ x, Summable fun z => tau pc (x - z) * (f z * g z)) ∧
      (Summable fun x => conv (tau pc) (f * g) x ^ q.conjExponent) ∧
      sourceLqNorm (conv (tau pc) (f * g)) q.conjExponent ≤
        sourceLqNorm (tau pc) q * (sourceLqNorm f q.conjExponent * sourceLqNorm g q.conjExponent) := by
  let r := q.conjExponent
  have hr := (Real.HolderConjugate.conjExponent hq.1).symm.pos
  have hrr : r.HolderTriple r (r / 2) := ⟨by field, hr, hr⟩
  have hprod := Real.summable_Lr_of_Lp_Lq_of_nonneg hrr hf hg hfs hgs
  obtain ⟨hconv, hmem, hnorm⟩ := critical_young hq (f := f * g)
    (fun z => mul_nonneg (hf z) (hg z)) hprod
  exact ⟨hconv, hmem, hnorm.trans (mul_le_mul_of_nonneg_left
    (Real.Lr_le_Lp_mul_Lq_tsum_of_nonneg hrr hf hg hfs hgs)
    (sourceLqNorm_pos critical_sourceKernel hq.2.2).le)⟩

/-- [PROVED] Critical `ℓ^q` summability for `1 < q < 4/3` implies summability of
the critical triangle diagram. -/
theorem invasion_triangle {q : ℝ} (hq : CriticalSummability q) :
    Summable (fun xy : Site dd × Site dd => tau pc xy.1 * tau pc (xy.2 - xy.1) * tau pc xy.2) := by
  have ht := tau_nonneg pc
  have hw (z : Site dd) : 0 ≤ tau pc z ∧ tau pc z ≤ tau pc (0 - z) := by
    simpa only [zero_sub, tau_even] using And.intro (ht z) (le_refl (tau pc z))
  obtain ⟨hconv, hmem, _⟩ := invasion_weighted_leaf hq 0 hw
  have hOuter := Real.summable_mul_of_Lp_Lq_of_nonneg (Real.HolderConjugate.conjExponent hq.1)
    ht (conv_nonneg ht ht) hq.2.2 hmem
  let f (yx : Site dd × Site dd) := tau pc yx.2 * tau pc (yx.1 - yx.2) * tau pc yx.1
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (fun yx => mul_nonneg (mul_nonneg (ht _) (ht _)) (ht _))).mpr
    have hsum (y : Site dd) : HasSum (fun x => f (y, x)) (tau pc y * conv (tau pc) (tau pc) y) := by
      have heq : (fun x => f (y, x)) = fun x => tau pc y * (tau pc (y - x) * tau pc x) := by
        funext x
        dsimp only [f]
        ring
      rw [heq]
      exact (hconv y).hasSum.mul_left _
    exact ⟨fun y => (hsum y).summable, hOuter.congr fun y => (hsum y).tsum_eq.symm⟩
  exact (Equiv.prodComm _ _).summable_iff.mp hf

section WeightedTrees

open MSF.Highdim (SpreadBond SpreadWgt spreadLaw)
open private spreadLaw_probability from MSF.Highdim.ProofForestLower
open private sourceWitness sourceWitness_bk sourceWitness_full source_pc_pos source_pc_lt_one
  from MSF10.FiniteSource
open private apart apart_mono certified certified_mono from MSF.Highdim.ProofTwoSoftSets
open private connection connection_eq_tau from MSF10.OdeBlock

attribute [local instance] spreadLaw_probability

/-- Positions of all vertices of a binary diagram other than its initial root.
The internal vertices carry junction sites and the leaves carry terminal sites. -/
abbrev InvasionTreeSites : BinaryTree Unit → Type
  | .nil => Site dd
  | .node _ l r => Site dd × InvasionTreeSites l × InvasionTreeSites r

instance (T : BinaryTree Unit) : Countable (InvasionTreeSites T) := by
  induction T with
  | nil => exact (inferInstance : Countable (Site dd))
  | node _ l r hl hr =>
    change Countable (Site dd × InvasionTreeSites l × InvasionTreeSites r)
    infer_instance

/-- The BK witness for a labelled tree with an extra stem at its root. -/
private def treeWitness (o : Site dd) : (T : BinaryTree Unit) →
    InvasionTreeSites T → Finset (SpreadBond dd 1) → Prop
  | .nil, y => certified univ o y
  | .node _ l r, (z, u, v) =>
    apart (certified univ o z) (apart (treeWitness z l u) (treeWitness z r v))

private theorem treeWitness_mono (T : BinaryTree Unit) (o : Site dd) (z : InvasionTreeSites T) :
    Monotone (treeWitness o T z) := by
  cases T with
  | nil => exact certified_mono _ _ _
  | node _ l r =>
    obtain ⟨a, u, v⟩ := z
    exact apart_mono (certified univ o a) (apart (treeWitness a l u) (treeWitness a r v))

/-- The weighted product of the kernels along every segment of a labelled tree. -/
private def labelledTreeCost (w : Site dd → ℝ) (o : Site dd) :
    (T : BinaryTree Unit) → InvasionTreeSites T → ℝ≥0∞
  | .nil, y => ENNReal.ofReal (tau pc (o - y)) * ENNReal.ofReal (w y)
  | .node _ l r, (z, u, v) =>
    ENNReal.ofReal (tau pc (o - z)) * (labelledTreeCost w z l u * labelledTreeCost w z r v)

private def treeLeafWeight (w : Site dd → ℝ) : (T : BinaryTree Unit) → InvasionTreeSites T → ℝ≥0∞
  | .nil, y => ENNReal.ofReal (w y)
  | .node _ l r, (_, u, v) => treeLeafWeight w l u * treeLeafWeight w r v

private theorem bk_treeWitness {q : ℝ} (hq : CriticalSummability q) (w : Site dd → ℝ)
    (T : BinaryTree Unit) (o : Site dd) (z : InvasionTreeSites T) :
    spreadLaw dd 1 (sourceWitness (fun _ => pc) (treeWitness o T z)) *
      treeLeafWeight w T z ≤ labelledTreeCost w o T z := by
  let μ := spreadLaw dd 1
  have hpc (_ : SpreadBond dd 1) : pc ∈ Icc 0 1 := ⟨source_pc_pos.le, (source_pc_lt_one hq).le⟩
  have hline (x y : Site dd) : μ (sourceWitness (fun _ => pc) (certified univ x y)) =
      ENNReal.ofReal (tau pc (x - y)) := by
    rw [sourceWitness_full, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    change ENNReal.ofReal (connection pc x y) = _
    rw [connection_eq_tau, show y - x = -(x - y) by abel, tau_even]
  have hbk {P Q : Finset (SpreadBond dd 1) → Prop} (hP : Monotone P) (hQ : Monotone Q) :
      μ (sourceWitness (fun _ => pc) (apart P Q)) ≤
        μ (sourceWitness (fun _ => pc) P) * μ (sourceWitness (fun _ => pc) Q) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (sourceWitness _ (apart P Q))),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (sourceWitness _ P)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ (sourceWitness _ Q)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (sourceWitness_bk (fun _ => pc) hpc hP hQ)
  induction T generalizing o with
  | nil =>
    simp only [treeWitness, labelledTreeCost, treeLeafWeight]
    rw [hline]
  | node _ l r hl hr =>
    obtain ⟨a, u, v⟩ := z
    have hL := treeWitness_mono l a u
    have hR := treeWitness_mono r a v
    simp only [treeWitness, labelledTreeCost, treeLeafWeight]
    calc
      _ ≤ (μ (sourceWitness (fun _ => pc) (certified univ o a)) *
          (μ (sourceWitness (fun _ => pc) (treeWitness a l u)) *
          μ (sourceWitness (fun _ => pc) (treeWitness a r v)))) *
          (treeLeafWeight w l u * treeLeafWeight w r v) :=
        mul_le_mul' ((hbk (certified_mono _ _ _) (apart_mono (treeWitness a l u) (treeWitness a r v))).trans
          (mul_le_mul' le_rfl (hbk hL hR))) le_rfl
      _ = ENNReal.ofReal (tau pc (o - a)) *
          ((μ (sourceWitness (fun _ => pc) (treeWitness a l u)) * treeLeafWeight w l u) *
          (μ (sourceWitness (fun _ => pc) (treeWitness a r v)) * treeLeafWeight w r v)) := by
        rw [hline]
        ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hl a u) (hr a v))

/-- The real sum of a tree diagram, evaluated from its leaves towards the root. -/
def invasionTreeDiagram (w : Site dd → ℝ) : BinaryTree Unit → Site dd → ℝ
  | .nil => conv (tau pc) w
  | .node _ l r => conv (tau pc) (invasionTreeDiagram w l * invasionTreeDiagram w r)

private theorem invasionTreeDiagram_nonneg {w : Site dd → ℝ} (hw : ∀ x, 0 ≤ w x)
    (T : BinaryTree Unit) (x : Site dd) : 0 ≤ invasionTreeDiagram w T x := by
  induction T generalizing x with
  | nil => exact conv_nonneg (tau_nonneg pc) hw x
  | node _ _ _ hl hr => exact conv_nonneg (tau_nonneg pc) (fun z => mul_nonneg (hl z) (hr z)) x

/-- [PROVED] The norm of one weighted binary tree diagram is bounded uniformly in
the centre of the dominating weight. -/
theorem invasion_treeDiagram_norm {q : ℝ} (hq : CriticalSummability q) (y : Site dd)
    {w : Site dd → ℝ} (hw : ∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z)) (T : BinaryTree Unit) :
    (Summable fun x => invasionTreeDiagram w T x ^ q.conjExponent) ∧
      sourceLqNorm (invasionTreeDiagram w T) q.conjExponent ≤
        sourceLqNorm (tau pc) q ^ (3 * T.numNodes + 2) := by
  let L := sourceLqNorm (tau pc) q
  have hL : 0 < L := sourceLqNorm_pos critical_sourceKernel hq.2.2
  induction T with
  | nil =>
    obtain ⟨_, hsum, hnorm⟩ := invasion_weighted_leaf hq y hw
    exact ⟨hsum, by simpa [invasionTreeDiagram, BinaryTree.numNodes, pow_two] using hnorm⟩
  | node _ l r hl hr =>
    obtain ⟨_, hsum, hnorm⟩ := invasion_weighted_join hq
      (invasionTreeDiagram_nonneg (fun z => (hw z).1) l)
      (invasionTreeDiagram_nonneg (fun z => (hw z).1) r) hl.1 hr.1
    refine ⟨hsum, hnorm.trans ?_⟩
    have hnorm₀ : 0 ≤ sourceLqNorm (invasionTreeDiagram w r) q.conjExponent :=
      Real.rpow_nonneg (tsum_nonneg fun x =>
        Real.rpow_nonneg (invasionTreeDiagram_nonneg (fun z => (hw z).1) r x) _) _
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul hl.2 hr.2 hnorm₀ (pow_nonneg hL.le _)) hL.le
    refine hle.trans_eq ?_
    simp only [BinaryTree.numNodes]
    change L * (L ^ (3 * l.numNodes + 2) * L ^ (3 * r.numNodes + 2)) = _
    rw [← pow_add, ← pow_succ']
    congr 1
    omega

private theorem tsum_labelledTreeCost {q : ℝ} (hq : CriticalSummability q) (y : Site dd)
    {w : Site dd → ℝ} (hw : ∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z))
    (T : BinaryTree Unit) (o : Site dd) :
    (∑' z : InvasionTreeSites T, labelledTreeCost w o T z) = ENNReal.ofReal (invasionTreeDiagram w T o) := by
  induction T generalizing o with
  | nil =>
    change ∑' z : Site dd, ENNReal.ofReal (tau pc (o - z)) * ENNReal.ofReal (w z) =
      ENNReal.ofReal (conv (tau pc) w o)
    simp_rw [← ENNReal.ofReal_mul (tau_nonneg pc _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (tau_nonneg pc _) (hw z).1)
      ((invasion_weighted_leaf hq y hw).1 o)).symm
  | node _ l r hl hr =>
    change (∑' z : Site dd × InvasionTreeSites l × InvasionTreeSites r,
      ENNReal.ofReal (tau pc (o - z.1)) *
        (labelledTreeCost w z.1 l z.2.1 * labelledTreeCost w z.1 r z.2.2)) = _
    rw [ENNReal.tsum_prod']
    have hjoin := invasion_weighted_join hq (invasionTreeDiagram_nonneg (fun z => (hw z).1) l)
      (invasionTreeDiagram_nonneg (fun z => (hw z).1) r)
      (invasion_treeDiagram_norm hq y hw l).1 (invasion_treeDiagram_norm hq y hw r).1
    calc
      _ = ∑' z, ENNReal.ofReal (tau pc (o - z)) *
          (ENNReal.ofReal (invasionTreeDiagram w l z) * ENNReal.ofReal (invasionTreeDiagram w r z)) := by
        refine tsum_congr fun z => ?_
        change (∑' u : InvasionTreeSites l × InvasionTreeSites r,
          ENNReal.ofReal (tau pc (o - z)) * (labelledTreeCost w z l u.1 * labelledTreeCost w z r u.2)) = _
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
        simp only [ENNReal.tsum_mul_left, hr, ENNReal.tsum_mul_right, hl]
      _ = _ := by
        simp_rw [← ENNReal.ofReal_mul (invasionTreeDiagram_nonneg (fun z => (hw z).1) l _),
          ← ENNReal.ofReal_mul (tau_nonneg pc _)]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (tau_nonneg pc _)
          (mul_nonneg (invasionTreeDiagram_nonneg (fun z => (hw z).1) l z)
            (invasionTreeDiagram_nonneg (fun z => (hw z).1) r z))) (hjoin.1 o)).symm

/-- [PROVED] The weighted sum of the BK witnesses for a fixed tree shape is at most
the value of its convolution diagram. -/
theorem invasion_bk_weighted_tree {q : ℝ} (hq : CriticalSummability q) (y : Site dd)
    {w : Site dd → ℝ} (hw : ∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z))
    (T : BinaryTree Unit) (o : Site dd) :
    (∑' z : InvasionTreeSites T, spreadLaw dd 1 (sourceWitness (fun _ => pc) (treeWitness o T z)) *
      treeLeafWeight w T z) ≤ ENNReal.ofReal (invasionTreeDiagram w T o) :=
  (ENNReal.tsum_le_tsum (bk_treeWitness hq w T o)).trans_eq (tsum_labelledTreeCost hq y hw T o)

/-- [PROVED] The sum of the weighted BK witnesses over all plane binary shapes
and all permutations of the leaves is bounded by an exponential times a factorial. -/
theorem invasion_bk_labelled_tree_sum {q : ℝ} (hq : CriticalSummability q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o y : Site dd) (w : Site dd → ℝ) (n : ℕ),
      (∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z)) →
      (∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((n + 1).factorial : ℝ≥0∞) *
        ∑' z : InvasionTreeSites T, spreadLaw dd 1 (sourceWitness (fun _ => pc) (treeWitness o T z)) *
          treeLeafWeight w T z) ≤ ENNReal.ofReal (C ^ (n + 1) * (n + 1).factorial) := by
  let L := sourceLqNorm (tau pc) q
  let B := max 1 L
  have hL : 0 < L := sourceLqNorm_pos critical_sourceKernel hq.2.2
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let C := 4 * B ^ 3
  refine ⟨C, by dsimp only [C]; positivity, fun o y w n hw => ?_⟩
  set P := (n + 1).factorial
  have hpoint (T : BinaryTree Unit) (hT : T ∈ BinaryTree.treesOfNumNodesEq n) :
      invasionTreeDiagram w T o ≤ B ^ (3 * (n + 1)) := by
    let r := q.conjExponent
    have hr := (Real.HolderConjugate.conjExponent hq.1).symm.pos
    have hn (z : Site dd) := invasionTreeDiagram_nonneg (fun z => (hw z).1) T z
    have h := invasion_treeDiagram_norm hq y hw T
    have hsingle : invasionTreeDiagram w T o ^ r ≤ ∑' z, invasionTreeDiagram w T z ^ r :=
      h.1.le_tsum o (fun z _ => Real.rpow_nonneg (hn z) _)
    rw [← sourceLqNorm_rpow hn hr] at hsingle
    have hnorm := (Real.rpow_le_rpow_iff (hn o)
      (Real.rpow_nonneg (tsum_nonneg fun z => Real.rpow_nonneg (hn z) _) _) hr).mp hsingle
    have hnum := BinaryTree.mem_treesOfNumNodesEq.mp hT
    refine (hnorm.trans h.2).trans ?_
    change L ^ (3 * T.numNodes + 2) ≤ _
    rw [hnum]
    exact (pow_le_pow_left₀ hL.le (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have hcount : (BinaryTree.treesOfNumNodesEq n).card ≤ 4 ^ n := by
    rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan, catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
  calc
    _ ≤ ∑ _T ∈ BinaryTree.treesOfNumNodesEq n, ENNReal.ofReal (B ^ (3 * (n + 1)) * (P : ℝ)) := by
      refine Finset.sum_le_sum fun T hT => ?_
      rw [ENNReal.ofReal_mul (pow_nonneg hB.le _), ENNReal.ofReal_natCast]
      exact (mul_le_mul' le_rfl ((invasion_bk_weighted_tree hq y hw T o).trans
        (ENNReal.ofReal_le_ofReal (hpoint T hT)))).trans_eq (mul_comm _ _)
    _ = ENNReal.ofReal ((BinaryTree.treesOfNumNodesEq n).card * (B ^ (3 * (n + 1)) * (P : ℝ))) := by
      simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [C]
      rw [mul_pow, ← pow_mul]
      rw [mul_assoc]
      have hcard : ((BinaryTree.treesOfNumNodesEq n).card : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hcount
      exact mul_le_mul_of_nonneg_right (hcard.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)

end WeightedTrees

section Thinning

open ProbabilityTheory

local notation "μI" => (volume : Measure unitInterval)

private theorem measurable_decide_of {Ω : Type*} [MeasurableSpace Ω] {P : Ω → Prop}
    [∀ x, Decidable (P x)] (hP : MeasurableSet {x | P x}) :
    Measurable (fun x => decide (P x)) := by
  have h : Measurable (fun x => if P x then true else false) :=
    measurable_const.ite hP measurable_const
  convert h using 1
  funext x
  by_cases hx : P x <;> simp [hx]

private def mask {ι : Type*} (p : ℝ) (ω : ι → unitInterval) (e : ι) : Bool :=
  decide ((ω e : ℝ) ≤ p)

private theorem measurable_mask {ι : Type*} (p : ℝ) : Measurable (mask (ι := ι) p) := by
  refine measurable_pi_iff.mpr fun i => ?_
  apply measurable_decide_of
  exact measurableSet_le
    (continuous_subtype_val.measurable.comp (measurable_pi_apply (X := fun _ : ι => unitInterval) i))
    measurable_const

private theorem volume_mask_true {p : ℝ} (hp : p ∈ Icc 0 1) :
    μI {x : unitInterval | (x : ℝ) ≤ p} = ENNReal.ofReal p := by
  let a : unitInterval := ⟨p, hp⟩
  change μI (Iic a) = _
  exact unitInterval.volume_Iic a

private theorem map_pair_of_fields {ι : Type*} :
    ((Measure.infinitePi (fun _ : ι => μI)).prod (Measure.infinitePi (fun _ : ι => μI))).map
      (fun x (i : ι) => (x.1 i, x.2 i)) =
    Measure.infinitePi (fun _ : ι => Measure.prod μI μI) := by
  let ν := Measure.infinitePi (fun _ : Fin 2 × ι => μI)
  let field := MeasurableEquiv.curry (Fin 2) ι unitInterval
  let pair := MeasurableEquiv.curry ι (Fin 2) unitInterval
  let swap := MeasurableEquiv.piCongrLeft (fun _ : ι × Fin 2 => unitInterval) (Equiv.prodComm _ _)
  have hField : ν.map (MeasurableEquiv.finTwoArrow ∘ field) =
      (Measure.infinitePi (fun _ : ι => μI)).prod (Measure.infinitePi (fun _ : ι => μI)) := by
    rw [← Measure.map_map MeasurableEquiv.finTwoArrow.measurable field.measurable]
    rw [show ν.map field = Measure.infinitePi (fun _ : Fin 2 => Measure.infinitePi (fun _ : ι => μI))
      from Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : ι) => μI)]
    rw [Measure.infinitePi_eq_pi, (measurePreserving_finTwoArrow _).map_eq]
  have hSwap : ν.map swap = Measure.infinitePi (fun _ : ι × Fin 2 => μI) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ι × Fin 2 => μI) (Equiv.prodComm _ _)
  have hPair : ν.map (pair ∘ swap) =
      Measure.infinitePi (fun _ : ι => Measure.infinitePi (fun _ : Fin 2 => μI)) := by
    rw [← Measure.map_map pair.measurable swap.measurable, hSwap]
    exact Measure.infinitePi_map_curry (fun (_ : ι) (_ : Fin 2) => μI)
  have hm : Measurable (fun x : (ι → unitInterval) × (ι → unitInterval) =>
      fun i : ι => (x.1 i, x.2 i)) := by fun_prop
  rw [← hField, Measure.map_map hm (MeasurableEquiv.finTwoArrow.measurable.comp field.measurable)]
  have hEq : (fun x : (ι → unitInterval) × (ι → unitInterval) => fun i : ι => (x.1 i, x.2 i)) ∘
      (MeasurableEquiv.finTwoArrow ∘ field) =
      (fun x (i : ι) => MeasurableEquiv.finTwoArrow (x i)) ∘ (pair ∘ swap) := by
    funext x i
    rfl
  have hpairs : Measurable (fun x : ι → Fin 2 → unitInterval =>
      fun i : ι => MeasurableEquiv.finTwoArrow (x i)) :=
    measurable_pi_iff.mpr fun i => MeasurableEquiv.finTwoArrow.measurable.comp (measurable_pi_apply i)
  rw [hEq, ← Measure.map_map hpairs (pair.measurable.comp swap.measurable),
    hPair, Measure.infinitePi_map_pi (fun _ : ι => Measure.infinitePi (fun _ : Fin 2 => μI))
      (fun _ => MeasurableEquiv.finTwoArrow.measurable)]
  simp only [Measure.infinitePi_eq_pi, (measurePreserving_finTwoArrow μI).map_eq]

private theorem thinning_mask_map {ι : Type*} {p r : ℝ} (hp : p ∈ Icc 0 1) (hr : r ∈ Icc 0 1) :
    ((Measure.infinitePi (fun _ : ι => μI)).prod (Measure.infinitePi (fun _ : ι => μI))).map
        (fun x e => mask p x.1 e && mask r x.2 e) =
      (Measure.infinitePi (fun _ : ι => μI)).map (mask (p * r)) := by
  let f (z : unitInterval × unitInterval) := decide ((z.1 : ℝ) ≤ p ∧ (z.2 : ℝ) ≤ r)
  let g (z : unitInterval) := decide ((z : ℝ) ≤ p * r)
  have hf : Measurable f := measurable_decide_of
    ((measurableSet_le (continuous_subtype_val.measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_le (continuous_subtype_val.measurable.comp measurable_snd) measurable_const))
  have hg : Measurable g := measurable_decide_of
    (measurableSet_le continuous_subtype_val.measurable measurable_const)
  have hEq : (fun x : (ι → unitInterval) × (ι → unitInterval) => fun e =>
      mask p x.1 e && mask r x.2 e) = (fun x i => f (x i)) ∘ (fun x i => (x.1 i, x.2 i)) := by
    funext x e
    simp [f, mask]
  have hlocal : (Measure.prod μI μI).map f = Measure.map g μI := by
    have hprod : p * r ∈ Icc 0 1 := ⟨mul_nonneg hp.1 hr.1, (mul_le_of_le_one_left hr.1 hp.2).trans hr.2⟩
    have hmeas : MeasurableSet ({true} : Set Bool) := measurableSet_singleton _
    have htrue : ((Measure.prod μI μI).map f) {true} = (Measure.map g μI) {true} := by
      rw [Measure.map_apply hf hmeas, Measure.map_apply hg hmeas]
      have hF : f ⁻¹' ({true} : Set Bool) =
          {z : unitInterval | (z : ℝ) ≤ p} ×ˢ {z : unitInterval | (z : ℝ) ≤ r} := by
        ext z
        simp [f]
      have hG : g ⁻¹' ({true} : Set Bool) = {z : unitInterval | (z : ℝ) ≤ p * r} := by
        ext z
        simp [g]
      rw [hF, hG, Measure.prod_prod, volume_mask_true hp, volume_mask_true hr, volume_mask_true hprod,
        ENNReal.ofReal_mul hp.1]
    let : IsProbabilityMeasure ((Measure.prod μI μI).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure (Measure.map g μI) :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    apply Measure.ext_of_singleton
    intro b
    cases b
    · rw [show ({false} : Set Bool) = {true}ᶜ by ext x; cases x <;> simp,
        measure_compl hmeas (measure_ne_top _ _), measure_compl hmeas (measure_ne_top _ _),
        measure_univ, measure_univ, htrue]
    · exact htrue
  have hf' : Measurable (fun x : ι → unitInterval × unitInterval => fun i : ι => f (x i)) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  have hm : Measurable (fun x : (ι → unitInterval) × (ι → unitInterval) => fun i : ι => (x.1 i, x.2 i)) := by
    fun_prop
  rw [hEq, ← Measure.map_map hf' hm, map_pair_of_fields,
    Measure.infinitePi_map_pi (fun _ : ι => Measure.prod μI μI) (fun _ => hf)]
  change _ = (Measure.infinitePi fun _ : ι => μI).map (fun x i => g (x i))
  rw [Measure.infinitePi_map_pi (fun _ : ι => μI) (fun _ => hg), hlocal]

/-- Configurations with an all-open witness of at most `k` bonds on the edge set `ι`. -/
def boundedOpenWitness {ι : Type*} (P : Finset ι → Prop) (k : ℕ) : Set (ι → Bool) :=
  {b | ∃ F : Finset ι, F.card ≤ k ∧ P F ∧ ∀ e ∈ F, b e = true}

private theorem measurable_boundedOpenWitness {ι : Type*} [Countable ι] (P : Finset ι → Prop) (k : ℕ) :
    MeasurableSet (boundedOpenWitness P k) := by
  refine (Measurable.exists fun F => measurable_const.and (measurable_const.and ?_)).setOf
  exact Measurable.forall fun e => measurable_const.imp ((measurable_pi_apply e).eq_const _)

/-- [PROVED] Retaining open bonds independently with probability `r` multiplies
the probability of an event with witnesses of size at most `k` by at least `r^k`. -/
theorem invasion_witness_thinning {ι : Type*} [Countable ι] (P : Finset ι → Prop)
    {p r : ℝ} (hp : p ∈ Icc 0 1) (hr : r ∈ Icc 0 1) (k : ℕ) :
    ENNReal.ofReal r ^ k *
      Measure.infinitePi (fun _ : ι => μI) (mask p ⁻¹' boundedOpenWitness P k) ≤
      Measure.infinitePi (fun _ : ι => μI) (mask (p * r) ⁻¹' boundedOpenWitness P k) := by
  let μ := Measure.infinitePi (fun _ : ι => μI)
  let A := boundedOpenWitness P k
  let R (x : (ι → unitInterval) × (ι → unitInterval)) (i : ι) := mask p x.1 i && mask r x.2 i
  have hAm : MeasurableSet A := measurable_boundedOpenWitness P k
  have hm : Measurable R := measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun pair : Bool × Bool => pair.1 && pair.2)).comp
      (((measurable_pi_iff.mp (measurable_mask p) i).comp measurable_fst).prodMk
        ((measurable_pi_iff.mp (measurable_mask r) i).comp measurable_snd))
  have hEq : (μ.prod μ) (R ⁻¹' A) = μ (mask (p * r) ⁻¹' A) := by
    rw [← Measure.map_apply hm hAm, ← Measure.map_apply (measurable_mask _) hAm, thinning_mask_map hp hr]
  have hFibre (ω : ι → unitInterval) :
      (mask p ⁻¹' A).indicator (fun _ => ENNReal.ofReal r ^ k) ω ≤ μ (Prod.mk ω ⁻¹' (R ⁻¹' A)) := by
    by_cases h : ω ∈ mask p ⁻¹' A
    · rw [Set.indicator_of_mem h]
      obtain ⟨F, hFcard, hP, hF⟩ := h
      let S : Set (ι → unitInterval) := (F : Set ι).pi (fun _ => {x | (x : ℝ) ≤ r})
      have hsub : S ⊆ Prod.mk ω ⁻¹' (R ⁻¹' A) := by
        intro ξ hξ
        exact ⟨F, hFcard, hP, fun i hi => by
          change mask p ω i && mask r ξ i = true
          rw [show mask p ω i = true from hF i hi, Bool.true_and]
          change decide ((ξ i : ℝ) ≤ r) = true
          exact decide_eq_true_eq.mpr (hξ i hi)⟩
      have hS : μ S = ENNReal.ofReal r ^ F.card := by
        change Measure.infinitePi (fun _ : ι => μI) ((F : Set ι).pi (fun _ => {x | (x : ℝ) ≤ r})) = _
        rw [Measure.infinitePi_pi]
        · simp only [volume_mask_true hr, Finset.prod_const]
        · exact fun _ _ => measurableSet_le continuous_subtype_val.measurable measurable_const
      have hr' : ENNReal.ofReal r ≤ 1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.2
      exact (pow_le_pow_right_of_le_one' hr' hFcard).trans
        (hS.symm.le.trans (measure_mono hsub))
    · simp [Set.indicator_of_notMem h]
  change ENNReal.ofReal r ^ k * μ (mask p ⁻¹' A) ≤ μ (mask (p * r) ⁻¹' A)
  rw [← hEq, Measure.prod_apply (hm hAm)]
  rw [← lintegral_indicator_const ((measurable_mask p) hAm)]
  exact lintegral_mono hFibre

private def pathBond (x y : Site dd) : WP2.Bond dd :=
  if h : ∃ i, WP2.step x i = y then (x, h.choose)
  else if h : ∃ i, WP2.step y i = x then (y, h.choose) else (0, 0)

private theorem pathBond_weight (ω : WP2.Wgt dd) {x y : Site dd} (h : WP2.adj x y) :
    WP2.weight ω x y = ω (pathBond x y) := by
  unfold WP2.weight pathBond
  split_ifs with hxy hyx <;> try rfl
  exact (h.elim hxy hyx).elim

private def intrinsicWitness (o : Site dd) (R : ℕ) {j : ℕ} (z : Fin j → Site dd)
    (F : Finset (WP2.Bond dd)) : Prop :=
  ∀ i, ∃ w : WP2.Walk dd, w.len ≤ R ∧ w.atSite 0 = o ∧ w.atSite w.len = z i ∧
    ∀ k < w.len, WP2.adj (w.atSite k) (w.atSite (k + 1)) ∧
      pathBond (w.atSite k) (w.atSite (k + 1)) ∈ F

private theorem intrinsicTuple_eq_witness (p : ℝ) (o : Site dd) (R : ℕ) {j : ℕ}
    (z : Fin j → Site dd) :
    {ω | ∀ i, z i ∈ intrinsicBall ω p R o} =
      mask p ⁻¹' boundedOpenWitness (intrinsicWitness o R z) (j * R) := by
  ext ω
  constructor
  · intro h
    choose w hlen hstart hfinish hw using (show ∀ i, z i ∈ intrinsicBall ω p R o from h)
    let b (i : Fin j) (k : ℕ) := pathBond ((w i).atSite k) ((w i).atSite (k + 1))
    let F (i : Fin j) := (Finset.range (w i).len).image (b i)
    let E := Finset.univ.biUnion F
    have hcard : E.card ≤ j * R := calc
      _ ≤ ∑ i : Fin j, (F i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin j, R := Finset.sum_le_sum fun i _ =>
        Finset.card_image_le.trans (Finset.card_range _ ▸ hlen i)
      _ = _ := by simp
    refine ⟨E, hcard, fun i => ⟨w i, hlen i, hstart i, hfinish i, fun k hk => ?_⟩, ?_⟩
    · exact ⟨((hw i).2 k hk).1,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩⟩
    · intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hadj, hopen⟩ := ((hw i).2 k (Finset.mem_range.mp hk)).2
      exact decide_eq_true_eq.mpr ((pathBond_weight ω hadj) ▸ hopen)
  · rintro ⟨F, _, hF, hOpen⟩ i
    obtain ⟨w, hlen, hs, hf, hw⟩ := hF i
    refine ⟨w, hlen, hs, hf, fun _ _ => mem_univ _, fun k hk => ?_⟩
    obtain ⟨ha, he⟩ := hw k hk
    exact ⟨ha, ha, (pathBond_weight ω ha).trans_le (decide_eq_true_eq.mp (hOpen _ he))⟩

private theorem measurable_intrinsicBall (p : ℝ) (o z : Site dd) (R : ℕ) :
    MeasurableSet {ω | z ∈ intrinsicBall ω p R o} := by
  have h := intrinsicTuple_eq_witness p o R (j := 1) (fun _ => z)
  simp only [Fin.forall_fin_one] at h
  rw [h]
  exact (measurable_mask _) (measurable_boundedOpenWitness _ _)

private theorem measurable_invasion_cluster (p : ℝ) (o z : Site dd) :
    MeasurableSet {ω | z ∈ WP2.cluster ω p univ o} := by
  have h : {ω | z ∈ WP2.cluster ω p univ o} = ⋃ R : ℕ, {ω | z ∈ intrinsicBall ω p R o} := by
    ext ω
    constructor
    · rintro ⟨w, hs, hf, hw⟩
      exact mem_iUnion.mpr ⟨w.len, w, le_rfl, hs, hf, hw⟩
    · intro h
      obtain ⟨_, w, _, hs, hf, hw⟩ := mem_iUnion.mp h
      exact ⟨w, hs, hf, hw⟩
  exact h ▸ MeasurableSet.iUnion (measurable_intrinsicBall p o z)

private theorem occupation_pow_tsum {α : Type*} (f : α → ℝ≥0∞) (j : ℕ) :
    (∑' x, f x) ^ j = ∑' z : Fin j → α, ∏ i, f (z i) := by
  induction j with
  | zero =>
    let : Unique (Fin 0 → α) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext (fun i => Fin.elim0 i)⟩
    simp
  | succ j ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (j + 1) => α)).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [pow_succ', ih, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun _ => ENNReal.tsum_mul_left.symm

private theorem occupation_moment_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Site dd → ℝ) {S : Ω → Set (Site dd)} (hM : ∀ z, MeasurableSet {ω | z ∈ S ω})
    (j : ℕ) :
    (∫⁻ ω, occupation w (S ω) ^ j ∂μ) =
      ∑' z : Fin j → Site dd, (∏ i, ENNReal.ofReal (w (z i))) * μ {ω | ∀ i, z i ∈ S ω} := by
  let A (z : Fin j → Site dd) := {ω | ∀ i, z i ∈ S ω}
  have hA (z : Fin j → Site dd) : MeasurableSet (A z) := by
    have h : A z = ⋂ i, {ω | z i ∈ S ω} := by ext ω; simp [A]
    rw [h]
    exact MeasurableSet.iInter (fun i => hM (z i))
  have hEq (z : Fin j → Site dd) :
      (fun ω => ∏ i, if z i ∈ S ω then ENNReal.ofReal (w (z i)) else 0) =
      (A z).indicator (fun _ => ∏ i, ENNReal.ofReal (w (z i))) := by
    funext ω
    by_cases h : ω ∈ A z
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => ite_eq_left ((show ∀ i, z i ∈ S ω from h) i)
    · rw [Set.indicator_of_notMem h]
      have h' : ¬ ∀ i, z i ∈ S ω := h
      obtain ⟨i, hi⟩ := not_forall.mp h'
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  simp_rw [occupation, occupation_pow_tsum]
  rw [lintegral_tsum]
  · exact tsum_congr fun z => by rw [hEq, lintegral_indicator_const (hA z)]
  · intro z
    rw [hEq]
    exact (measurable_const.indicator (hA z)).aemeasurable

/-- [PROVED] The finite-path thinning comparison for every power of the
occupation of an intrinsic ball. -/
theorem invasion_intrinsic_thinning {p₀ p : ℝ} (hp₀ : 0 < p₀) (h₀p : p₀ ≤ p) (hp₁ : p ≤ 1)
    (R j : ℕ) (o : Site dd) (w : Site dd → ℝ) :
    ENNReal.ofReal (p₀ / p) ^ (j * R) *
      (∫⁻ ω, occupation w (intrinsicBall ω p R o) ^ j ∂WP2.law dd) ≤
      ∫⁻ ω, occupation w (WP2.cluster ω p₀ univ o) ^ j ∂WP2.law dd := by
  rw [occupation_moment_eq _ w (fun z => measurable_intrinsicBall p o z R),
    occupation_moment_eq _ w (measurable_invasion_cluster p₀ o), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have hpos := hp₀.trans_le h₀p
  have hq : p₀ / p ∈ Icc 0 1 := ⟨div_nonneg hp₀.le hpos.le, (div_le_one hpos).mpr h₀p⟩
  have h := invasion_witness_thinning (intrinsicWitness o R z) ⟨hpos.le, hp₁⟩ hq (j * R)
  rw [show p * (p₀ / p) = p₀ by field, ← intrinsicTuple_eq_witness, ← intrinsicTuple_eq_witness] at h
  have hsubset : {ω | ∀ i, z i ∈ intrinsicBall ω p₀ R o} ⊆ {ω | ∀ i, z i ∈ WP2.cluster ω p₀ univ o} := by
    intro ω hω i
    obtain ⟨P, _, h1, h2, hP⟩ := hω i
    exact ⟨P, h1, h2, hP⟩
  rw [← mul_left_comm]
  exact mul_le_mul' le_rfl (h.trans (measure_mono hsubset))

/-- The critical weighted cluster occupation bound used in the prefix argument. -/
def InvasionCriticalOccupation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (o y : Site dd) (w : Site dd → ℝ) (j : ℕ),
    (∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z)) →
    (∫⁻ ω, occupation w (WP2.cluster ω pc univ o) ^ j ∂WP2.law dd) ≤ ENNReal.ofReal (C ^ j * j.factorial)

private theorem intrinsic_thinning_retention {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    (Real.exp (4 / pc))⁻¹ ≤ (pc / (pc + h)) ^ (2 * ⌊h⁻¹⌋₊ + 2) := by
  have hpc := source_pc_pos
  let R := 2 * ⌊h⁻¹⌋₊ + 2
  have hpos : 0 < (pc + h) / pc := div_pos (add_pos hpc hh) hpc
  have hfloor := Nat.floor_le (inv_nonneg.mpr hh.le)
  have hr : h * (R : ℝ) ≤ 4 := by
    dsimp only [R]
    push_cast
    have h := mul_le_mul_of_nonneg_left hfloor hh.le
    rw [mul_inv_cancel₀ hh.ne'] at h
    nlinarith only [h, hh₁]
  have hcomp : ((pc + h) / pc) ^ R ≤ Real.exp (4 / pc) := calc
    _ = (1 + h / pc) ^ R := by rw [add_div, div_self hpc.ne']
    _ ≤ Real.exp (h / pc) ^ R :=
      pow_le_pow_left₀ (by positivity) ((add_comm _ _).le.trans (Real.add_one_le_exp (h / pc))) R
    _ = Real.exp ((R : ℝ) * (h / pc)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← mul_div_assoc, mul_comm (R : ℝ) h]; gcongr)
  have h := inv_anti₀ (pow_pos hpos _) hcomp
  rwa [← inv_pow, inv_div] at h

/-- [PROVED] The intrinsic radius in `claim18` costs only a constant to the power
of the moment order. The bound holds also at moment order zero. -/
theorem invasion_occupation_of_critical {h₀ : ℝ} (h₀₁ : h₀ ≤ 1) (hpc : pc + h₀ ≤ 1)
    (hcrit : InvasionCriticalOccupation) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o y : Site dd) (w : Site dd → ℝ) (j : ℕ),
      (∀ z, 0 ≤ w z ∧ w z ≤ tau pc (y - z)) →
      (∫⁻ ω, occupation w (WP2.cluster ω pc univ o) ^ j ∂WP2.law dd) ≤ ENNReal.ofReal (C ^ j * j.factorial) ∧
      ∀ h ∈ Ioc 0 h₀,
        (∫⁻ ω, occupation w (intrinsicBall ω (pc + h) (2 * ⌊h⁻¹⌋₊ + 2) o) ^ j ∂WP2.law dd) ≤
          ENNReal.ofReal (C ^ j * j.factorial) := by
  obtain ⟨C, hC, hcrit⟩ := hcrit
  let D := Real.exp (4 / pc)
  have hD : 0 < D := Real.exp_pos _
  have hD₁ : 1 ≤ D := Real.one_le_exp_iff.mpr (div_nonneg (by norm_num) source_pc_pos.le)
  refine ⟨D * C, mul_pos hD hC, fun o y w j hw => ⟨?_, fun h hh => ?_⟩⟩
  · exact (hcrit o y w j hw).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC.le (le_mul_of_one_le_left hC.le hD₁) _) (Nat.cast_nonneg _)))
  · let R := 2 * ⌊h⁻¹⌋₊ + 2
    have hh₁ := hh.2.trans h₀₁
    have hret := invasion_intrinsic_thinning source_pc_pos
      (le_add_of_nonneg_right hh.1.le) (le_trans (add_le_add le_rfl hh.2) hpc) R j o w
    have hpre : ENNReal.ofReal ((D⁻¹) ^ j) ≤ ENNReal.ofReal (pc / (pc + h)) ^ (j * R) := by
      have hρ : 0 ≤ pc / (pc + h) := div_nonneg source_pc_pos.le (add_nonneg source_pc_pos.le hh.1.le)
      rw [Nat.mul_comm j R, pow_mul, ← ENNReal.ofReal_pow hρ R, ← ENNReal.ofReal_pow (pow_nonneg hρ R) j]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hD.le)
        (intrinsic_thinning_retention hh.1 hh₁) _)
    have h' := (mul_le_mul' hpre (le_refl _)).trans (hret.trans (hcrit o y w j hw))
    have hcancel : ENNReal.ofReal (D ^ j) * ENNReal.ofReal ((D⁻¹) ^ j) = 1 := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hD.le _), ← mul_pow, mul_inv_cancel₀ hD.ne', one_pow,
        ENNReal.ofReal_one]
    have hscaled := mul_le_mul' (le_refl (ENNReal.ofReal (D ^ j))) h'
    rwa [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (pow_nonneg hD.le _), ← mul_assoc, ← mul_pow] at hscaled

end Thinning

section ImprovedMoments

open private momentIncrement momentIncrement_nonneg momentIncrement_le
  stretched_tail_partial_sum from MSF10.FiniteSource
open private nearestLabels nearestOpened_iff wp2_connectedIn_iff prefix_eq_visited prefix_next_outside
  from MSF10.FiniteSource
open private connectedIn from MSF.Highdim.StatementsA
open private path_crosses spreadOpened_symm from MSF.Highdim.ProofForestLower
open private words consWord representative representative_cons probability_le_integral
  from MSF.Highdim.ProofTargetDensity

/-- The set of sites whose percolation cluster at the given level is infinite. -/
def infiniteClusterSites (ω : WP2.Wgt dd) (p : ℝ) : Set (Site dd) :=
  {x | (WP2.cluster ω p univ x).Infinite}

private theorem invasion_cluster_reachable (ω : WP2.Wgt dd) (p : ℝ) (x y : Site dd) :
    y ∈ WP2.cluster ω p univ x ↔ Relation.ReflTransGen (WP2.opened ω p) x y := by
  simpa only [WP2.cluster, mem_ofPred_eq, connectedIn, mem_univ, true_and] using
    wp2_connectedIn_iff univ (fun _ _ h => h.1) x y

private theorem invasion_open_symm {ω : WP2.Wgt dd} {p : ℝ} {x y : Site dd}
    (h : WP2.opened ω p x y) : WP2.opened ω p y x := by
  let η := nearestLabels.symm ω
  have hη : nearestLabels η = ω := nearestLabels.apply_symm_apply ω
  rw [← hη, nearestOpened_iff] at h ⊢
  exact spreadOpened_symm h

private theorem infiniteClusterSites_of_open {ω : WP2.Wgt dd} {p : ℝ} {x y : Site dd}
    (hx : x ∈ infiniteClusterSites ω p) (hxy : WP2.opened ω p x y) :
    y ∈ infiniteClusterSites ω p := by
  exact hx.mono fun z hz => (invasion_cluster_reachable ω p y z).mpr
    ((Relation.ReflTransGen.single (invasion_open_symm hxy)).trans
      ((invasion_cluster_reachable ω p x z).mp hz))

private theorem invasion_prefix_minimizer (ω : WP2.Wgt dd) (n : ℕ) :
    let A := WP2.visited ω univ 0 n
    let e := WP2.primEdge ω univ 0 n
    e.1 ∈ A ∧ e.2 ∉ A ∧ WP2.adj e.1 e.2 ∧
      ∀ u ∈ A, ∀ v ∉ A, WP2.adj u v → WP2.weight ω e.1 e.2 ≤ WP2.weight ω u v := by
  let A := WP2.visited ω univ 0 n
  let elig (e : Site dd × Site dd) := e.1 ∈ A ∧ e.2 ∈ univ ∧ e.2 ∉ A ∧ WP2.adj e.1 e.2
  let minEdge (e : Site dd × Site dd) := elig e ∧
    ∀ f, elig f → WP2.weight ω e.1 e.2 ≤ WP2.weight ω f.1 f.2
  have hEx : ∃ e, minEdge e := by
    by_contra hn
    have h := prefix_next_outside ω n
    change (WP2.nextEdge ω univ A 0).2 ∉ (prefixSites ω (n + 1) : Set (Site dd)) at h
    unfold WP2.nextEdge at h
    rw [dite_eq_right hn] at h
    exact h (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  dsimp only [WP2.primEdge, WP2.nextEdge]
  rw [dite_eq_left hEx]
  have he := hEx.choose_spec
  exact ⟨he.1.1, he.1.2.2.1, he.1.2.2.2, fun u hu v hv hadj =>
    he.2 (u, v) ⟨hu, mem_univ _, hv, hadj⟩⟩

private theorem invasion_frontier_after_contact (ω : WP2.Wgt dd) (p : ℝ) (n : ℕ) :
    let A := WP2.visited ω univ 0 n
    let T := infiniteClusterSites ω p
    (A ∩ T).Nonempty →
      ∀ u ∈ A, u ∉ T → ∀ v ∉ A, WP2.adj u v → p < WP2.weight ω u v := by
  induction n with
  | zero =>
    dsimp only [WP2.visited]
    rintro ⟨x, hx, hxT⟩ u hu huT v _ _
    have hxu : x = u := (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hu).symm
    exact (huT (hxu ▸ hxT)).elim
  | succ n ih =>
    let A := WP2.visited ω univ 0 n
    let T := infiniteClusterSites ω p
    let e := WP2.primEdge ω univ 0 n
    obtain ⟨he₁, he₂, heAdj, heMin⟩ := invasion_prefix_minimizer ω n
    change (insert e.2 A ∩ T).Nonempty →
      ∀ u ∈ insert e.2 A, u ∉ T → ∀ v ∉ insert e.2 A, WP2.adj u v → p < WP2.weight ω u v
    intro hHit
    by_cases hOld : (A ∩ T).Nonempty
    · obtain ⟨x, hx, hxT⟩ := hOld
      have hA : A.Finite := by
        change (WP2.visited ω univ 0 n).Finite
        rw [← prefix_eq_visited]
        exact Finset.finite_toSet _
      obtain ⟨y, hy, hyA⟩ := Set.not_subset.mp (fun h => hxT (hA.subset h))
      obtain ⟨u, hu, v, hv, huv, _⟩ := path_crosses ((invasion_cluster_reachable ω p x y).mp hy) hx hyA
      have heOpen : WP2.opened ω p e.1 e.2 := ⟨heAdj, (heMin u hu v hv huv.1).trans huv.2⟩
      have heT : e.1 ∈ T := by
        by_contra hn
        exact (not_lt_of_ge heOpen.2) (ih ⟨x, hx, hxT⟩ e.1 he₁ hn e.2 he₂ heAdj)
      have he₂T := infiniteClusterSites_of_open heT heOpen
      intro u hu huT v hv hadj
      rcases mem_insert_iff.mp hu with rfl | hu
      · exact (huT he₂T).elim
      · exact ih ⟨x, hx, hxT⟩ u hu huT v (fun hv' => hv (mem_insert_of_mem _ hv')) hadj
    · obtain ⟨x, hx, hxT⟩ := hHit
      have hx' : x = e.2 := (mem_insert_iff.mp hx).resolve_right (fun h => hOld ⟨x, h, hxT⟩)
      have he₂T : e.2 ∈ T := hx' ▸ hxT
      have hgt : p < WP2.weight ω e.1 e.2 := by
        by_contra! hle
        exact hOld ⟨e.1, he₁, infiniteClusterSites_of_open he₂T (invasion_open_symm ⟨heAdj, hle⟩)⟩
      intro u hu huT v hv hadj
      have hu' := (mem_insert_iff.mp hu).resolve_left (fun h => huT (h.symm ▸ he₂T))
      exact hgt.trans_le (heMin u hu' v (fun hv' => hv (mem_insert_of_mem _ hv')) hadj)

private theorem invasion_next_in_infiniteCluster (ω : WP2.Wgt dd) (p : ℝ) (n : ℕ)
    (hHit : (WP2.visited ω univ 0 n ∩ infiniteClusterSites ω p).Nonempty) :
    WP2.primAt ω univ 0 (n + 1) ∈ infiniteClusterSites ω p := by
  obtain ⟨x, hx, hxT⟩ := hHit
  let A := WP2.visited ω univ 0 n
  let e := WP2.primEdge ω univ 0 n
  obtain ⟨he₁, he₂, heAdj, heMin⟩ := invasion_prefix_minimizer ω n
  have hA : A.Finite := by
    change (WP2.visited ω univ 0 n).Finite
    rw [← prefix_eq_visited]
    exact Finset.finite_toSet _
  obtain ⟨y, hy, hyA⟩ := Set.not_subset.mp (fun h => hxT (hA.subset h))
  obtain ⟨u, hu, v, hv, huv, _⟩ := path_crosses ((invasion_cluster_reachable ω p x y).mp hy) hx hyA
  have heOpen : WP2.opened ω p e.1 e.2 := ⟨heAdj, (heMin u hu v hv huv.1).trans huv.2⟩
  have heT : e.1 ∈ infiniteClusterSites ω p := by
    by_contra hn
    exact (not_lt_of_ge heOpen.2)
      (invasion_frontier_after_contact ω p n ⟨x, hx, hxT⟩ e.1 he₁ hn e.2 he₂ heAdj)
  exact infiniteClusterSites_of_open heT heOpen

/-- [PROVED] After the first contact with an infinite open cluster, all later
sites remain in the union of infinite clusters at that level. -/
theorem invasion_stays_in_infiniteCluster (ω : WP2.Wgt dd) (p : ℝ) {j n : ℕ} (hj : j ≤ n)
    (hHit : WP2.primAt ω univ 0 j ∈ infiniteClusterSites ω p) :
    WP2.primAt ω univ 0 n ∈ infiniteClusterSites ω p := by
  rcases hj.eq_or_lt with rfl | hn
  · exact hHit
  · cases n with
    | zero => omega
    | succ k =>
      apply invasion_next_in_infiniteCluster
      rw [← prefix_eq_visited]
      exact ⟨WP2.primAt ω univ 0 j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hn, rfl⟩, hHit⟩

/-- [PROVED] A prefix that reaches an infinite cluster among its first (m)
sites has at least (n+1-m) sites in infinite clusters among its first (n) sites. -/
theorem invasion_prefix_infiniteCluster_card {ω : WP2.Wgt dd} {h : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hHit : ω ∉ entranceTail h m) :
    n + 1 - m ≤ ((prefixSites ω n).filter (· ∈ infiniteClusterSites ω (pc + h))).card := by
  have hVisit : ∃ j < m, WP2.primAt ω univ 0 j ∈ infiniteClusterSites ω (pc + h) := by
    by_contra h
    apply hHit
    exact fun j hj hInf => h ⟨j, hj, hInf⟩
  obtain ⟨j, hj, hjHit⟩ := hVisit
  let siteAt := WP2.primAt ω univ 0
  have hinj : Function.Injective siteAt := by
    have hne (a b : ℕ) (hab : a < b) : siteAt a ≠ siteAt b := by
      cases b with
      | zero => omega
      | succ k =>
        intro he
        exact prefix_next_outside ω k
          (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr hab, he⟩)
    intro a b he
    rcases lt_trichotomy a b with h | rfl | h
    · exact (hne _ _ h he).elim
    · rfl
    · exact (hne _ _ h he.symm).elim
  let S := (Finset.Ico j n).image siteAt
  have hcard : S.card = n - j := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico]
  have hsub : S ⊆ (prefixSites ω n).filter (· ∈ infiniteClusterSites ω (pc + h)) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjk, hkn⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hkn, rfl⟩,
      invasion_stays_in_infiniteCluster ω (pc + h) hjk hjHit⟩
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact (by omega : n + 1 - m ≤ n - j).trans hle

private def representativeWeight {V : Type*} [DecidableEq V] (w : V → ℝ)
    (rel : V → V → Prop) (B S : Finset V) (j : ℕ) : ℝ :=
  ∑ zs ∈ words B j, if representative rel S zs then (zs.map w).prod else 0

private theorem representativeWeight_succ {V : Type*} [DecidableEq V] (w : V → ℝ)
    (rel : V → V → Prop) {B S : Finset V} (hS : S ⊆ B) (j : ℕ) :
    representativeWeight w rel B S (j + 1) =
      ∑ z ∈ S, w z * representativeWeight w rel B (S.filter fun x => ¬ rel z x) j := by
  unfold representativeWeight
  rw [words, Finset.sum_map, Finset.product_eq_sprod, Finset.sum_product]
  have h (z : V) :
      (∑ zs ∈ words B j, if representative rel S (consWord (z, zs)) then
        ((consWord (z, zs)).map w).prod else 0) =
      if z ∈ S then w z * ∑ zs ∈ words B j,
        if representative rel (S.filter fun x => ¬ rel z x) zs then (zs.map w).prod else 0 else 0 := by
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun zs _ => ?_
      change (if representative rel S (z :: zs) then w z * (zs.map w).prod else 0) = _
      rw [representative_cons, and_iff_right hz, mul_ite, mul_zero]
    · rw [ite_eq_right hz]
      exact Finset.sum_eq_zero fun zs _ => by
        change (if representative rel S (z :: zs) then w z * (zs.map w).prod else 0) = _
        rw [representative_cons, ite_eq_right (fun hs => hz hs.1)]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

private theorem representativeWeight_lower {V : Type*} [DecidableEq V] {w : V → ℝ} (hw : ∀ z, 0 ≤ w z)
    (rel : V → V → Prop) (B : Finset V) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (j : ℕ)
    (S : Finset V) (hS : S ⊆ B)
    (hball : ∀ z ∈ S, (∑ x ∈ S.filter (rel z), w x) ≤ M)
    (hMass : a + (j : ℝ) * M ≤ ∑ z ∈ S, w z) :
    a ^ j ≤ representativeWeight w rel B S j := by
  induction j generalizing S with
  | zero => simp [representativeWeight, words, representative]
  | succ j ih =>
    rw [representativeWeight_succ w rel hS, pow_succ']
    calc
      _ ≤ (∑ z ∈ S, w z) * a ^ j :=
        mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans hMass) (pow_nonneg ha _)
      _ = ∑ z ∈ S, w z * a ^ j := Finset.sum_mul ..
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (hw z)
        let S' := S.filter fun x => ¬ rel z x
        have hsub : S' ⊆ S := Finset.filter_subset _ _
        apply ih S' (hsub.trans hS)
        · intro u hu
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
            (fun x _ _ => hw x)).trans (hball u (hsub hu))
        · have heq : (∑ x ∈ S.filter (rel z), w x) + (∑ x ∈ S', w x) = ∑ x ∈ S, w x := by
            rw [Finset.sum_filter_add_sum_filter_not]
          push_cast at hMass
          linarith only [heq, hMass, hball z hz]

private theorem words_weight_sum {V : Type*} [DecidableEq V] (B : Finset V) (w : V → ℝ) (j : ℕ) :
    ∑ zs ∈ words B j, (zs.map w).prod = (∑ z ∈ B, w z) ^ j := by
  induction j with
  | zero => simp [words]
  | succ j ih =>
    rw [words, Finset.sum_map, Finset.product_eq_sprod, Finset.sum_product, pow_succ']
    change (∑ z ∈ B, ∑ zs ∈ words B j, w z * (zs.map w).prod) = _
    simp only [← Finset.mul_sum, ih, Finset.sum_mul]

/-- [PROVED] The separated-representative counting estimate for nonnegative weights.
A bound (b^j) for each ordered list of (j) representatives gives an exponential
tail above (jM + e b sum w), where (M) bounds the mass removed at each choice. -/
theorem invasion_weighted_representative_tail {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset V) (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (S : Ω → Finset V) (rel : Ω → V → V → Prop) (G : Set Ω)
    {M b : ℝ} (hM : 0 ≤ M) (hb : 0 < b) (hTotal : 0 < ∑ z ∈ B, w z)
    (hSub : ∀ ω ∈ G, S ω ⊆ B)
    (hBall : ∀ ω ∈ G, ∀ z ∈ S ω, (∑ x ∈ (S ω).filter (rel ω z), w x) ≤ M)
    (j : ℕ)
    (hMeas : ∀ zs ∈ words B j, MeasurableSet {ω | representative (rel ω) (S ω) zs})
    (hSep : ∀ zs ∈ words B j, μ.real {ω | representative (rel ω) (S ω) zs} ≤ b ^ j) :
    μ.real {ω | ω ∈ G ∧ (j : ℝ) * M + Real.exp 1 * (b * ∑ z ∈ B, w z) < ∑ z ∈ S ω, w z} ≤
      Real.exp (-(j : ℝ)) := by
  let a := Real.exp 1 * (b * ∑ z ∈ B, w z)
  let N (ω : Ω) := representativeWeight w (rel ω) B (S ω) j
  have ha : 0 < a := mul_pos (Real.exp_pos _) (mul_pos hb hTotal)
  have hN (ω : Ω) : 0 ≤ N ω :=
    Finset.sum_nonneg fun zs _ => by
      split
      · exact List.prod_nonneg (by simpa using fun z _ => hw z)
      · exact le_rfl
  have hi (zs : List V) (hzs : zs ∈ words B j) :
      Integrable ({ω | representative (rel ω) (S ω) zs}.indicator (fun _ => (zs.map w).prod)) μ :=
    (integrable_const _).indicator (hMeas zs hzs)
  have hNdef : N = fun ω => ∑ zs ∈ words B j,
      {ω | representative (rel ω) (S ω) zs}.indicator (fun _ => (zs.map w).prod) ω := rfl
  have hNi : Integrable N μ := hNdef ▸ integrable_finsetSum _ hi
  have hMean : (∫ ω, N ω ∂μ) ≤ (b * ∑ z ∈ B, w z) ^ j := by
    rw [hNdef, integral_finsetSum _ hi]
    calc
      _ ≤ ∑ zs ∈ words B j, b ^ j * (zs.map w).prod := by
        refine Finset.sum_le_sum fun zs hzs => ?_
        rw [integral_indicator_const (zs.map w).prod (hMeas zs hzs), smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hSep zs hzs) (List.prod_nonneg (by simpa using fun z _ => hw z))
      _ = _ := by rw [← Finset.mul_sum, words_weight_sum, mul_pow]
  have hLarge (ω : Ω) (hω : ω ∈ G ∧ (j : ℝ) * M + a < ∑ z ∈ S ω, w z) : a ^ j ≤ N ω :=
    representativeWeight_lower hw (rel ω) B ha.le hM j (S ω) (hSub ω hω.1) (hBall ω hω.1)
      ((add_comm _ _).le.trans hω.2.le)
  calc
    _ ≤ (∫ ω, N ω ∂μ) / a ^ j := probability_le_integral (pow_pos ha _) hLarge hNi hN
    _ ≤ (b * ∑ z ∈ B, w z) ^ j / a ^ j := div_le_div_of_nonneg_right hMean (pow_nonneg ha.le _)
    _ = _ := by
      rw [← div_pow, show (b * ∑ z ∈ B, w z) / a = (Real.exp 1)⁻¹ by
        dsimp only [a]; field_simp [Real.exp_pos _, hb.ne', hTotal.ne'],
        ← Real.exp_neg, ← Real.exp_nat_mul]
      simp

/-- The high-probability capacity bound in Dec6 `claim:summability-invasion`. -/
def InvasionCapacityTail : Prop :=
  ∀ H : ℝ, 0 < H → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    WP2.prob {ω | tauCapacity (prefixSites ω n) < c * (n : ℝ) / Real.log (2 * n) ^ 2} ≤
      C * (n : ℝ) ^ (-H)

/-- [PROVED] A subset with uniformly bounded counting potential gives an admissible
source measure on the entire prefix. -/
theorem invasion_capacity_of_counting_bound {U P : Finset (Site dd)} (hUP : U ⊆ P)
    {L : ℝ} (hL : 0 < L) (hPotential : ∀ y, (∑ z ∈ U, tau pc (y - z)) ≤ L) :
    (U.card : ℝ) / L ≤ tauCapacity P := by
  let μ (z : P) := if (z.val ∈ U) then 1 / L else 0
  have hfilter : P.filter (· ∈ U) = U := by
    ext z
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hUP h, h⟩⟩
  have hsum : ∑ z : P, μ z = (U.card : ℝ) / L := by
    let b (z : Site dd) := if z ∈ U then (1 : ℝ) / L else 0
    change (∑ z : P, b z.val) = _
    rw [Finset.sum_coe_sort P b]
    dsimp only [b]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hμ : Admissible (tau pc) μ := by
    refine ⟨fun z => by dsimp only [μ]; split <;> positivity, fun y => ?_⟩
    let b (z : Site dd) := tau pc (y - z) * (if z ∈ U then 1 / L else 0)
    change (∑ z : P, b z.val) ≤ 1
    rw [Finset.sum_coe_sort P b]
    simp only [b, mul_ite, mul_one_div, mul_zero, ← Finset.sum_filter, ← Finset.sum_div]
    rw [hfilter]
    exact (div_le_one hL).mpr (hPotential y)
  rw [← onesided01_proved.2 P, ← hsum]
  exact mass_le_capacity critical_sourceKernel hμ

/-- [PROVED] The tail-sum moment bounds each early-invasion tail by Markov's inequality. -/
theorem invasion_markov_tail {h K : ℝ} {j n : ℕ} (hj : 1 ≤ j) (hn : 1 ≤ n)
    (hK : 0 ≤ K) (hm : entranceMoment h j ≤ ENNReal.ofReal K) :
    WP2.prob (entranceTail h n) ≤ K / (n : ℝ) ^ j := by
  let μ := WP2.law dd
  let : IsProbabilityMeasure μ := by unfold μ WP2.law; infer_instance
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ k ∈ Finset.range n, momentIncrement j k = (n : ℝ) ^ j := by
    have hstep (k : ℕ) : momentIncrement j k = (fun i : ℕ => (i : ℝ) ^ j) (k + 1) -
        (fun i : ℕ => (i : ℝ) ^ j) k := by simp only [momentIncrement, Nat.cast_add, Nat.cast_one]
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ j), Nat.cast_zero,
      zero_pow (Nat.ne_of_gt hj), sub_zero]
  have hle : ENNReal.ofReal ((n : ℝ) ^ j * WP2.prob (entranceTail h n)) ≤ ENNReal.ofReal K := calc
    _ = ∑ k ∈ Finset.range n, ENNReal.ofReal (momentIncrement j k) * μ (entranceTail h n) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => momentIncrement_nonneg j k), hsum,
        ENNReal.ofReal_mul (pow_nonneg hn₀.le _)]
      congr 1
      exact ENNReal.ofReal_toReal (measure_ne_top μ _)
    _ ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (momentIncrement j k) * μ (entranceTail h (k + 1)) := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul' le_rfl (measure_mono ?_)
      intro ω hω i hi
      exact hω i (by have := Finset.mem_range.mp hk; omega)
    _ ≤ entranceMoment h j := ENNReal.sum_le_tsum _
    _ ≤ _ := hm
  rw [le_div_iff₀ (pow_pos hn₀ _), mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hle

/-- [PROVED] The initial exponent (2q) makes a prefix that remains outside the
infinite cluster for half its length polynomially unlikely to every order
at the choice (h=h_0 n^{-1/3}). -/
theorem invasion_early_tail {q : ℝ} (hq : CriticalSummability q) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ pc + h₀ ≤ 1 ∧ ∀ H : ℝ, 0 < H →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        WP2.prob (entranceTail (h₀ * (n : ℝ) ^ (-1 / 3 : ℝ)) ((n + 1) / 2)) ≤
          C * (n : ℝ) ^ (-H) := by
  obtain ⟨h₀, hh₀, hpc, hMoment⟩ := finiteSource_initialMoment hq
  refine ⟨h₀, hh₀, hpc, fun H hH => ?_⟩
  let a := 1 - 2 * q / 3
  have ha : 0 < a := by dsimp only [a]; linarith only [hq.2.1]
  obtain ⟨j, hj⟩ := exists_nat_gt (H / a)
  have hj₁ : 1 ≤ j := Nat.cast_pos.mp ((div_pos hH ha).trans hj)
  have hJ : H < j * a := (div_lt_iff₀ ha).mp hj
  obtain ⟨C, hC, hCmom⟩ := hMoment j hj₁
  let c := C * h₀ ^ (-(j : ℝ) * (2 * q)) * (2 : ℝ) ^ j
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc, fun n hn => ?_⟩
  let m := (n + 1) / 2
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have hn₂ : (n : ℝ) / 2 ≤ m := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show n ≤ m * 2 by dsimp only [m]; omega)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  let h := h₀ * (n : ℝ) ^ (-1 / 3 : ℝ)
  have hh : h ∈ Ioc 0 h₀ :=
    ⟨mul_pos hh₀ (Real.rpow_pos_of_pos hn₀ _), mul_le_of_le_one_right hh₀.le
      (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num))⟩
  calc
    _ ≤ (C * h ^ (-(j : ℝ) * (2 * q))) / (m : ℝ) ^ j :=
      invasion_markov_tail hj₁ hm (mul_nonneg hC.le (Real.rpow_nonneg hh.1.le _)) (hCmom h hh)
    _ ≤ (C * h ^ (-(j : ℝ) * (2 * q))) / ((n : ℝ) / 2) ^ j :=
      div_le_div_of_nonneg_left (mul_nonneg hC.le (Real.rpow_nonneg hh.1.le _))
        (pow_pos (half_pos hn₀) _) (pow_le_pow_left₀ (half_pos hn₀).le hn₂ _)
    _ = c * (n : ℝ) ^ (-(j : ℝ) * a) := by
      dsimp only [h, c]
      rw [Real.mul_rpow hh₀.le (Real.rpow_nonneg hn₀.le _), ← Real.rpow_mul hn₀.le, div_pow,
        div_div_eq_mul_div, mul_assoc C, mul_div_assoc, mul_right_comm (h₀ ^ _),
        mul_div_assoc, ← Real.rpow_natCast (n : ℝ) j, ← Real.rpow_sub hn₀]
      dsimp only [a]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith only [hJ])) hc.le

/-- [PROVED] The truncated kernel weight in the density estimate has first mass
bounded by the critical power sum times (v^{1-q}), uniformly in its centre. -/
theorem invasion_truncated_weight_mass {q v : ℝ} (hq : CriticalSummability q) (hv : 0 < v)
    (B : Finset (Site dd)) (y : Site dd) :
    (∑ z ∈ B, if v < tau pc (y - z) then tau pc (y - z) else 0) ≤
      v ^ (1 - q) * ∑' z, tau pc z ^ q := by
  have hf : HasSum (fun z => tau pc (y - z) ^ q) (∑' z, tau pc z ^ q) :=
    (Equiv.subLeft y).hasSum_iff.mpr hq.2.2.hasSum
  have hterm (z : Site dd) :
      (if v < tau pc (y - z) then tau pc (y - z) else 0) ≤ v ^ (1 - q) * tau pc (y - z) ^ q := by
    let b := tau pc (y - z)
    have hb : 0 ≤ b := tau_nonneg _ _
    change (if v < b then b else 0) ≤ v ^ (1 - q) * b ^ q
    by_cases h : v < b
    · have hb₀ := hv.trans h
      rw [ite_eq_left h]
      have hfactor := Real.rpow_le_rpow_of_nonpos hv h.le (sub_nonpos.mpr hq.1.le)
      calc
        b = b ^ (1 - q) * b ^ q := by rw [← Real.rpow_add hb₀, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hb _)
    · rw [ite_eq_right h]
      exact mul_nonneg (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg hb _)
  calc
    _ ≤ ∑ z ∈ B, v ^ (1 - q) * tau pc (y - z) ^ q := Finset.sum_le_sum fun z _ => hterm z
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← hf.tsum_eq]
      exact mul_le_mul_of_nonneg_left (hf.summable.sum_le_tsum B
        (fun z _ => Real.rpow_nonneg (tau_nonneg pc _) _)) (Real.rpow_nonneg hv.le _)

/-- The counting potential restricted to infinite-cluster sites of the prefix
whose critical kernel weight exceeds the cutoff `(h/n)^(1/q)`. -/
def truncatedPrefixPotential (q h : ℝ) (n : ℕ) (ω : WP2.Wgt dd) (y : Site dd) : ℝ :=
  let U := (prefixSites ω n).filter (· ∈ infiniteClusterSites ω (pc + h))
  ∑ z ∈ U, if (h / n) ^ (1 / q) < tau pc (y - z) then tau pc (y - z) else 0

private theorem invasion_cutoff_small {q h₀ : ℝ} (hq : CriticalSummability q)
    (hh₀ : 0 < h₀) (hh₁ : h₀ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((h₀ * (n : ℝ) ^ (-1 / 3 : ℝ)) / n) ^ (1 / q) ≤ 1 := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hq₀ := zero_lt_one.trans hq.1
  have hpow : 1 - 4 / (3 * q) ≤ 0 := by
    have h : 1 ≤ 4 / (3 * q) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hq.2.1])
    exact sub_nonpos.mpr h
  calc
    _ = h₀ ^ (1 / q) * (n : ℝ) ^ (1 - 4 / (3 * q)) := by
      rw [mul_div_assoc, show (n : ℝ) ^ (-1 / 3 : ℝ) / n = (n : ℝ) ^ (-4 / 3 : ℝ) by
        have h := Real.rpow_sub hn₀ (-1 / 3) 1
        rw [Real.rpow_one, show (-1 / 3 : ℝ) - 1 = -4 / 3 by norm_num] at h
        exact h.symm]
      rw [Real.mul_rpow hh₀.le (Real.rpow_nonneg hn₀.le _), ← Real.rpow_mul hn₀.le, mul_left_comm]
      have h := Real.rpow_add hn₀ 1 ((-4 / 3) * (1 / q))
      rw [Real.rpow_one, show 1 + (-4 / 3) * (1 / q) = 1 - 4 / (3 * q) by ring] at h
      rw [h]
    _ ≤ _ := (mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _)
      (Real.rpow_le_one hh₀.le hh₁ (one_div_nonneg.mpr hq₀.le))).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hn₁ hpow)

/-- [PROPOSITION] The uniform truncated-potential bound at the prefix
density scale `h = h₀ n^(-1/3)`. -/
def InvasionPrefixDensity (q : ℝ) : Prop :=
  ∀ h₀ : ℝ, 0 < h₀ → pc + h₀ ≤ 1 → ∀ H : ℝ, 0 < H →
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
        WP2.prob {ω | ∃ y, D * Real.log (2 * n) ^ 2 <
          truncatedPrefixPotential q (h₀ * (n : ℝ) ^ (-1 / 3 : ℝ)) n ω y} ≤ C * (n : ℝ) ^ (-H)

/-- [PROVED] A polynomial tail for the truncated prefix potential gives the
logarithmic capacity bound. The discarded part of the potential is at most one,
and the initial moment estimate supplies the required number of contact sites. -/
theorem invasion_capacity_tail_of_density {q : ℝ} (hq : CriticalSummability q)
    (hDensity : InvasionPrefixDensity q) :
    InvasionCapacityTail := by
  let μ := WP2.law dd
  let : IsProbabilityMeasure μ := by unfold μ WP2.law; infer_instance
  obtain ⟨h₀, hh₀, hpc, hEarly⟩ := invasion_early_tail hq
  intro H hH
  obtain ⟨C₁, hC₁, hEarly⟩ := hEarly H hH
  obtain ⟨C₂, D, hC₂, hD, hDen⟩ := hDensity h₀ hh₀ hpc H hH
  let L := D + (Real.log 2 ^ 2)⁻¹
  let c := (2 * L)⁻¹
  have hL : 0 < L := add_pos_of_pos_of_nonneg hD (inv_nonneg.mpr (sq_nonneg _))
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hL)
  refine ⟨C₁ + C₂, c, add_pos hC₁ hC₂, hc, fun n hn => ?_⟩
  let h := h₀ * (n : ℝ) ^ (-1 / 3 : ℝ)
  let E := {ω | ∃ y, D * Real.log (2 * n) ^ 2 < truncatedPrefixPotential q h n ω y}
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hcut := invasion_cutoff_small hq hh₀ (by linarith only [hpc, source_pc_pos]) hn
  let v := (h / n) ^ (1 / q)
  have hv : 0 ≤ v := Real.rpow_nonneg (div_nonneg (mul_nonneg hh₀.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (Nat.cast_nonneg _)) _
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hlogpos := hlog₂.trans_le hlog
  have hsub : {ω | tauCapacity (prefixSites ω n) < c * (n : ℝ) / Real.log (2 * n) ^ 2} ⊆
      entranceTail h ((n + 1) / 2) ∪ E := by
    intro ω hω
    by_contra hb
    have hb₁ : ω ∉ entranceTail h ((n + 1) / 2) := fun h => hb (Or.inl h)
    have hb₂ : ω ∉ E := fun h => hb (Or.inr h)
    let U := (prefixSites ω n).filter (· ∈ infiniteClusterSites ω (pc + h))
    have hU : U ⊆ prefixSites ω n := Finset.filter_subset _ _
    have hcard : (n : ℝ) / 2 ≤ U.card := by
      have h := invasion_prefix_infiniteCluster_card (by omega : (n + 1) / 2 ≤ n) hb₁
      change n + 1 - (n + 1) / 2 ≤ U.card at h
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show n ≤ U.card * 2 by omega)
    have hPot (y : Site dd) : (∑ z ∈ U, tau pc (y - z)) ≤ L * Real.log (2 * n) ^ 2 := calc
      _ ≤ ∑ z ∈ U, ((if v < tau pc (y - z) then tau pc (y - z) else 0) + v) := by
        refine Finset.sum_le_sum fun z _ => ?_
        split
        · exact le_add_of_nonneg_right hv
        · simpa only [zero_add] using le_of_not_gt (show ¬ v < tau pc (y - z) from by assumption)
      _ = truncatedPrefixPotential q h n ω y + (U.card : ℝ) * v := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, truncatedPrefixPotential, U, v]
      _ ≤ D * Real.log (2 * n) ^ 2 + 1 := by
        have hcard' : (U.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card hU).trans_eq (prefixSites_card ω n)
        exact add_le_add (le_of_not_gt (fun h => hb₂ ⟨y, h⟩))
          ((mul_le_mul_of_nonneg_right hcard' hv).trans hcut)
      _ ≤ _ := by
        dsimp only [L]
        rw [add_mul]
        apply add_le_add le_rfl
        rw [← div_eq_inv_mul, one_le_div (sq_pos_of_pos hlog₂)]
        exact pow_le_pow_left₀ hlog₂.le hlog _
    have hCap := invasion_capacity_of_counting_bound hU (mul_pos hL (sq_pos_of_pos hlogpos)) hPot
    have hlower : c * (n : ℝ) / Real.log (2 * n) ^ 2 ≤ tauCapacity (prefixSites ω n) := calc
      _ = ((n : ℝ) / 2) / (L * Real.log (2 * n) ^ 2) := by dsimp only [c]; field
      _ ≤ _ := (div_le_div_of_nonneg_right hcard (by positivity)).trans hCap
    exact hω.not_ge hlower
  calc
    _ ≤ μ.real (entranceTail h ((n + 1) / 2) ∪ E) := measureReal_mono hsub
    _ ≤ μ.real (entranceTail h ((n + 1) / 2)) + μ.real E := measureReal_union_le _ _
    _ ≤ _ := (add_le_add (hEarly n hn) (hDen n hn)).trans_eq (by ring)

private theorem log_sq_le_power {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → Real.log (2 * x) ^ 2 ≤ B * x ^ a := by
  let r := a / 2
  have hr : 0 < r := half_pos ha
  let B := ((2 : ℝ) ^ r / r) ^ 2
  refine ⟨B, sq_pos_of_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) r) hr), fun x hx => ?_⟩
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h2x : 0 < 2 * x := by positivity
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2x r)
  rw [Real.log_rpow h2x] at h
  have hbound : Real.log (2 * x) ≤ (2 * x) ^ r / r := (le_div_iff₀ hr).mpr (by linarith)
  calc
    _ ≤ ((2 * x) ^ r / r) ^ 2 := pow_le_pow_left₀ hlog hbound 2
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx₀.le, mul_div_right_comm,
        mul_pow, ← Real.rpow_natCast (x ^ r), ← Real.rpow_mul hx₀.le]
      simp [B, r]

private theorem invasionCapacityTail_power (hcap : InvasionCapacityTail) {A H : ℝ}
    (hA : A < 1) (hH : 0 < H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      WP2.prob {ω | tauCapacity (prefixSites ω n) < c * (n : ℝ) ^ A} ≤ C * (n : ℝ) ^ (-H) := by
  obtain ⟨C, c, hC, hc, h⟩ := hcap H hH
  obtain ⟨B, hB, hlog⟩ := log_sq_le_power (sub_pos.mpr hA)
  refine ⟨C, c / B, hC, div_pos hc hB, fun n hn => ?_⟩
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  have hpos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hle : (c / B) * (n : ℝ) ^ A ≤ c * (n : ℝ) / Real.log (2 * n) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
    calc
      _ ≤ c / B * (n : ℝ) ^ A * (B * (n : ℝ) ^ (1 - A)) :=
        mul_le_mul_of_nonneg_left (hlog n hx) (by positivity)
      _ = c * ((n : ℝ) ^ A * (n : ℝ) ^ (1 - A)) := by field
      _ = _ := by rw [← Real.rpow_add hx₀, add_sub_cancel, Real.rpow_one]
  exact (measureReal_mono (μ := WP2.law dd) (fun _ hw => hw.trans_le hle)
    (by unfold WP2.law; exact measure_ne_top _ _)).trans (h n hn)

/-- [PROVED] The logarithmic capacity bound and the finite-source transfer make every
exponent strictly above two admissible. -/
theorem invasion_moments_of_capacity {q t : ℝ} (hq : CriticalSummability q)
    (hcap : InvasionCapacityTail) (ht : 2 < t) : AdmissibleMomentExponent t := by
  let A := 2 / t
  let κ := 2 - q
  have ht₀ := (by norm_num : (0 : ℝ) < 2).trans ht
  have hA : 0 < A := div_pos (by norm_num) ht₀
  have hA₁ : A < 1 := (div_lt_one ht₀).mpr ht
  have hκ : 1 / 2 < κ := by dsimp [κ]; linarith only [hq.2.1]
  have hκ₀ : 0 < κ := by linarith
  have hAt : t * A = 2 := by dsimp [A]; field
  obtain ⟨C, c, h₀, hC, hc, hh₀, hpc, htail⟩ := finiteSource_transfer hq
  refine ⟨h₀, hh₀, hpc, fun j hj => ?_⟩
  obtain ⟨D, b, hD, hb, hbad⟩ := invasionCapacityTail_power hcap hA₁ (H := (j : ℝ) + 1) (by positivity)
  obtain ⟨K₁, hK₁, hsum₁⟩ := stretched_tail_partial_sum hA (mul_pos hc hb) hj
  obtain ⟨K₂, hK₂, hsum₂⟩ := stretched_tail_partial_sum (mul_pos hA hκ₀)
    (mul_pos hc (Real.rpow_pos_of_pos hb κ)) hj
  have hpowSum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
    have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    simpa only [Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  let P := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ)
  have hP : 0 ≤ P := tsum_nonneg fun n => Real.rpow_nonneg (by positivity) _
  let K := C * (K₁ + K₂) + D * j * P
  refine ⟨K, by dsimp only [K]; positivity, fun h hh => ?_⟩
  have hh₁ : h ≤ 1 := hh.2.trans (by linarith only [hpc, source_pc_pos])
  let s := h ^ t
  have hs : 0 < s := Real.rpow_pos_of_pos hh.1 t
  have hsj : (s ^ j)⁻¹ = h ^ (-(j : ℝ) * t) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.1.le, ← Real.rpow_neg hh.1.le]
    congr 1
    ring
  have hsj₁ : s ^ j ≤ 1 := pow_le_one₀ hs.le (Real.rpow_le_one hh.1.le hh₁ ht₀.le)
  let f₁ (n : ℕ) := Real.exp (-((c * b) * (s * ((n : ℝ) + 1)) ^ A))
  let f₂ (n : ℕ) := Real.exp (-((c * b ^ κ) * (s * ((n : ℝ) + 1)) ^ (A * κ)))
  have hprob (n : ℕ) : WP2.prob (entranceTail h (n + 1)) ≤ C * (f₁ n + f₂ n) +
        D * ((n : ℝ) + 1) ^ (-((j : ℝ) + 1)) := by
    let x := (n : ℝ) + 1
    have hx : 0 < x := by dsimp only [x]; positivity
    let M := b * x ^ A
    have hM : 0 < M := mul_pos hb (Real.rpow_pos_of_pos hx A)
    have hfirst : c * (h ^ 2 * M) = (c * b) * (s * x) ^ A := by
      rw [Real.mul_rpow hs.le hx.le]
      dsimp only [s, M]
      rw [← Real.rpow_mul hh.1.le, hAt, Real.rpow_two]
      ring
    have hsecond : (c * b ^ κ) * (s * x) ^ (A * κ) ≤ c * (h * M ^ κ) := by
      rw [Real.mul_rpow hs.le hx.le]
      dsimp only [s, M]
      rw [← Real.rpow_mul hh.1.le, ← mul_assoc t A κ, hAt, Real.mul_rpow hb.le
        (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      have hpow := Real.rpow_le_rpow_of_exponent_ge hh.1 hh₁ (show 1 ≤ 2 * κ by linarith)
      rw [Real.rpow_one] at hpow
      calc
        _ = c * (h ^ (2 * κ) * (b ^ κ * x ^ (A * κ))) := by ring
        _ ≤ _ := by gcongr
    have htail' := htail h hh (n + 1) (by omega) M hM
    have hbad' := hbad (n + 1) (by omega)
    simp only [Nat.cast_succ] at hbad'
    refine htail'.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hC.le) hbad')
    rcases le_total (h ^ 2 * M) (h * M ^ κ) with hl | hl
    · rw [min_eq_left hl, neg_mul, hfirst]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right hl, neg_mul]
      exact (Real.exp_le_exp.mpr (neg_le_neg hsecond)).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  have hpoly (n : ℕ) :
      momentIncrement j n * (D * ((n : ℝ) + 1) ^ (-((j : ℝ) + 1))) ≤ D * j * ((n : ℝ) + 1) ^ (-2 : ℝ) := by
    have hx : 0 < (n : ℝ) + 1 := by positivity
    calc
      _ ≤ ((j : ℝ) * ((n : ℝ) + 1) ^ (j - 1)) * (D * ((n : ℝ) + 1) ^ (-((j : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right (momentIncrement_le j n) (by positivity)
      _ = D * j * (((n : ℝ) + 1) ^ ((j : ℝ) - 1) * ((n : ℝ) + 1) ^ (-((j : ℝ) + 1))) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hj, Nat.cast_one]
        ring
      _ = _ := by rw [← Real.rpow_add hx]; ring_nf
  let g (n : ℕ) := C * (momentIncrement j n * f₁ n + momentIncrement j n * f₂ n) +
    D * j * ((n : ℝ) + 1) ^ (-2 : ℝ)
  have hg (n : ℕ) : 0 ≤ g n := add_nonneg (mul_nonneg hC.le (add_nonneg
    (mul_nonneg (momentIncrement_nonneg j n) (Real.exp_nonneg _))
    (mul_nonneg (momentIncrement_nonneg j n) (Real.exp_nonneg _)))) (by positivity)
  have hterm (n : ℕ) : ENNReal.ofReal (momentIncrement j n) * WP2.law dd (entranceTail h (n + 1)) ≤
      ENNReal.ofReal (g n) := by
    have hfinite : WP2.law dd (entranceTail h (n + 1)) ≠ ∞ := by
      unfold WP2.law
      exact measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfinite, ← ENNReal.ofReal_mul (momentIncrement_nonneg j n)]
    apply ENNReal.ofReal_le_ofReal
    change momentIncrement j n * WP2.prob (entranceTail h (n + 1)) ≤ _
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprob n) (momentIncrement_nonneg j n)
      _ ≤ g n := by
        dsimp only [g]
        convert add_le_add_left (hpoly n) (C * (momentIncrement j n * f₁ n + momentIncrement j n * f₂ n))
          using 1 <;> ring
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  change ∑ n ∈ Finset.range N, _ ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (g n) := Finset.sum_le_sum fun n _ => hterm n
    _ = ENNReal.ofReal (∑ n ∈ Finset.range N, g n) := (ENNReal.ofReal_sum_of_nonneg fun n _ => hg n).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← hsj]
      dsimp only [g, K]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hsumP := hpowSum.sum_le_tsum (Finset.range N) fun n _ => Real.rpow_nonneg (by positivity) _
      calc
        _ ≤ C * (K₁ / s ^ j + K₂ / s ^ j) + D * j * P := add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add (hsum₁ s hs N) (hsum₂ s hs N)) hC.le)
          (mul_le_mul_of_nonneg_left hsumP (by positivity))
        _ ≤ _ := by
          rw [← add_div, ← mul_div_assoc, div_eq_mul_inv, add_mul]
          exact add_le_add le_rfl (le_mul_of_one_le_right
            (mul_nonneg (mul_nonneg hD.le (Nat.cast_nonneg j)) hP)
            ((one_le_inv₀ (pow_pos hs j)).mpr hsj₁))

end ImprovedMoments

section Entrance

private theorem encard_lt_of_mass {f : Site dd → ℝ} {a C : ℝ} {m : ℕ}
    (hm : 1 ≤ m)
    (hf : ∀ S : Finset (Site dd), S.Nonempty → (∑ x ∈ S, f x) ≤ C * (S.card : ℝ) ^ a) :
    {x | C * (m : ℝ) ^ (a - 1) < f x}.encard < m := by
  by_contra! h
  obtain ⟨T, hT, hcard⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.encard_lt_top_iff.mp (hcard ▸ ENat.natCast_lt_top m)
  let S := hfin.toFinset
  have hScard : S.card = m := by exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hcard
  have hS : S.Nonempty := Finset.card_pos.mp (hScard ▸ hm)
  have hlt : ∑ x ∈ S, C * (m : ℝ) ^ (a - 1) < ∑ x ∈ S, f x :=
    Finset.sum_lt_sum_of_nonempty hS fun x hx => hT (hfin.mem_toFinset.mp hx)
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [Finset.sum_const, nsmul_eq_mul, hScard] at hlt
  have heq : (m : ℝ) * (C * (m : ℝ) ^ (a - 1)) = C * (m : ℝ) ^ a := by
    rw [mul_left_comm]
    have h := Real.rpow_add hm₀ (1 : ℝ) (a - 1)
    rw [Real.rpow_one, show 1 + (a - 1) = a by ring] at h
    rw [h]
  exact (not_lt_of_ge (by simpa only [hScard] using hf S hS)) (heq ▸ hlt)

private theorem sum_le_of_rank {f : Site dd → ℝ} {bound : ℕ → ℝ}
    (hrank : ∀ n : ℕ, 1 ≤ n → {x | bound n < f x}.encard < n)
    {term : Site dd → ℝ} {majorant : ℕ → ℝ} (T : Finset (Site dd))
    (hterm : ∀ x n, x ∈ T → f x ≤ bound (n + 1) → term x ≤ majorant n) :
    ∑ x ∈ T, term x ≤ ∑ n ∈ Finset.range T.card, majorant n := by
  let l := T.toList.mergeSort (fun x y => decide (f y ≤ f x))
  have hperm : l.Perm T.toList := List.mergeSort_perm _ _
  have hnd : l.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList T)
  have hlen : l.length = T.card := hperm.length_eq.trans T.length_toList
  have hmem (x : Site dd) : x ∈ l ↔ x ∈ T := hperm.mem_iff.trans Finset.mem_toList
  have hsorted : l.Pairwise (fun x y => f y ≤ f x) := by
    have h := List.pairwise_mergeSort (le := fun x y : Site dd => decide (f y ≤ f x))
      (by simp only [decide_eq_true_eq]; exact fun a b c hab hbc => hbc.trans hab)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun a b => le_total (f b) (f a))
      T.toList
    simpa only [decide_eq_true_eq] using h
  let e : Fin l.length ↪ Site dd := ⟨l.get, hnd.injective_get⟩
  have hT : Finset.univ.map e = T := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.coeFn_mk,
      ← hmem, List.mem_iff_get]
  have hget (i : Fin l.length) : f (e i) ≤ bound (i.val + 1) := by
    by_contra! hi
    let e' : Fin (i.val + 1) ↪ Site dd := (Fin.castLEEmb i.isLt).trans e
    let S := Finset.univ.map e'
    have hS : (S : Set (Site dd)) ⊆ {x | bound (i.val + 1) < f x} := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      change bound (i.val + 1) < f (l.get (Fin.castLE i.isLt j))
      by_cases hj : j.val = i.val
      · have : Fin.castLE i.isLt j = i := Fin.ext hj
        simpa only [e, Function.Embedding.coeFn_mk, this] using hi
      · exact hi.trans_le ((List.pairwise_iff_get.mp hsorted) _ _ (by
          change j.val < i.val
          omega))
    have hcard := Set.encard_le_encard hS
    have hcard' : ((i.val + 1 : ℕ) : ℕ∞) ≤ {x | bound (i.val + 1) < f x}.encard := by
      simpa only [S, Set.encard_coe_eq_coe_finsetCard, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        using hcard
    exact (not_lt_of_ge hcard') (hrank (i.val + 1) (by omega))
  rw [← hlen, ← hT, Finset.sum_map]
  calc
    _ ≤ ∑ i : Fin l.length, majorant i.val :=
      Finset.sum_le_sum fun i _ => hterm _ _ ((hmem _).mp (List.get_mem l i)) (hget i)
    _ = _ := Fin.sum_univ_eq_sum_range majorant _

private theorem invasionRank_of_mass {f : Site dd → ℝ} {a v : ℝ}
    (hf : MassBound f a) (hv : v ≤ 1 - a) : RearrangementBound f v := by
  obtain ⟨C, hC, hmass⟩ := hf
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : C * (n : ℝ) ^ (a - 1) ≤ C * (n : ℝ) ^ (-v) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) hC.le
  exact (Set.encard_le_encard (fun _ hx => hle.trans_lt hx)).trans_lt (encard_lt_of_mass hn hmass)

/-- [PROVED] A rank exponent strictly above one half implies square summability. -/
theorem invasion_square_of_rank {f : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x)
    {v : ℝ} (hv : 1 / 2 < v) (hrank : RearrangementBound f v) :
    Summable fun x => f x ^ 2 := by
  obtain ⟨C, hC, h⟩ := hrank
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-v * 2)) := by
    have hs := Real.summable_nat_rpow.mpr (show -v * 2 < -1 by linarith)
    simpa only [Function.comp_def, Nat.cast_succ] using hs.comp_injective Nat.succ_injective
  let d (n : ℕ) := C ^ 2 * ((n : ℝ) + 1) ^ (-v * 2)
  have hd (n : ℕ) : 0 ≤ d n := by dsimp only [d]; positivity
  apply summable_of_sum_le (fun x => sq_nonneg (f x)) (c := ∑' n, d n)
  intro T
  refine (sum_le_of_rank h T (term := fun x => f x ^ 2) (majorant := d) ?_).trans
    ((hs.mul_left (C ^ 2)).sum_le_tsum _ (fun n _ => hd n))
  intro x n _ hle
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  refine (pow_le_pow_left₀ (hf x) hle 2).trans_eq ?_
  simp only [d, Nat.cast_succ, mul_pow, ← Real.rpow_two (((n : ℝ) + 1) ^ (-v)), ← Real.rpow_mul hn]

private theorem shifted_power_sum {b : ℝ} (hb : b < -1) {m : ℕ} (hm : 1 ≤ m) :
    (∑' n : ℕ, ((m : ℝ) + (n : ℝ) + 1) ^ b) ≤ (m : ℝ) ^ (b + 1) / (-(b + 1)) := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hanti : AntitoneOn (fun x : ℝ => x ^ b) (Ici (m : ℝ)) :=
    fun _ hx _ _ hle => Real.rpow_le_rpow_of_nonpos (hm₀.trans_le hx) hle (by linarith)
  have hsum := hanti.tsum_comp_add_le_integral m (integrableOn_Ioi_rpow_of_lt hb hm₀)
    (fun x hx => Real.rpow_nonneg (hm₀.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt hb hm₀] at hsum
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm, neg_div, div_neg] using hsum

private theorem low_rank_norm {f : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) {u r C : ℝ}
    (hu : 0 < u) (hr : 0 < r) (hur : 1 < u * r) (hC : 0 < C)
    (hrank : ∀ n : ℕ, 1 ≤ n → {x | C * (n : ℝ) ^ (-u) < f x}.encard < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 1 ≤ m →
      let low (x : Site dd) := if f x ≤ C * (m : ℝ) ^ (-u) then f x else 0
      (Summable fun x => low x ^ r) ∧ sourceLqNorm low r ≤ B * (m : ℝ) ^ (1 / r - u) := by
  let D := (C * (2 : ℝ) ^ u) ^ r
  let B := (D / (u * r - 1)) ^ (1 / r)
  have hD : 0 < D := Real.rpow_pos_of_pos (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) u)) r
  refine ⟨B, Real.rpow_pos_of_pos (div_pos hD (sub_pos.mpr hur)) _, fun m hm => ?_⟩
  dsimp only
  let low (x : Site dd) := if f x ≤ C * (m : ℝ) ^ (-u) then f x else 0
  change (Summable fun x => low x ^ r) ∧ sourceLqNorm low r ≤ B * (m : ℝ) ^ (1 / r - u)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlow (x : Site dd) : 0 ≤ low x := by dsimp only [low]; split <;> simp [hf]
  have hb : -u * r < -1 := by linarith only [hur]
  let d (n : ℕ) := ((m : ℝ) + (n : ℝ) + 1) ^ (-u * r)
  have hd (n : ℕ) : 0 ≤ d n := by dsimp only [d]; positivity
  have hs : Summable d := by
    have hs := (Real.summable_nat_rpow.mpr hb).comp_injective
      (i := fun n : ℕ => m + n + 1) (by intro i j h; dsimp at h; omega)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, d] using hs
  have hterm (x : Site dd) (n : ℕ) (hle : f x ≤ C * ((n + 1 : ℕ) : ℝ) ^ (-u)) :
      low x ^ r ≤ D * d n := by
    let z := (m : ℝ) + (n : ℝ) + 1
    have hz : 0 < z := by dsimp only [z]; positivity
    have hbound : low x ≤ C * (z / 2) ^ (-u) := by
      by_cases hl : f x ≤ C * (m : ℝ) ^ (-u)
      · rw [show low x = f x from ite_eq_left hl]
        rcases le_total (z / 2) (m : ℝ) with h | h
        · exact hl.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (half_pos hz) h (neg_nonpos.mpr hu.le)) hC.le)
        · have hs : z / 2 ≤ ((n + 1 : ℕ) : ℝ) := by
            push_cast
            dsimp only [z] at h ⊢
            linarith
          exact hle.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (half_pos hz) hs (neg_nonpos.mpr hu.le)) hC.le)
      · rw [show low x = 0 from ite_eq_right hl]
        positivity
    refine (Real.rpow_le_rpow (hlow x) hbound hr.le).trans_eq ?_
    rw [Real.div_rpow hz.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      neg_neg, show C * (z ^ (-u) * (2 : ℝ) ^ u) = (C * (2 : ℝ) ^ u) * z ^ (-u) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hz.le _),
      ← Real.rpow_mul hz.le]
  have hsum (T : Finset (Site dd)) : ∑ x ∈ T, low x ^ r ≤ D * (m : ℝ) ^ (-u * r + 1) / (u * r - 1) := by
    refine (sum_le_of_rank hrank T (fun x n _ => hterm x n)).trans ?_
    calc
      _ ≤ D * ∑' n, d n := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun n _ => hd n)) hD.le
      _ ≤ _ := by
        rw [mul_div_assoc, show u * r - 1 = -(-u * r + 1) by ring]
        exact mul_le_mul_of_nonneg_left (shifted_power_sum hb hm) hD.le
  have hnonneg (x : Site dd) : 0 ≤ low x ^ r := Real.rpow_nonneg (hlow x) _
  refine ⟨summable_of_sum_le hnonneg hsum, ?_⟩
  have ht : ∑' x, low x ^ r ≤ D * (m : ℝ) ^ (-u * r + 1) / (u * r - 1) :=
    tsum_le_of_sum_le' (by positivity) hsum
  unfold sourceLqNorm
  refine (Real.rpow_le_rpow (tsum_nonneg hnonneg) ht (one_div_nonneg.mpr hr.le)).trans_eq ?_
  rw [mul_div_right_comm, Real.mul_rpow (by positivity) (Real.rpow_nonneg hm₀.le _),
    ← Real.rpow_mul hm₀.le, show (-u * r + 1) * (1 / r) = 1 / r - u by field]

private theorem massBound_conv_entrance {q u : ℝ} (hq : CriticalSummability q)
    (hu : 1 - 1 / q < u) (hu₁ : u ≤ 1) {a g : Site dd → ℝ}
    (ha : ∀ x, 0 ≤ a x) (hMass : MassBound a (1 - u)) (hg : ∀ x, g x ≤ conv (tau pc) a x) :
    MassBound g (1 - u + (1 - 1 / q)) := by
  let r := q.conjExponent
  let L := sourceLqNorm (tau pc) q
  have hL : 0 < L := sourceLqNorm_pos critical_sourceKernel hq.2.2
  have hqr : q.HolderConjugate r := Real.HolderConjugate.conjExponent hq.1
  have hlam : 1 - 1 / q = 1 / r := by simpa only [one_div] using hqr.one_sub_inv
  have hr := hqr.symm.pos
  rw [hlam] at hu ⊢
  have hur : 1 < u * r := (div_lt_iff₀ hr).mp hu
  have hu₀ := (one_div_pos.mpr hr).trans hu
  obtain ⟨C, hC, hCmass⟩ := hMass
  have hrank (n : ℕ) (hn : 1 ≤ n) : {x | C * (n : ℝ) ^ (-u) < a x}.encard < n := by
    simpa only [sub_sub_cancel_left] using encard_lt_of_mass hn hCmass
  obtain ⟨B, hB, hBnorm⟩ := low_rank_norm ha hu₀ hr hur hC hrank
  refine ⟨L * (C + B), by positivity, fun S hS => ?_⟩
  let m := S.card
  have hm := hS.card_pos
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let Y := {x | C * (m : ℝ) ^ (-u) < a x}
  have hY := hrank m hm
  have hYfin : Y.Finite := Set.encard_lt_top_iff.mp (hY.trans (ENat.natCast_lt_top m))
  let T := hYfin.toFinset
  have hT : T.card ≤ m := by
    have h := hY.le
    rw [hYfin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  let high := (T : Set (Site dd)).indicator a
  let low (x : Site dd) := if a x ≤ C * (m : ℝ) ^ (-u) then a x else 0
  have hlow (x : Site dd) : 0 ≤ low x := by dsimp only [low]; split <;> simp [ha]
  have hsplit (x : Site dd) : a x = high x + low x := by
    by_cases h : a x ≤ C * (m : ℝ) ^ (-u)
    · have hnot : x ∉ (T : Set (Site dd)) := fun hx => (hYfin.mem_toFinset.mp hx).not_ge h
      change a x = (T : Set (Site dd)).indicator a x + (if a x ≤ C * (m : ℝ) ^ (-u) then a x else 0)
      rw [Set.indicator_of_notMem hnot, ite_eq_left h, zero_add]
    · have hin : x ∈ (T : Set (Site dd)) := hYfin.mem_toFinset.mpr (lt_of_not_ge h)
      change a x = (T : Set (Site dd)).indicator a x + (if a x ≤ C * (m : ℝ) ^ (-u) then a x else 0)
      rw [Set.indicator_of_mem hin, ite_eq_right h, add_zero]
  obtain ⟨hsLow, hnLow⟩ := hBnorm m hm
  have hhighMass : ∑ z ∈ T, a z ≤ C * (m : ℝ) ^ (1 - u) := by
    by_cases ht : T.Nonempty
    · exact (hCmass T ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hT) (sub_nonneg.mpr hu₁)) hC.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
      exact mul_nonneg hC.le (Real.rpow_nonneg hm₀.le _)
  have hLow (x : Site dd) : (Summable fun z => tau pc (x - z) * low z) ∧
      (∑' z, tau pc (x - z) * low z) ≤ L * (B * (m : ℝ) ^ (1 / r - u)) := by
    have hs : HasSum (fun z => tau pc (x - z) ^ q) (∑' z, tau pc z ^ q) :=
      (Equiv.subLeft x).hasSum_iff.mpr hq.2.2.hasSum
    obtain ⟨hsum, h⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hqr
      (fun z => tau_nonneg pc (x - z)) hlow hs.summable hsLow
    rw [hs.tsum_eq] at h
    exact ⟨hsum, h.trans (mul_le_mul_of_nonneg_left hnLow hL.le)⟩
  have hpoint (x : Site dd) : g x ≤ (∑ z ∈ T, tau pc (x - z) * a z) +
      L * (B * (m : ℝ) ^ (1 / r - u)) := by
    have hH (z : Site dd) : tau pc (x - z) * high z =
        (T : Set (Site dd)).indicator (fun z => tau pc (x - z) * a z) z := by
      dsimp only [high]
      rw [Set.indicator_mul_right]
    have hfinite : HasSum ((T : Set (Site dd)).indicator (fun z => tau pc (x - z) * a z))
        (∑ z ∈ T, tau pc (x - z) * a z) := by
      rw [sum_eq_tsum_indicator]
      exact (summable_of_ne_finset_zero (s := T)
        (fun _ hz => Set.indicator_of_notMem hz _)).hasSum
    have hsum : HasSum (fun z => tau pc (x - z) * a z)
        ((∑ z ∈ T, tau pc (x - z) * a z) + ∑' z, tau pc (x - z) * low z) := by
      convert hfinite.add (hLow x).1.hasSum using 1
      funext z
      rw [hsplit z, mul_add, hH]
    exact (hg x).trans (hsum.tsum_eq.le.trans (add_le_add le_rfl (hLow x).2))
  have hcount (z : Site dd) : ∑ x ∈ S, tau pc (x - z) ≤ L * (m : ℝ) ^ (1 / r) := by
    have hsym (x : Site dd) : tau pc (z - x) = tau pc (x - z) := by
      rw [show z - x = -(x - z) by abel, tau_even]
    simpa only [hlam, m, hsym] using counting_potential_le (tau_nonneg pc) hq.1 hq.2.2 S z
  calc
    _ ≤ ∑ x ∈ S, ((∑ z ∈ T, tau pc (x - z) * a z) + L * (B * (m : ℝ) ^ (1 / r - u))) :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = (∑ z ∈ T, (∑ x ∈ S, tau pc (x - z)) * a z) +
        (m : ℝ) * (L * (B * (m : ℝ) ^ (1 / r - u))) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.sum_mul, m]
    _ ≤ (L * (m : ℝ) ^ (1 / r)) * (C * (m : ℝ) ^ (1 - u)) +
        (m : ℝ) * (L * (B * (m : ℝ) ^ (1 / r - u))) := by
      apply add_le_add _ le_rfl
      calc
        _ ≤ ∑ z ∈ T, (L * (m : ℝ) ^ (1 / r)) * a z :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hcount z) (ha z)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hhighMass (mul_nonneg hL.le (Real.rpow_nonneg hm₀.le _))
    _ = _ := by
      change _ = L * (C + B) * (m : ℝ) ^ (1 - u + 1 / r)
      rw [show (m : ℝ) ^ (1 - u + 1 / r) =
        (m : ℝ) ^ (1 / r) * (m : ℝ) ^ (1 - u) by rw [add_comm, Real.rpow_add hm₀]]
      rw [show (m : ℝ) * (L * (B * (m : ℝ) ^ (1 / r - u))) =
        L * B * ((m : ℝ) ^ (1 / r) * (m : ℝ) ^ (1 - u)) by
          rw [mul_left_comm, mul_left_comm (m : ℝ) B, ← mul_assoc L B, ← Real.rpow_add hm₀]
          congr 1
          have h := Real.rpow_add hm₀ (1 : ℝ) (1 / r - u)
          rw [Real.rpow_one, show 1 + (1 / r - u) = 1 / r + (1 - u) by ring] at h
          exact h.symm]
      ring

/-- The two probabilistic entrance estimates from [9], Section 4. The convolution
controls visits from fresh critical clusters. The finite-set estimate splits selected
labels at `pc + h`. -/
def InvasionEntranceEstimates (t : ℝ) : Prop :=
  (∀ x, WP2.g dd x ≤ conv (tau pc) entranceProbability x) ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ S : Finset (Site dd), S.Nonempty →
      (∑ z ∈ S, entranceProbability z) ≤ C * h ^ (1 - t) + C * h * ∑ z ∈ neighbourhood S, WP2.g dd z

private theorem neighbourhood_card_le (S : Finset (Site dd)) :
    (neighbourhood S).card ≤ (2 * dd + 1) * S.card := by
  have hcard (x : Site dd) :
      (Finset.univ.biUnion (fun i : Fin dd => {x + basisSite i, x - basisSite i})).card ≤ 2 * dd := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : Fin dd, 2 := Finset.sum_le_sum fun i _ =>
        (Finset.card_insert_le _ _).trans (by simp)
      _ = _ := by simp [Nat.mul_comm]
  unfold neighbourhood
  refine (Finset.card_union_le ..).trans ?_
  refine (add_le_add le_rfl (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun x _ => hcard x)))).trans ?_
  simp [Nat.add_mul, Nat.mul_comm, Nat.add_comm]

private theorem massBound_entrance_step {t v : ℝ} (ht : 1 < t) (hv₁ : v < 1)
    (he : InvasionEntranceEstimates t) (hg : MassBound (WP2.g dd) (1 - v)) :
    MassBound entranceProbability (1 - (1 / t + (1 - 1 / t) * v)) := by
  obtain ⟨C, h₀, hC, h₀pos, h⟩ := he.2
  obtain ⟨D, hD, hMass⟩ := hg
  let a := 1 - v
  let b := 1 - (1 / t + (1 - 1 / t) * v)
  let d : ℝ := 2 * dd + 1
  have ha : 0 < a := sub_pos.mpr hv₁
  have ht₀ := zero_lt_one.trans ht
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨C * h₀ ^ (1 - t) + C * h₀ * (D * d ^ a), by positivity, fun S hS => ?_⟩
  let m := (S.card : ℝ)
  let hS₀ := h₀ * m ^ (-a / t)
  have hm₀ : 0 < m := Nat.cast_pos.mpr hS.card_pos
  have hm₁ : 1 ≤ m := Nat.one_le_cast.mpr hS.card_pos
  have hsmall : hS₀ ∈ Ioc 0 h₀ :=
    ⟨mul_pos h₀pos (Real.rpow_pos_of_pos hm₀ _), mul_le_of_le_one_right h₀pos.le
      (Real.rpow_le_one_of_one_le_of_nonpos hm₁ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) ht₀.le))⟩
  have hS' : (neighbourhood S).Nonempty := hS.mono Finset.subset_union_left
  have hcard : ((neighbourhood S).card : ℝ) ≤ d * m := by
    dsimp only [d, m]
    exact_mod_cast neighbourhood_card_le S
  have hMass' : ∑ z ∈ neighbourhood S, WP2.g dd z ≤ D * d ^ a * m ^ a := calc
    _ ≤ D * ((neighbourhood S).card : ℝ) ^ a := hMass _ hS'
    _ ≤ D * (d * m) ^ a := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hcard ha.le) hD.le
    _ = _ := by rw [Real.mul_rpow hd.le hm₀.le, mul_assoc]
  calc
    _ ≤ C * hS₀ ^ (1 - t) + C * hS₀ * ∑ z ∈ neighbourhood S, WP2.g dd z := h hS₀ hsmall S hS
    _ ≤ C * hS₀ ^ (1 - t) + C * hS₀ * (D * d ^ a * m ^ a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hMass' (mul_nonneg hC.le hsmall.1.le))
    _ = (C * h₀ ^ (1 - t) + C * h₀ * (D * d ^ a)) * m ^ b := by
      have hfirst : -a / t * (1 - t) = b := by dsimp [a, b]; field
      have hsecond : -a / t + a = b := by dsimp [a, b]; field
      dsimp only [hS₀]
      rw [Real.mul_rpow h₀pos.le (Real.rpow_nonneg hm₀.le _), ← Real.rpow_mul hm₀.le, hfirst]
      rw [show C * (h₀ * m ^ (-a / t)) * (D * d ^ a * m ^ a) =
        C * h₀ * (D * d ^ a) * (m ^ (-a / t) * m ^ a) by ring, ← Real.rpow_add hm₀, hsecond]
      ring

private theorem entranceExponent_geom {t lam : ℝ} (ht : t ≠ 0) (n : ℕ) :
    entranceExponent t lam n = (1 - t * lam) * (1 - (1 - 1 / t) ^ n) := by
  induction n with
  | zero => simp [entranceExponent]
  | succ n ih =>
    rw [entranceExponent, ih, pow_succ]
    field

/-- [PROVED] The entrance exponents increase to the stated fixed point. -/
theorem invasion_entranceExponent_limit {t lam : ℝ} (ht : 1 < t) (hlam : lam < 1 / t) :
    StrictMono (entranceExponent t lam) ∧
      Tendsto (entranceExponent t lam) atTop (𝓝 (1 - t * lam)) := by
  have ht₀ := zero_lt_one.trans ht
  have hstep : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht₀).mpr ht)
  have hstep₁ : 1 - 1 / t < 1 := sub_lt_self _ (one_div_pos.mpr ht₀)
  have hlim : 0 < 1 - t * lam := by
    have h := (lt_div_iff₀ ht₀).mp hlam
    rwa [mul_comm, ← sub_pos] at h
  refine ⟨strictMono_nat_of_lt_succ (fun n => ?_), ?_⟩
  · simp only [entranceExponent_geom ht₀.ne']
    apply mul_lt_mul_of_pos_left _ hlim
    rw [pow_succ]
    exact sub_lt_sub_left (mul_lt_of_lt_one_right (pow_pos hstep _) hstep₁) _
  · simp only [funext (entranceExponent_geom (lam := lam) ht₀.ne')]
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hstep.le hstep₁)
    simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := 1 - t * lam)).mul h

/-- [PROVED] The finite-set entrance estimates yield the exact recursion at
`λ = 1 - 1/q` and every rank exponent below its limit. -/
theorem invasion_rank_of_entrance {q t : ℝ} (hq : CriticalSummability q) (ht : 1 < t)
    (hlam : 1 - 1 / q < 1 / t) (he : InvasionEntranceEstimates t) :
    let lam := 1 - 1 / q
    (∀ n, MassBound (WP2.g dd) (1 - entranceExponent t lam n)) ∧
      ∀ v, v < 1 - t * lam → RearrangementBound (WP2.g dd) v := by
  let lam := 1 - 1 / q
  have hq₀ := zero_lt_one.trans hq.1
  have ht₀ := zero_lt_one.trans ht
  have hlam₀ : 0 < lam := sub_pos.mpr ((div_lt_one hq₀).mpr hq.1)
  have hprod := (lt_div_iff₀ ht₀).mp hlam
  have hlim : 0 < 1 - t * lam := by dsimp only [lam]; linarith only [mul_comm t lam, hprod]
  have hstep : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht₀).mpr ht)
  have hstep₁ : 1 - 1 / t < 1 := sub_lt_self _ (one_div_pos.mpr ht₀)
  have hRange (n : ℕ) : 0 ≤ entranceExponent t lam n ∧ entranceExponent t lam n < 1 := by
    rw [entranceExponent_geom ht₀.ne']
    have hsub : 0 ≤ 1 - (1 - 1 / t) ^ n := sub_nonneg.mpr (pow_le_one₀ hstep.le hstep₁.le)
    refine ⟨mul_nonneg hlim.le hsub, (mul_le_of_le_one_right hlim.le ?_).trans_lt ?_⟩
    · exact sub_le_self _ (pow_nonneg hstep.le _)
    · exact sub_lt_self _ (mul_pos ht₀ hlam₀)
  let : IsProbabilityMeasure (WP2.law dd) := by unfold WP2.law; infer_instance
  have hMass (n : ℕ) : MassBound (WP2.g dd) (1 - entranceExponent t lam n) := by
    induction n with
    | zero =>
      refine ⟨1, zero_lt_one, fun S _ => ?_⟩
      have hone (x : Site dd) : WP2.g dd x ≤ 1 := measureReal_le_one
      calc
        _ ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x _ => hone x
        _ = _ := by simp [entranceExponent]
    | succ n ih =>
      let v := entranceExponent t lam n
      let u := 1 / t + (1 - 1 / t) * v
      have hv := hRange n
      have hlow : 1 - 1 / q < u := hlam.trans_le
        (le_add_of_nonneg_right (mul_nonneg hstep.le hv.1))
      have hhi : u ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hv.2.le hstep.le
        dsimp only [u]
        linarith
      have h := massBound_conv_entrance hq hlow hhi (fun _ => measureReal_nonneg)
        (massBound_entrance_step ht hv.2 he ih) he.1
      have heq : 1 - u + (1 - 1 / q) = 1 - entranceExponent t lam (n + 1) := by
        rw [entranceExponent]
        dsimp only [u, v, lam]
        ring
      exact heq ▸ h
  refine ⟨hMass, fun v hv => ?_⟩
  have hlim' := (invasion_entranceExponent_limit ht hlam).2
  obtain ⟨n, hn⟩ := (hlim'.eventually (lt_mem_nhds hv)).exists
  exact invasionRank_of_mass (hMass n) (by linarith)

/-- [PROVED] At the dimension-ten exponent (q = 21/16), (t = 41/20)
gives limiting rank exponent (43/84). -/
theorem invasion_rank_exponent_at_21_div_16 :
    1 - (41 / 20 : ℝ) * (1 - 1 / (21 / 16)) = 43 / 84 := by norm_num

/-- [PROVED] For each (1 < q < 4/3), a moment exponent strictly above two with
the entrance estimates at that exponent suffices for square summability. -/
theorem invasion_square_of_entrance {q : ℝ} (hq : CriticalSummability q)
    (he : ∀ t : ℝ, 2 < t → InvasionEntranceEstimates t) : Summable fun x => WP2.g dd x ^ 2 := by
  let lam := 1 - 1 / q
  have hq₀ := zero_lt_one.trans hq.1
  have hlam : 0 < lam := sub_pos.mpr ((div_lt_one hq₀).mpr hq.1)
  have hlam₁ : lam < 1 / 4 := by
    have h : (3 / 4 : ℝ) < 1 / q := (lt_div_iff₀ hq₀).mpr (by linarith only [hq.2.1])
    dsimp only [lam]
    linarith
  let t := (2 + 1 / (2 * lam)) / 2
  have hendpoint : 2 < 1 / (2 * lam) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have ht : 2 < t := by dsimp only [t]; linarith
  have ht₀ : 1 < t := (by norm_num : (1 : ℝ) < 2).trans ht
  have hsmall : t * lam < 1 / 2 := by
    have hmid : t < 1 / (2 * lam) := by dsimp only [t]; linarith
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mp hmid
    linarith only [show t * (2 * lam) = 2 * (t * lam) by ring, h]
  have hl : lam < 1 / t := (lt_div_iff₀ (zero_lt_one.trans ht₀)).mpr (by
    rw [mul_comm]
    linarith)
  have hRank := (invasion_rank_of_entrance hq ht₀ hl (he t ht)).2
  let v := (1 / 2 + (1 - t * lam)) / 2
  have hv : 1 / 2 < v := by dsimp only [v]; linarith
  exact invasion_square_of_rank (fun _ => measureReal_nonneg) hv (hRank v (by dsimp only [v]; linarith))

end Entrance

section Forest

open MSF.Highdim (SpreadBond SpreadWgt spreadAdj spreadLaw spreadWeight)
open private ordinaryPrimNext ordinaryPrimSites from MSF.Highdim.StatementsB
open private ordinaryPrimNext_congr ordinaryPrimSites_mono ordinaryEligible
  measurable_ordinaryPrimSites spreadWeight_eq_label spreadLaw_probability
  measurableSet_labelInfo labelInfo labelInfo_le spreadLaw_real_inter path_crosses
  from MSF.Highdim.ProofForestLower
open private nearestLabels nearestLabels_preserving nearestWeight_eq wp2_adj_iff wp2_connectedIn_iff
  prefix_eq_visited ordinarySites_nearest from MSF10.FiniteSource
open private connectedIn fullPrimVisited invasionSites from MSF.Highdim.StatementsA
open private fullPrimVisited_eq_ordinaryPrimSites from MSF.Highdim.Skeleton

/-- [PROVED] An edge which is strictly minimal across a finite cut belongs to
the wired forest. The alternative cluster of the endpoint inside the cut
is contained in the finite side. -/
theorem invasion_wired_of_cut {ω : WP2.Wgt dd} {A : Set (Site dd)} (hA : A.Finite)
    {x y : Site dd} (hx : x ∈ A) (hy : y ∉ A) (hxy : WP2.adj x y)
    (hcut : ∀ u ∈ A, ∀ v ∉ A, WP2.adj u v → ¬ WP2.sameBond x y u v →
      WP2.weight ω x y < WP2.weight ω u v) : WP2.wired ω x y := by
  have hsub : {z | WP2.connected univ (WP2.alternative ω x y) x z} ⊆ A := by
    intro z hz
    by_contra hn
    have hPath := (wp2_connectedIn_iff univ (fun _ _ h => h.1.1) x z).mp hz
    have hpath : Relation.ReflTransGen (WP2.alternative ω x y) x z :=
      hPath.2.2.mono (fun _ _ h => h.2.2) _ _
    obtain ⟨u, hu, v, hv, hEdge, _⟩ := path_crosses hpath hx hn
    exact (not_lt_of_ge hEdge.1.2) (hcut u hu v hv hEdge.1.1 hEdge.2)
  exact ⟨⟨hxy, fun h => hy (hsub h)⟩, fun h => h.1 (hA.subset hsub)⟩

open private spreadLaw_ae_injective from MSF.Highdim.ProofForestLower
attribute [local instance] spreadLaw_probability

/-- [PROVED] Every edge selected by the invasion from the origin is in the
wired forest almost surely. This is the inclusion from the finite-cut argument
of Lyons–Peres–Schramm v5, Proposition 3.3. -/
theorem invasion_origin_edges_wired :
    ∀ᵐ ω ∂WP2.law dd, ∀ n : ℕ, let e := WP2.primEdge ω univ 0 n; WP2.wired ω e.1 e.2 := by
  have hinv : MeasurePreserving nearestLabels.symm (WP2.law dd) (spreadLaw dd 1) := by
    refine ⟨nearestLabels.symm.measurable, ?_⟩
    rw [← nearestLabels_preserving.map_eq, Measure.map_map nearestLabels.symm.measurable nearestLabels.measurable]
    have h : nearestLabels.symm ∘ nearestLabels = id := funext nearestLabels.symm_apply_apply
    rw [h, Measure.map_id]
  filter_upwards [hinv.quasiMeasurePreserving.ae (spreadLaw_ae_injective (d := dd) (R := 1))] with ω hω
  intro n
  let e := WP2.primEdge ω univ 0 n
  let A := WP2.visited ω univ 0 n
  obtain ⟨he₁, he₂, heAdj, heMin⟩ := invasion_prefix_minimizer ω n
  have hA : A.Finite := by
    change (WP2.visited ω univ 0 n).Finite
    rw [← prefix_eq_visited]
    exact Finset.finite_toSet _
  apply invasion_wired_of_cut hA he₁ he₂ heAdj
  intro u hu v hv huv hSame
  refine (heMin u hu v hv huv).lt_of_ne fun hEq => hSame ?_
  let η := nearestLabels.symm ω
  have hw (a b : Site dd) (hab : WP2.adj a b) :
      WP2.weight ω a b = η ⟨s(a, b), (wp2_adj_iff a b).mp hab⟩ := by
    have hη : nearestLabels η = ω := nearestLabels.apply_symm_apply ω
    rw [← hη, nearestWeight_eq η hab, spreadWeight_eq_label η ((wp2_adj_iff a b).mp hab)]
  rw [hw _ _ heAdj, hw _ _ huv] at hEq
  exact Sym2.eq_iff.mp (congrArg Subtype.val (hω (Subtype.ext hEq)))

private def incidentBonds (A : Set (Site dd)) : Set (SpreadBond dd 1) :=
  {e | ∃ x ∈ A, x ∈ e.val}

private def separatedSites (A : Finset (Site dd)) : Set (Site dd) :=
  {y | ∀ x ∈ A, x ≠ y ∧ ¬ spreadAdj 1 x y}

private theorem incidentBonds_disjoint_separated (A : Finset (Site dd)) :
    Disjoint (incidentBonds A) (incidentBonds (separatedSites A)) := by
  refine Set.disjoint_left.mpr ?_
  rintro e ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩
  obtain ⟨hne, hna⟩ := hy x hx
  have he := (Sym2.mem_and_mem_iff hne).mp ⟨hxe, hye⟩
  exact hna (by simpa only [he, SimpleGraph.mem_edgeSet, MSF.Highdim.spreadGraph] using e.property)

private theorem ordinary_prefix_stable {A : Set (Site dd)} {ω η : SpreadWgt dd 1} (o : Site dd)
    (n : ℕ) (hEq : Set.EqOn ω η (incidentBonds A))
    (hA : (ordinaryPrimSites ω {o} n : Set (Site dd)) ⊆ A) :
    ordinaryPrimSites ω {o} n = ordinaryPrimSites η {o} n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let P := ordinaryPrimSites ω {o} n
    have hP : (P : Set (Site dd)) ⊆ A := fun _ hz =>
      hA (ordinaryPrimSites_mono ω {o} (Nat.le_succ n) hz)
    have hNext : ordinaryPrimNext ω P = ordinaryPrimNext η P := by
      apply ordinaryPrimNext_congr
      intro e he
      obtain ⟨he₁, _, heAdj⟩ := he
      rw [spreadWeight_eq_label _ heAdj, spreadWeight_eq_label _ heAdj]
      exact congrArg Subtype.val (hEq ⟨e.1, hP he₁, Sym2.mem_mk_left _ _⟩)
    have hPrev := ih hP
    simp only [ordinaryPrimSites, ← hPrev]
    rw [show ordinaryPrimNext ω (ordinaryPrimSites ω {o} n) =
      ordinaryPrimNext η (ordinaryPrimSites ω {o} n) from hNext]

private def prefixSlice (o : Site dd) (n : ℕ) (A : Finset (Site dd)) : Set (SpreadWgt dd 1) :=
  {ω | ordinaryPrimSites ω {o} n = A}

private def prefixStays (o : Site dd) (n : ℕ) (A : Set (Site dd)) : Set (SpreadWgt dd 1) :=
  {ω | (ordinaryPrimSites ω {o} n : Set (Site dd)) ⊆ A}

private theorem prefixSlice_info (o : Site dd) (n : ℕ) (A : Finset (Site dd)) :
    MeasurableSet[labelInfo (incidentBonds A)] (prefixSlice o n A) := by
  have hm : MeasurableSet (prefixSlice o n A) :=
    (measurable_ordinaryPrimSites o n) (measurableSet_singleton A)
  refine measurableSet_labelInfo hm fun ω η hEq hω => ?_
  have hA : (ordinaryPrimSites ω {o} n : Set (Site dd)) ⊆ A := by rw [show ordinaryPrimSites ω {o} n = A from hω]
  exact (ordinary_prefix_stable o n hEq hA).symm.trans hω

private theorem prefixStays_info (o : Site dd) (n : ℕ) (A : Set (Site dd)) :
    MeasurableSet[labelInfo (incidentBonds A)] (prefixStays o n A) := by
  have hm : MeasurableSet (prefixStays o n A) :=
    ((measurable_of_countable (fun S : Finset (Site dd) => (S : Set (Site dd)) ⊆ A)).comp
      (measurable_ordinaryPrimSites o n)).setOf
  refine measurableSet_labelInfo hm fun ω η hEq hω => ?_
  change (ordinaryPrimSites η {o} n : Set (Site dd)) ⊆ A
  rw [← ordinary_prefix_stable o n hEq hω]
  exact hω

/-- [PROVED] The Newman–Stein finite-prefix separation identity for Prim
invasions in the common label field and in independent label fields.
Separated histories use disjoint sets of incident bonds. -/
theorem invasion_prefix_separation_law (x y : Site dd) (n k : ℕ) :
    (spreadLaw dd 1).real {ω | (ordinaryPrimSites ω {y} k : Set (Site dd)) ⊆
      separatedSites (ordinaryPrimSites ω {x} n)} =
    ((spreadLaw dd 1).prod (spreadLaw dd 1)).real {p | (ordinaryPrimSites p.2 {y} k : Set (Site dd)) ⊆
      separatedSites (ordinaryPrimSites p.1 {x} n)} := by
  let μ := spreadLaw dd 1
  let C := prefixSlice x n
  let D := fun A => prefixStays y k (separatedSites A)
  let E := fun A => C A ∩ D A
  let F := fun A => C A ×ˢ D A
  have hE : {ω | (ordinaryPrimSites ω {y} k : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites ω {x} n)} =
      ⋃ A, E A := by
    ext ω
    constructor
    · exact fun h => mem_iUnion.mpr ⟨_, rfl, h⟩
    · intro h
      obtain ⟨A, hA, h⟩ := mem_iUnion.mp h
      change (ordinaryPrimSites ω {y} k : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites ω {x} n)
      rw [show ordinaryPrimSites ω {x} n = A from hA]
      exact h
  have hF : {p | (ordinaryPrimSites p.2 {y} k : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites p.1 {x} n)} =
      ⋃ A, F A := by
    ext p
    constructor
    · exact fun h => mem_iUnion.mpr ⟨_, rfl, h⟩
    · intro h
      obtain ⟨A, hA, h⟩ := mem_iUnion.mp h
      change (ordinaryPrimSites p.2 {y} k : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites p.1 {x} n)
      rw [show ordinaryPrimSites p.1 {x} n = A from hA]
      exact h
  have hC (A) : MeasurableSet (C A) := labelInfo_le (incidentBonds A) _ (prefixSlice_info x n A)
  have hD (A) : MeasurableSet (D A) :=
    labelInfo_le (incidentBonds (separatedSites A)) _ (prefixStays_info y k (separatedSites A))
  have hDisE : Pairwise (fun A B => Disjoint (E A) (E B)) := by
    intro A B hne
    refine Set.disjoint_left.mpr fun ω hω hω' => hne ?_
    exact (show ordinaryPrimSites ω {x} n = A from hω.1).symm.trans hω'.1
  have hDisF : Pairwise (fun A B => Disjoint (F A) (F B)) := by
    intro A B hne
    refine Set.disjoint_left.mpr fun p hp hp' => hne ?_
    exact (show ordinaryPrimSites p.1 {x} n = A from hp.1).symm.trans hp'.1
  have hProb (A : Finset (Site dd)) : μ (E A) = (μ.prod μ) (F A) := by
    rw [show (μ.prod μ) (F A) = μ (C A) * μ (D A) from Measure.prod_prod _ _]
    have h := spreadLaw_real_inter (incidentBonds_disjoint_separated A)
      (prefixSlice_info x n A) (prefixStays_info y k (separatedSites A))
    change (μ (E A)).toReal = (μ (C A)).toReal * (μ (D A)).toReal at h
    rw [← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top μ _) (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))] at h
    exact h
  simp only [Measure.real, hE, hF]
  rw [measure_iUnion hDisE (fun A => (hC A).inter (hD A)),
    measure_iUnion hDisF (fun A => (hC A).prod (hD A))]
  exact congrArg ENNReal.toReal (tsum_congr hProb)

private def invasionsNear (x y : Site dd) (ω η : SpreadWgt dd 1) : Prop :=
  ∃ u ∈ invasionSites ω x, ∃ v ∈ invasionSites η y, u = v ∨ spreadAdj 1 u v

private theorem measurable_invasion_site (a b : Site dd) :
    Measurable (fun ω : SpreadWgt dd 1 => a ∈ invasionSites ω b) := by
  change Measurable (fun ω : SpreadWgt dd 1 => ∃ n, a ∈ fullPrimVisited ω b n)
  simp only [fullPrimVisited_eq_ordinaryPrimSites]
  exact Measurable.exists fun n =>
    (measurable_of_countable (fun S : Finset (Site dd) => a ∈ S)).comp (measurable_ordinaryPrimSites b n)

private theorem invasions_separated_iff (x y : Site dd) (ω η : SpreadWgt dd 1) :
    ¬ invasionsNear x y ω η ↔ ∀ n : ℕ,
      (ordinaryPrimSites η {y} n : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites ω {x} n) := by
  have hInv (ξ : SpreadWgt dd 1) (a b : Site dd) :
      a ∈ invasionSites ξ b ↔ ∃ n, a ∈ ordinaryPrimSites ξ {b} n := by
    simp only [invasionSites, mem_ofPred_eq, fullPrimVisited_eq_ordinaryPrimSites]
  constructor
  · intro hn n v hv u hu
    refine ⟨?_, ?_⟩ <;> intro h
    · exact hn ⟨u, (hInv ω u x).mpr ⟨n, hu⟩, v, (hInv η v y).mpr ⟨n, hv⟩, Or.inl h⟩
    · exact hn ⟨u, (hInv ω u x).mpr ⟨n, hu⟩, v, (hInv η v y).mpr ⟨n, hv⟩, Or.inr h⟩
  · rintro h ⟨u, hu, v, hv, hNear⟩
    obtain ⟨n, hn⟩ := (hInv ω u x).mp hu
    obtain ⟨k, hk⟩ := (hInv η v y).mp hv
    have hs := h (max n k) (ordinaryPrimSites_mono η {y} (le_max_right _ _) hk) u
      (ordinaryPrimSites_mono ω {x} (le_max_left _ _) hn)
    exact hNear.elim hs.1 hs.2

/-- [PROVED] The common-field and independent-field proximity probabilities
of two full invasions agree. This is the limiting identity in Newman–Stein
v1, Section 5, equations (7)–(9). -/
theorem invasion_separation_law (x y : Site dd) :
    spreadLaw dd 1 {ω | ¬ invasionsNear x y ω ω} =
      ((spreadLaw dd 1).prod (spreadLaw dd 1)) {p | ¬ invasionsNear x y p.1 p.2} := by
  let μ := spreadLaw dd 1
  let E (n : ℕ) := {ω : SpreadWgt dd 1 | (ordinaryPrimSites ω {y} n : Set (Site dd)) ⊆
    separatedSites (ordinaryPrimSites ω {x} n)}
  let F (n : ℕ) := {p : SpreadWgt dd 1 × SpreadWgt dd 1 |
    (ordinaryPrimSites p.2 {y} n : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites p.1 {x} n)}
  have hAnti {ω η : SpreadWgt dd 1} {n k : ℕ} (hnk : n ≤ k)
      (h : (ordinaryPrimSites η {y} k : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites ω {x} k)) :
      (ordinaryPrimSites η {y} n : Set (Site dd)) ⊆ separatedSites (ordinaryPrimSites ω {x} n) :=
    fun _ hv _ hu => h (ordinaryPrimSites_mono η {y} hnk hv) _ (ordinaryPrimSites_mono ω {x} hnk hu)
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    ((measurable_of_countable (fun p : Finset (Site dd) × Finset (Site dd) =>
      (p.2 : Set (Site dd)) ⊆ separatedSites p.1)).comp
      ((measurable_ordinaryPrimSites x n).prodMk (measurable_ordinaryPrimSites y n))).setOf
  have hFm (n : ℕ) : MeasurableSet (F n) :=
    ((measurable_of_countable (fun p : Finset (Site dd) × Finset (Site dd) =>
      (p.2 : Set (Site dd)) ⊆ separatedSites p.1)).comp
      (((measurable_ordinaryPrimSites x n).comp measurable_fst).prodMk
        ((measurable_ordinaryPrimSites y n).comp measurable_snd))).setOf
  have he : {ω | ¬ invasionsNear x y ω ω} = ⋂ n, E n := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, E, invasions_separated_iff]
  have hf : {p : SpreadWgt dd 1 × SpreadWgt dd 1 | ¬ invasionsNear x y p.1 p.2} = ⋂ n, F n := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, F, invasions_separated_iff]
  have hEanti : Antitone E := fun _ _ hnk _ h => hAnti hnk h
  have hFanti : Antitone F := fun _ _ hnk _ h => hAnti hnk h
  change μ _ = (μ.prod μ) _
  rw [he, hf, hEanti.measure_iInter (fun n => (hEm n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩,
    hFanti.measure_iInter (fun n => (hFm n).nullMeasurableSet) ⟨0, measure_ne_top (μ.prod μ) _⟩]
  congr 1
  funext n
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top (μ.prod μ) _)).mp
    (invasion_prefix_separation_law x y n n)

/-- [PROVED] The common-field meeting probability is bounded by the sum of
products of marginal invasion probabilities over neighbouring or equal sites.
This is the union bound of Newman–Stein v1, Section 5, equation (10). -/
theorem invasion_meeting_bound_product (x y : Site dd) :
    spreadLaw dd 1 {ω | (invasionSites ω x ∩ invasionSites ω y).Nonempty} ≤
      ∑' u : Site dd, ∑' v : Site dd, if u = v ∨ spreadAdj 1 u v then
        spreadLaw dd 1 {ω | u ∈ invasionSites ω x} * spreadLaw dd 1 {ω | v ∈ invasionSites ω y}
        else 0 := by
  let μ := spreadLaw dd 1
  let E := {ω | invasionsNear x y ω ω}
  let F := {p : SpreadWgt dd 1 × SpreadWgt dd 1 | invasionsNear x y p.1 p.2}
  let hm := measurable_invasion_site
  have he : MeasurableSet E := (Measurable.exists fun u =>
    (hm u x).and (Measurable.exists fun v => (hm v y).and measurable_const)).setOf
  have hf : MeasurableSet F := (Measurable.exists fun u =>
    ((hm u x).comp measurable_fst).and (Measurable.exists fun v =>
      ((hm v y).comp measurable_snd).and measurable_const)).setOf
  have hEq : μ E = (μ.prod μ) F := calc
    _ = μ Eᶜᶜ := by rw [compl_compl]
    _ = 1 - μ Eᶜ := by rw [measure_compl he.compl (measure_ne_top μ _), measure_univ]
    _ = 1 - (μ.prod μ) Fᶜ := by rw [show μ Eᶜ = (μ.prod μ) Fᶜ from invasion_separation_law x y]
    _ = (μ.prod μ) Fᶜᶜ := by rw [measure_compl hf.compl (measure_ne_top _ _), measure_univ]
    _ = _ := by rw [compl_compl]
  let J (u v : Site dd) : Set (SpreadWgt dd 1 × SpreadWgt dd 1) :=
    if u = v ∨ spreadAdj 1 u v then
      {ω | u ∈ invasionSites ω x} ×ˢ {ω | v ∈ invasionSites ω y} else ∅
  have hJ : F ⊆ ⋃ u, ⋃ v, J u v := by
    rintro p ⟨u, hu, v, hv, hNear⟩
    refine mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨v, ?_⟩⟩
    rw [show J u v = {ω | u ∈ invasionSites ω x} ×ˢ {ω | v ∈ invasionSites ω y} from ite_eq_left hNear]
    exact ⟨hu, hv⟩
  have hSub : {ω | (invasionSites ω x ∩ invasionSites ω y).Nonempty} ⊆ E := by
    rintro ω ⟨u, hu, hv⟩
    change invasionsNear x y ω ω
    exact ⟨u, hu, u, hv, Or.inl rfl⟩
  calc
    _ ≤ μ E := measure_mono hSub
    _ = (μ.prod μ) F := hEq
    _ ≤ ∑' u, ∑' v, (μ.prod μ) (J u v) :=
      ((measure_mono hJ).trans (measure_iUnion_le _)).trans (ENNReal.tsum_le_tsum fun _ => measure_iUnion_le _)
    _ = _ := by
      refine tsum_congr fun u => tsum_congr fun v => ?_
      by_cases h : u = v ∨ spreadAdj 1 u v
      · rw [show J u v = {ω | u ∈ invasionSites ω x} ×ˢ {ω | v ∈ invasionSites ω y} from ite_eq_left h,
          ite_eq_left h, Measure.prod_prod]
      · rw [show J u v = ∅ from ite_eq_right h, measure_empty, ite_eq_right h]

open private ordinaryPrimNext_minimizes ordinaryPrimNext_exists from MSF.Highdim.ProofForestLower
open private ordinaryPrimNext_of_strict_minimum eligibleBond_weight eligibleBond_eq
  from MSF.Highdim.ProofCompletedLaw
open private translateLabels translateBond translateBond_injective spreadAdj_translate spreadWeight_translate
  from MSF.Highdim.ProofPropUpper

private theorem ordinary_step_translate {ω : SpreadWgt dd 1} (hω : Function.Injective ω)
    (a : Site dd) (P : Finset (Site dd)) :
    ordinaryPrimNext ω (P.map (Equiv.addLeft a).toEmbedding) =
      (ordinaryPrimNext (translateLabels a ω) P).map (fun p => (a + p.1, a + p.2)) := by
  let t := Equiv.addLeft a
  let e := Equiv.prodCongr t t
  have hElig (f : Site dd × Site dd) :
      ordinaryEligible 1 (P.map t.toEmbedding) (e f) ↔ ordinaryEligible 1 P f := by
    change (t f.1 ∈ P.map t.toEmbedding ∧ t f.2 ∉ P.map t.toEmbedding ∧
      spreadAdj 1 (a + f.1) (a + f.2)) ↔ _
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, spreadAdj_translate, ordinaryEligible]
  have hWeight (f : Site dd × Site dd) :
      spreadWeight (translateLabels a ω) f.1 f.2 = spreadWeight ω (e f).1 (e f).2 :=
    spreadWeight_translate a ω _ _
  change ordinaryPrimNext ω (P.map t.toEmbedding) = (ordinaryPrimNext (translateLabels a ω) P).map e
  cases hNext : ordinaryPrimNext (translateLabels a ω) P with
  | none =>
    simp only [Option.map_none]
    cases hRight : ordinaryPrimNext ω (P.map t.toEmbedding) with
    | none => rfl
    | some f =>
      have h := (ordinaryPrimNext_minimizes hRight).1
      rw [← e.apply_symm_apply f] at h
      obtain ⟨_, hf⟩ := ordinaryPrimNext_exists (ω := translateLabels a ω) ⟨_, (hElig _).mp h⟩
      rw [hNext] at hf
      contradiction
  | some f =>
    simp only [Option.map_some]
    have hf := ordinaryPrimNext_minimizes hNext
    have hF := (hElig f).mpr hf.1
    apply ordinaryPrimNext_of_strict_minimum hF
    intro g hg hne
    let g' := e.symm g
    have hg' : ordinaryEligible 1 P g' := (hElig g').mp (e.apply_symm_apply g ▸ hg)
    have h := hf.2 g' hg'
    rw [hWeight, hWeight, show e g' = g from e.apply_symm_apply g] at h
    refine h.lt_of_ne (fun heq => hne ?_)
    rw [eligibleBond_weight ω hF, eligibleBond_weight ω hg] at heq
    exact (eligibleBond_eq hF hg (hω (Subtype.ext heq))).symm

private theorem ordinary_sites_translate {ω : SpreadWgt dd 1} (hω : Function.Injective ω)
    (a : Site dd) (n : ℕ) :
    ordinaryPrimSites ω {a} n =
      (ordinaryPrimSites (translateLabels a ω) {0} n).map (Equiv.addLeft a).toEmbedding := by
  induction n with
  | zero => simp [ordinaryPrimSites]
  | succ n ih =>
    simp only [ordinaryPrimSites, ih, ordinary_step_translate hω]
    cases ordinaryPrimNext (translateLabels a ω) (ordinaryPrimSites (translateLabels a ω) {0} n) <;>
      simp only [Option.map_none, Option.map_some, Finset.map_insert,
        show ∀ z, (Equiv.addLeft a).toEmbedding z = a + z from fun _ => rfl]

/-- [PROVED] The marginal invasion probability at any root is the translated
occupation kernel of the nearest-neighbour invasion from the origin. -/
theorem invasion_marginal_translate (a x : Site dd) :
    spreadLaw dd 1 {ω | x ∈ invasionSites ω a} =
      ENNReal.ofReal (WP2.g dd (x - a)) := by
  let μ := spreadLaw dd 1
  have hOrigin (z : Site dd) :
      μ {ω | z ∈ invasionSites ω 0} = ENNReal.ofReal (WP2.g dd z) := by
    let : IsProbabilityMeasure (WP2.law dd) := by unfold WP2.law; infer_instance
    change μ _ = ENNReal.ofReal (WP2.law dd {ω | z ∈ WP2.invasion ω 0}).toReal
    rw [ENNReal.ofReal_toReal (measure_ne_top (WP2.law dd) _), ← nearestLabels_preserving.map_eq,
      MeasurableEquiv.map_apply]
    apply measure_congr
    filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hω
    apply propext
    simp only [invasionSites, mem_ofPred_eq, mem_preimage, fullPrimVisited_eq_ordinaryPrimSites,
      ordinarySites_nearest ω hω, prefixSites, Finset.mem_image, WP2.invasion, mem_range]
    constructor
    · rintro ⟨n, j, _, hj⟩
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, j, Finset.mem_range.mpr (by omega), hj⟩
  have hMeas : Measurable (translateLabels (R := 1) a) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (translateBond a e)
  have hMap : μ.map (translateLabels a) = μ :=
    Measure.map_infinitePi_infinitePi_of_inj (translateBond_injective a)
  have hSub : (Equiv.addLeft a).symm x = x - a := by
    apply (Equiv.addLeft a).injective
    rw [Equiv.apply_symm_apply]
    change x = a + (x - a)
    abel
  calc
    _ = μ (translateLabels a ⁻¹' {ω | x - a ∈ invasionSites ω 0}) := by
      apply measure_congr
      filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hω
      apply propext
      simp only [invasionSites, mem_preimage, mem_ofPred_eq, fullPrimVisited_eq_ordinaryPrimSites,
        ordinary_sites_translate hω a, Finset.mem_map_equiv, hSub]
    _ = μ {ω | x - a ∈ invasionSites ω 0} := by
      rw [← Measure.map_apply hMeas (measurable_invasion_site (x - a) 0).setOf, hMap]
    _ = _ := hOrigin (x - a)

private theorem conv_square_bound {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsf : Summable (fun x => f x ^ 2)) (hsg : Summable (fun x => g x ^ 2)) (z : Site dd) :
    (Summable fun x => f (z - x) * g x) ∧
      conv f g z ≤ Real.sqrt (∑' x, f x ^ 2) * Real.sqrt (∑' x, g x ^ 2) := by
  have hsum : HasSum (fun x => f (z - x) ^ 2) (∑' x, f x ^ 2) :=
    (Equiv.subLeft z).hasSum_iff.mpr hsf.hasSum
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun x => hf (z - x)) hg
    (hsum.summable.congr fun x => (Real.rpow_natCast (f (z - x)) 2).symm)
    (hsg.congr fun x => (Real.rpow_natCast (g x) 2).symm)
  refine ⟨h.1, ?_⟩
  have h' : (∑' i, f (z - i) * g i) ≤ Real.sqrt (∑' i, f (z - i) ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h.2
  rwa [hsum.tsum_eq] at h'

/-- [PROVED] The convolution of two nonnegative square-summable sequences
vanishes at infinity. This is the analytic step in Newman–Stein v1, Section 5,
equations (11)–(12). -/
theorem invasion_conv_tendsto_zero {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsf : Summable (fun x => f x ^ 2)) (hsg : Summable (fun x => g x ^ 2)) :
    Tendsto (conv f g) cofinite (𝓝 0) := by
  have hf0 : Tendsto f cofinite (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsf.tendsto_cofinite_zero
    simpa only [Function.comp_def, Real.sqrt_sq (hf _), Real.sqrt_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let F := Real.sqrt (∑' x, f x ^ 2) + 1
  have hF : 0 < F := by dsimp only [F]; positivity
  let δ := ε / (2 * F)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨T, hT⟩ := hsg.hasSum.eventually (lt_mem_nhds (show (∑' x, g x ^ 2) - δ ^ 2 < ∑' x, g x ^ 2
    from sub_lt_self _ (sq_pos_of_pos hδ)))
    |>.exists
  let low := (T : Set (Site dd))ᶜ.indicator g
  have hlow (x : Site dd) : 0 ≤ low x := Set.indicator_nonneg (fun _ _ => hg _) x
  have hlowpow (x : Site dd) : low x ^ 2 = (T : Set (Site dd))ᶜ.indicator (fun x => g x ^ 2) x := by
    by_cases h : x ∈ T
    · have hnot : x ∉ (T : Set (Site dd))ᶜ := fun h' => h' h
      simp only [low, Set.indicator_of_notMem hnot, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · have hm : x ∈ (T : Set (Site dd))ᶜ := h
      simp only [low, Set.indicator_of_mem hm]
  have hls : Summable fun x => low x ^ 2 :=
    (hsg.indicator (T : Set (Site dd))ᶜ).congr fun x => (hlowpow x).symm
  have hlt : ∑' x, low x ^ 2 < δ ^ 2 := by
    have h := hsg.sum_add_tsum_compl (s := T)
    simp only [hlowpow, ← tsum_subtype]
    change (∑' x : ↥((T : Set (Site dd))ᶜ), (g x) ^ 2) < δ ^ 2
    linarith only [h, hT]
  have hbound (z : Site dd) : conv f low z ≤ ε / 2 := by
    have h := (conv_square_bound hf hlow hsf hls z).2
    have hδ' := Real.sqrt_le_sqrt hlt.le
    rw [Real.sqrt_sq hδ.le] at hδ'
    calc
      _ ≤ Real.sqrt (∑' x, f x ^ 2) * δ :=
        h.trans (mul_le_mul_of_nonneg_left hδ' (Real.sqrt_nonneg _))
      _ ≤ F * δ := by dsimp only [F]; gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = ε / 2 := by dsimp only [δ]; field
  let a (z : Site dd) := ∑ x ∈ T, f (z - x) * g x
  have ha0 : Tendsto a cofinite (𝓝 0) := by
    have hlim (x : Site dd) : Tendsto (fun z => f (z - x) * g x) cofinite (𝓝 (0 * g x)) :=
      (hf0.comp (Equiv.subRight x).injective.tendsto_cofinite).mul tendsto_const_nhds
    simpa only [a, zero_mul, Finset.sum_const_zero] using tendsto_finsetSum T fun x _ => hlim x
  have hconv (z : Site dd) : conv f g z = a z + conv f low z := by
    have h := (conv_square_bound hf hg hsf hsg z).1.sum_add_tsum_compl (s := T)
    have hl : conv f low z = ∑' x : ↥((T : Set (Site dd))ᶜ), f (z - x) * g x := by
      unfold conv
      rw [tsum_subtype ((T : Set (Site dd))ᶜ) (fun x => f (z - x) * g x)]
      exact tsum_congr fun x => (Set.indicator_mul_right (i := x) (T : Set (Site dd))ᶜ
        (fun x => f (z - x)) g).symm
    rw [hl]
    exact h.symm
  filter_upwards [ha0.eventually (gt_mem_nhds (half_pos hε))] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (conv_nonneg hf hg z), hconv]
  linarith only [hz, hbound z]

/-- [PROVED] A translation-uniform bound on pair connection probabilities tending
to zero gives arbitrary finite collections of distinct forest components almost surely. -/
theorem invasion_many_trees_of_pair_decay {f : Site dd → ℝ} (hf : Tendsto f cofinite (𝓝 0))
    (hPair : ∀ x y : Site dd, WP2.prob {ω | WP2.connected univ (WP2.forest ω) x y} ≤ f (y - x)) :
    ∀ᵐ ω ∂WP2.law dd, ∀ m : ℕ, ∃ seeds : Fin m → Site dd,
      ∀ i j, i ≠ j → ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j) := by
  let μ := WP2.law dd
  let : IsProbabilityMeasure μ := by unfold μ WP2.law; infer_instance
  refine ae_all_iff.mpr fun m => ?_
  let seeds (n : ℕ) (i : Fin m) : Site dd := fun _ => (n : ℤ) * (i.val : ℤ)
  let P := {p : Fin m × Fin m // p.1 ≠ p.2}
  let bad (n : ℕ) (p : P) := {ω | WP2.connected univ (WP2.forest ω)
    (seeds n p.val.1) (seeds n p.val.2)}
  let A := {ω | ¬ ∃ x : Fin m → Site dd, ∀ i j, i ≠ j →
    ¬ WP2.connected univ (WP2.forest ω) (x i) (x j)}
  have hA (n : ℕ) : A ⊆ ⋃ p : P, bad n p := by
    intro ω hω
    by_contra hn
    refine hω ⟨seeds n, fun i j hij hc => ?_⟩
    exact hn (mem_iUnion.mpr ⟨⟨(i, j), hij⟩, hc⟩)
  have hm (n : ℕ) : μ.real A ≤ ∑ p : P, f (seeds n p.val.2 - seeds n p.val.1) := by
    refine (measureReal_mono (hA n)).trans ?_
    exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun p _ => hPair _ _)
  have hinj (p : P) : Function.Injective (fun n => seeds n p.val.2 - seeds n p.val.1) := by
    intro n k h
    have h' := congrFun h (0 : Fin dd)
    change (n : ℤ) * (p.val.2.val : ℤ) - (n : ℤ) * (p.val.1.val : ℤ) =
      (k : ℤ) * (p.val.2.val : ℤ) - (k : ℤ) * (p.val.1.val : ℤ) at h'
    rw [← mul_sub, ← mul_sub] at h'
    have hne : (p.val.2.val : ℤ) - (p.val.1.val : ℤ) ≠ 0 := sub_ne_zero.mpr fun he =>
      p.property (Fin.ext (by exact_mod_cast he.symm))
    exact_mod_cast mul_right_cancel₀ hne h'
  have ht (p : P) : Tendsto (fun n => f (seeds n p.val.2 - seeds n p.val.1)) atTop (𝓝 0) :=
    hf.comp (Nat.cofinite_eq_atTop ▸ (hinj p).tendsto_cofinite)
  have hlim : Tendsto (fun n => ∑ p : P, f (seeds n p.val.2 - seeds n p.val.1)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun p _ => ht p
  have hzero : μ.real A = 0 := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hm) measureReal_nonneg
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top μ A)).mp hzero)

/-- [PROVED] The Newman–Stein convolution bound on forest connection
probabilities gives infinitely many trees under square summability. -/
theorem invasion_many_trees_of_square {D : Finset (Site dd)}
    (hs : Summable fun x => WP2.g dd x ^ 2)
    (hPair : ∀ x y : Site dd, WP2.prob {ω | WP2.connected univ (WP2.forest ω) x y} ≤
      ∑ v ∈ D, conv (WP2.g dd) (WP2.g dd) ((y - x) + v)) :
    ∀ᵐ ω ∂WP2.law dd, ∀ m : ℕ, ∃ seeds : Fin m → Site dd,
      ∀ i j, i ≠ j → ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j) := by
  refine invasion_many_trees_of_pair_decay (f := fun z => ∑ v ∈ D, conv (WP2.g dd) (WP2.g dd) (z + v)) ?_ hPair
  have ht := invasion_conv_tendsto_zero (fun x => (ENNReal.toReal_nonneg : 0 ≤ WP2.g dd x))
    (fun _ => ENNReal.toReal_nonneg) hs hs
  have hshift (v : Site dd) : Tendsto (fun z => conv (WP2.g dd) (WP2.g dd) (z + v)) cofinite (𝓝 0) :=
    ht.comp (Equiv.addRight v).injective.tendsto_cofinite
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum D (fun v _ => hshift v)

open private nearestOpened_iff from MSF10.FiniteSource
open private forestAdj from MSF.Highdim.StatementsA
open private rad_le_of_adj from MSF.Highdim.ProofForestLower

private theorem invasion_nearestForestConnected (η : SpreadWgt dd 1) (x y : Site dd) :
    WP2.connected univ (WP2.forest (nearestLabels η)) x y ↔
      Relation.ReflTransGen (forestAdj η) x y := by
  have hEdge (a b : Site dd) : WP2.forest (nearestLabels η) a b ↔ forestAdj η a b := by
    by_cases hab : WP2.adj a b
    · have hAlt (u v : Site dd) : WP2.alternative (nearestLabels η) a b u v ↔
          MSF.Highdim.spreadOpened η (spreadWeight η a b) u v ∧ ¬ WP2.sameBond a b u v := by
        unfold WP2.alternative
        rw [nearestWeight_eq η hab, nearestOpened_iff]
      unfold WP2.forest forestAdj
      rw [wp2_adj_iff, wp2_connectedIn_iff univ (fun _ _ h => h.1.1)]
      simp only [connectedIn, mem_univ, true_and]
      exact and_congr_right fun _ => not_congr ⟨fun h => h.mono (fun u v => (hAlt u v).mp) _ _,
        fun h => h.mono (fun u v => (hAlt u v).mpr) _ _⟩
    · simp [WP2.forest, forestAdj, ← wp2_adj_iff, hab]
  rw [wp2_connectedIn_iff univ (fun _ _ h => h.1)]
  simp only [connectedIn, mem_univ, true_and]
  exact ⟨fun h => h.mono (fun a b => (hEdge a b).mp) _ _,
    fun h => h.mono (fun a b => (hEdge a b).mpr) _ _⟩

private theorem invasion_neighbour_sum_le {d : ℕ} (u : Site d) (F : Site d → ℝ≥0∞) :
    (∑' v, if u = v ∨ spreadAdj 1 u v then F v else 0) ≤
      ∑ v ∈ WP2.FaceMass.finiteBox 0 1, F (u - v) := by
  let D := WP2.FaceMass.finiteBox (0 : Site d) 1
  have hD (v : Site d) (h : u = u - v ∨ spreadAdj 1 u (u - v)) : v ∈ D := by
    have hrad : WP2.rad v ≤ 1 := by
      rcases h with he | ha
      · have hv : v = 0 := calc
          v = u - (u - v) := (sub_sub_cancel u v).symm
          _ = 0 := by rw [← he, sub_self]
        simp [hv, WP2.rad]
      · simpa only [sub_sub_cancel] using rad_le_of_adj ha
    have hv : v ∈ WP2.box (0 : Site d) 1 := by
      change WP2.rad (v - 0) ≤ 1
      simpa only [sub_zero] using hrad
    exact (WP2.FaceMass.mem_finiteBox (0 : Site d) v 1).2 hv
  calc
    _ = ∑' v, if u = u - v ∨ spreadAdj 1 u (u - v) then F (u - v) else 0 :=
      ((Equiv.subLeft u).tsum_eq (fun v => if u = v ∨ spreadAdj 1 u v then F v else 0)).symm
    _ ≤ ∑' v, (D : Set (Site d)).indicator (fun z => F (u - z)) v := by
      refine ENNReal.tsum_le_tsum fun v => ?_
      by_cases h : u = u - v ∨ spreadAdj 1 u (u - v)
      · rw [ite_eq_left h, Set.indicator_of_mem (Finset.mem_coe.mpr (hD v h))]
      · rw [ite_eq_right h]
        exact zero_le
    _ = _ := (sum_eq_tsum_indicator (fun v => F (u - v)) D).symm

set_option maxHeartbeats 500000 in
/-- [PROVED] Square summability gives the almost-sure disconnection conclusion
using the forest-meeting premise of the released criterion. -/
theorem invasion_many_trees_of_meeting (meeting : MSF.Highdim.ForestMeetingInput)
    (hs : Summable fun x => WP2.g dd x ^ 2) :
    ∀ᵐ ω ∂WP2.law dd, ∀ m : ℕ, ∃ seeds : Fin m → Site dd,
      ∀ i j, i ≠ j → ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j) := by
  let μ := spreadLaw dd 1
  let g := WP2.g dd
  let f (z : Site dd) := g (-z)
  let D := WP2.FaceMass.finiteBox (0 : Site dd) 1
  have hg (z : Site dd) : 0 ≤ g z := ENNReal.toReal_nonneg
  have hf (z : Site dd) : 0 ≤ f z := hg _
  have hsf : Summable (fun z => f z ^ 2) := hs.comp_injective (Equiv.neg _).injective
  have hShift : Tendsto (fun z => ∑ v ∈ D, conv f g (z + v)) cofinite (𝓝 0) := by
    have ht (v : Site dd) : Tendsto (fun z => conv f g (z + v)) cofinite (𝓝 0) :=
      (invasion_conv_tendsto_zero hf hg hsf hs).comp (Equiv.addRight v).injective.tendsto_cofinite
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum D (fun v _ => ht v)
  apply invasion_many_trees_of_pair_decay hShift
  intro x y
  have hMeet : WP2.law dd {ω | WP2.connected univ (WP2.forest ω) x y} =
      μ {ω | (invasionSites ω x ∩ invasionSites ω y).Nonempty} := by
    rw [← nearestLabels_preserving.map_eq, MeasurableEquiv.map_apply]
    apply measure_congr
    filter_upwards [meeting.connected_iff_meeting dd 1 (by decide) (by decide)] with ω hω
    exact propext ((invasion_nearestForestConnected ω x y).trans (hω x y))
  have hShiftInner (v : Site dd) :
      (∑' u, ENNReal.ofReal (g (u - x)) * ENNReal.ofReal (g (u - v - y))) =
        ENNReal.ofReal (conv f g (y - x + v)) := by
    let b := y - x + v
    have he (u : Site dd) : f (b - (u - x)) * g (u - x) = g (u - x) * g (u - v - y) := by
      have h : -(b - (u - x)) = u - v - y := by dsimp only [b]; abel
      dsimp only [f]
      rw [h, mul_comm]
    have hsum : HasSum (fun u => g (u - x) * g (u - v - y)) (conv f g b) := by
      have ht : HasSum (fun u => f (b - (u - x)) * g (u - x)) (conv f g b) :=
        (Equiv.subRight x).hasSum_iff.mpr (conv_square_bound hf hg hsf hs b).1.hasSum
      rw [show (fun u => g (u - x) * g (u - v - y)) =
        (fun u => f (b - (u - x)) * g (u - x)) from funext fun u => (he u).symm]
      exact ht
    simp_rw [← ENNReal.ofReal_mul (hg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (hg _) (hg _)) hsum.summable, hsum.tsum_eq]
  have hOuter (u : Site dd) :
      (∑' v, if u = v ∨ spreadAdj 1 u v then ENNReal.ofReal (g (u - x)) * ENNReal.ofReal (g (v - y)) else 0) ≤
      ∑ v ∈ D, ENNReal.ofReal (g (u - x)) * ENNReal.ofReal (g (u - v - y)) :=
    invasion_neighbour_sum_le u (fun v => ENNReal.ofReal (g (u - x)) * ENNReal.ofReal (g (v - y)))
  have hle : WP2.law dd {ω | WP2.connected univ (WP2.forest ω) x y} ≤
      ENNReal.ofReal (∑ v ∈ D, conv f g ((y - x) + v)) := calc
    _ = _ := hMeet
    _ ≤ _ := invasion_meeting_bound_product x y
    _ ≤ ∑' u, ∑ v ∈ D, ENNReal.ofReal (g (u - x)) * ENNReal.ofReal (g (u - v - y)) := by
      simp only [invasion_marginal_translate, g]
      exact ENNReal.tsum_le_tsum hOuter
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp_rw [hShiftInner]
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => conv_nonneg hf hg _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => conv_nonneg hf hg _))

end Forest

/-- [PROVED] The remaining probabilistic estimates suffice for the full manuscript
statement `claim18`. The finite-source bound, triangle diagram, thinning, improved
moments, rank recursion, and final passage from pair decay are supplied internally. -/
theorem claim18_of_invasion_estimates
    (hOccupation : ∀ q : ℝ, CriticalSummability q → InvasionCriticalOccupation)
    (hDensity : ∀ q : ℝ, CriticalSummability q → InvasionPrefixDensity q)
    (hEntrance : ∀ t : ℝ, 2 ≤ t → AdmissibleMomentExponent t → InvasionEntranceEstimates t)
    (hEquality : ∀ᵐ ω ∂WP2.law dd, WP2.forest ω = WP2.wired ω)
    (hMeeting : MSF.Highdim.ForestMeetingInput) : claim18 := by
  intro q hq₁ hq₂ hqsum
  have hq : CriticalSummability q := ⟨hq₁, hq₂, hqsum⟩
  have hcap := invasion_capacity_tail_of_density hq (hDensity q hq)
  have himproved (t : ℝ) (ht : 2 < t) := invasion_moments_of_capacity hq hcap ht
  have hSquare := invasion_square_of_entrance hq (fun t ht => hEntrance t ht.le (himproved t ht))
  have hTrees := invasion_many_trees_of_meeting hMeeting hSquare
  refine ⟨invasion_triangle hq, ?_, finiteSource_initialMoment hq, hcap, himproved, ?_, hSquare,
    hEquality.and hTrees⟩
  · obtain ⟨C₁, c₁, h₀, hC₁, hc₁, hh₀, hpc, htail⟩ := finiteSource_transfer hq
    obtain ⟨c₂, hc₂, hcard⟩ := prefix_tauCapacity_lower hq
    have hh₁ : h₀ ≤ 1 := by linarith only [hpc, source_pc_pos]
    obtain ⟨C₂, hC₂, hocc⟩ := invasion_occupation_of_critical hh₁ hpc (hOccupation q hq)
    let C := max C₁ C₂
    let c := min c₁ c₂
    have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
    refine ⟨C, c, h₀, hC, lt_min hc₁ hc₂, hh₀, hpc, ?_, ?_, ?_⟩
    · intro h hh n hn M hM
      let a := min (h ^ 2 * M) (h * M ^ (2 - q))
      have ha : 0 ≤ a := le_min (mul_nonneg (sq_nonneg _) hM.le)
        (mul_nonneg hh.1.le (Real.rpow_nonneg hM.le _))
      refine (htail h hh n hn M hM).trans (add_le_add ?_ le_rfl)
      exact mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ha))
        (Real.exp_nonneg _) hC.le
    · intro ω n
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hcard ω n)
    · intro o y w j hw
      obtain ⟨hCrit, hNear⟩ := hocc o y w j hw
      have hB : ENNReal.ofReal (C₂ ^ j * j.factorial) ≤ ENNReal.ofReal (C ^ j * j.factorial) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hC₂.le (le_max_right _ _) _) (Nat.cast_nonneg _))
      exact ⟨hCrit.trans hB, fun h hh => (hNear h hh).trans hB⟩
  · intro t ht hm v hv
    have ht₁ : 1 < t := (by norm_num : (1 : ℝ) < 2).trans_le ht
    by_cases h : 1 - 1 / q < 1 / t
    · exact (invasion_rank_of_entrance hq ht₁ h (hEntrance t ht hm)).2 v hv
    · have hprod : 1 ≤ t * (1 - 1 / q) := by
        rw [mul_comm]
        exact (div_le_iff₀ (zero_lt_one.trans ht₁)).mp (le_of_not_gt h)
      have hv₀ : v < 0 := hv.trans_le (sub_nonpos.mpr hprod)
      let : IsProbabilityMeasure (WP2.law dd) := by unfold WP2.law; infer_instance
      refine ⟨1, zero_lt_one, fun j hj => ?_⟩
      have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast hj
      have hs : {x : Site dd | 1 * (j : ℝ) ^ (-v) < WP2.g dd x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hle : 1 ≤ 1 * (j : ℝ) ^ (-v) := by
          rw [one_mul]
          exact Real.one_le_rpow hj₁ (neg_nonneg.mpr hv₀.le)
        exact (not_lt_of_ge ((show WP2.g dd x ≤ 1 from measureReal_le_one).trans hle)) hx
      rw [hs, Set.encard_empty]
      exact_mod_cast (show 0 < j from hj)

end MSF10
