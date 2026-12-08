import MSF10.InitialPoint
import MSF10.BootstrapContinuity

/-! The setup proposition and the initial weighted Green identities for the dimension-ten bootstrap. -/

noncomputable section

namespace MSF10

open Set MeasureTheory
open WP2 (Site)
open scoped Classical ENNReal

/-- [PROVED] The setup proposition with the left endpoint in the subcritical
probability interval. Each tested prefix meets the first-exit improvement premise. -/
theorem claim01_proved : claim01 := by
  refine ⟨rfl, ?_⟩
  intro a b g g' c c' ha _ _ _ hg hc hg' hc' hstep
  apply bootstrap_first_exit (claim02_proved subcriticalSharpnessInput_proved) ha hg hc hg' hc'
  intro t ht hgood
  refine hstep t (fun s hs => ?_) ht.1.1 hgood
  exact ⟨⟨hs.1, hs.2.trans ht.1.2⟩, ha.trans hs.1, hs.2.trans_lt ht.2.2⟩

open private unitSteps mem_unitSteps unitStep_iff_signed Jpow_bounds from MSF10.Subcritical
open private conv_comm conv_delta_left conv_nonneg cpow_one econv econv_comm econv_assoc econv_tsum_left
  cpowG_eq_greenSeries cpowG_nonneg greenSeries greenSeries_zero greenSeries_summable
  summable_of_econv_ne_top Jpow_econv_add J_nonneg J_summable cpow_summable cpow_fourier
  fourier_J_eq stepSymbol_eq abs_stepSymbol_le_one abs_stepSymbol_ae_lt_one
  stepSymbol_continuous torusMeasure_eq
  greenMajorantTerm greenMajorant_tsum_integrable from MSF10.OdeBlock
open private normsq_nonneg Jpow_eq_cpow inverseFourier_real_eq integrable_cos_mul greenIntegral_cos
  from MSF10.Continuation
open private continuous_integrable_box from MSF10.PolygonBudget
open private greenShellSup from MSF10.Statements

private abbrev Walk (t : ℕ) := Fin t → ↥(unitSteps dd)

private def walkEnd {t : ℕ} (w : Walk t) : Site dd := ∑ i, (w i).val

private def walkWeight {t : ℕ} (x : Site dd) (w : Walk t) : ℝ :=
  if walkEnd w = x then (1 / 20) ^ t else 0

private def walkMass (t : ℕ) (x : Site dd) : ℝ := ∑ w : Walk t, walkWeight x w

private theorem walkEnd_append {m n : ℕ} (u : Walk m) (v : Walk n) :
    walkEnd (Fin.append u v) = walkEnd u + walkEnd v := by
  simp [walkEnd, Fin.sum_univ_add]

private theorem walkWeight_append {m n : ℕ} (u : Walk m) (v : Walk n) (x : Site dd) :
    walkWeight x (Fin.append u v) = walkWeight (walkEnd u) u * walkWeight (x - walkEnd u) v := by
  have he : walkEnd u + walkEnd v = x ↔ walkEnd v = x - walkEnd u := by
    rw [add_comm, eq_sub_iff_add_eq]
  simp only [walkWeight, walkEnd_append, he, ite_true]
  split <;> simp [pow_add]

private theorem walk_split_sum (m n : ℕ) (x : Site dd) (f : Site dd → ℝ) :
    (∑ w : Walk (m + n), walkWeight x w * f (walkEnd (w ∘ Fin.castAdd n))) =
      ∑' y, walkMass n (x - y) * (f y * walkMass m y) := by
  have hsum (u : Walk m) :
      Summable (fun y => walkMass n (x - y) * (f y * walkWeight y u)) := by
    refine summable_of_ne_finset_zero (s := {walkEnd u}) fun y hy => ?_
    simp only [Finset.mem_singleton] at hy
    simp [walkWeight, Ne.symm hy]
  calc
    _ = ∑ u : Walk m, ∑ v : Walk n,
          walkWeight (walkEnd u) u * walkWeight (x - walkEnd u) v * f (walkEnd u) := by
        rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        change walkWeight x (Fin.append u v) *
          f (walkEnd ((Fin.append u v) ∘ Fin.castAdd n)) = _
        rw [walkWeight_append]
        simp only [Function.comp_def, Fin.append_left]
    _ = ∑ u : Walk m, walkMass n (x - walkEnd u) * (f (walkEnd u) * walkWeight (walkEnd u) u) := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [walkMass, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ u : Walk m, ∑' y, walkMass n (x - y) * (f y * walkWeight y u) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [tsum_eq_single (walkEnd u)]
        intro y hy
        simp [walkWeight, Ne.symm hy]
    _ = _ := by
        rw [← Summable.tsum_finsetSum (fun u _ => hsum u)]
        simp only [walkMass, Finset.mul_sum]

private theorem walkMass_one : walkMass 1 = J := by
  funext x
  rw [walkMass, ← (Equiv.funUnique (Fin 1) ↥(unitSteps dd)).symm.sum_comp]
  by_cases hx : x ∈ unitSteps dd
  · have hstep : MSF.Highdim.spreadAdj 1 (0 : Site dd) x := mem_unitSteps.mp hx
    rw [Finset.sum_eq_single (⟨x, hx⟩ : ↥(unitSteps dd))]
    · simp [walkWeight, walkEnd, J, hstep]
    · intro u _ hu
      have hne : u.val ≠ x := fun he => hu (Subtype.ext he)
      simp [walkWeight, walkEnd, hne]
    · simp
  · have hne (u : ↥(unitSteps dd)) : u.val ≠ x := fun he => hx (he ▸ u.property)
    have hn : ¬MSF.Highdim.spreadAdj 1 (0 : Site dd) x := fun ha => hx (mem_unitSteps.mpr ha)
    simp [walkWeight, walkEnd, hne, J, hn]

private theorem walkMass_eq (n : ℕ) : walkMass n = Jpow n := by
  induction n with
  | zero =>
    funext x
    let : Unique (Walk 0) := ⟨⟨fun i => Fin.elim0 i⟩, fun _ => funext (fun i => Fin.elim0 i)⟩
    simp [walkMass, walkWeight, walkEnd, Jpow, eq_comm]
  | succ n ih =>
    funext x
    have he := walk_split_sum n 1 x (fun _ => 1)
    rw [Jpow, conv_comm]
    simp only [one_mul, mul_one, walkMass_one, ih] at he
    exact he

private def walkPrefix {t : ℕ} (w : Walk t) (j : ℕ) : Site dd :=
  ∑ i : Fin t, if i.val < j then (w i).val else 0

private theorem walkPrefix_append {m n : ℕ} (w : Walk (m + n)) :
    walkPrefix w m = walkEnd (w ∘ Fin.castAdd n) := by
  rw [walkPrefix, Fin.sum_univ_add, walkEnd]
  simp [Fin.val_castAdd, Fin.val_natAdd]

private theorem walkPrefix_moment (t j : ℕ) (hj : j ≤ t) (x : Site dd) :
    (∑ w : Walk t, walkWeight x w * normsq (walkPrefix w j)) =
      conv (Jpow (t - j)) (fun y => normsq y * Jpow j y) x := by
  have ht : t = j + (t - j) := by omega
  generalize h : t - j = n at *
  subst t
  simp only [walkPrefix_append]
  simpa only [conv, walkMass_eq] using walk_split_sum j n x normsq

private def latticeDot (a b : Site dd) : ℝ := ∑ k, (a k : ℝ) * (b k : ℝ)

private theorem dot_sum_left {ι : Type*} (s : Finset ι) (a : ι → Site dd) (b : Site dd) :
    latticeDot (∑ i ∈ s, a i) b = ∑ i ∈ s, latticeDot (a i) b := by
  simp only [latticeDot, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dot_sum_right {ι : Type*} (s : Finset ι) (a : Site dd) (b : ι → Site dd) :
    latticeDot a (∑ i ∈ s, b i) = ∑ i ∈ s, latticeDot a (b i) := by
  simp only [latticeDot, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem step_dot_self (a : ↥(unitSteps dd)) : latticeDot a.val a.val = 1 := by
  obtain ⟨i, z, hz, he⟩ := unitStep_iff_signed.mp (mem_unitSteps.mp a.property)
  have hs : latticeDot (Pi.single i z) (Pi.single i z) = (z : ℝ) * z := by
    rw [latticeDot, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp
  rw [he, hs]
  rcases hz with rfl | rfl <;> norm_num

private def walkCross {t : ℕ} (x : Site dd) (i j : Fin t) : ℝ :=
  ∑ w : Walk t, walkWeight x w * latticeDot (w i).val (w j).val

private theorem walkCross_diagonal {t : ℕ} (x : Site dd) (i : Fin t) :
    walkCross x i i = Jpow t x := by
  rw [← walkMass_eq]
  simp only [walkCross, step_dot_self, mul_one, walkMass]

private theorem walkCross_perm {t : ℕ} (x : Site dd) (e : Equiv.Perm (Fin t)) (i j : Fin t) :
    walkCross x (e i) (e j) = walkCross x i j := by
  let E : Walk t ≃ Walk t := Equiv.arrowCongr e.symm (Equiv.refl _)
  have he (w : Walk t) (i : Fin t) : E w i = w (e i) := by simp [E]
  have hw (w : Walk t) : walkWeight x (E w) = walkWeight x w := by
    have hend : walkEnd (E w) = walkEnd w := by
      simpa only [walkEnd, he] using Equiv.sum_comp e (fun i => (w i).val)
    rw [walkWeight, hend, ← walkWeight]
  unfold walkCross
  conv_rhs => rw [← E.sum_comp]
  simp only [he, hw]

private theorem walkCross_constant (t : ℕ) (x : Site dd) :
    ∃ D : ℝ, ∀ i j : Fin t, i ≠ j → walkCross x i j = D := by
  by_cases h : ∃ a b : Fin t, a ≠ b
  · obtain ⟨a, b, hab⟩ := h
    refine ⟨walkCross x a b, fun i j hij => ?_⟩
    let s := Equiv.swap a i
    have hsa : s a = i := Equiv.swap_apply_left a i
    have hsj : s b ≠ i := fun h => hab (s.injective (hsa.trans h.symm))
    let e := s.trans (Equiv.swap (s b) j)
    have hea : e a = i := by
      rw [Equiv.trans_apply, hsa, Equiv.swap_apply_of_ne_of_ne hsj.symm hij]
    have heb : e b = j := Equiv.swap_apply_left (s b) j
    simpa only [hea, heb] using walkCross_perm x e a b
  · exact ⟨0, fun i j hij => (h ⟨i, j, hij⟩).elim⟩

private theorem walkPrefix_polynomial {t : ℕ} (x : Site dd) {D : ℝ}
    (hD : ∀ i j : Fin t, i ≠ j → walkCross x i j = D) (j : ℕ) (hj : j ≤ t) :
    (∑ w : Walk t, walkWeight x w * normsq (walkPrefix w j)) =
      (j : ℝ) * Jpow t x + (j : ℝ) * ((j : ℝ) - 1) * D := by
  let s := (Finset.univ : Finset (Fin t)).filter (fun i => i.val < j)
  have hs : s.card = j := Fin.card_filter_val_lt.trans (min_eq_right hj)
  have he (w : Walk t) :
      normsq (walkPrefix w j) = ∑ i ∈ s, ∑ k ∈ s, latticeDot (w i).val (w k).val := by
    have hp : walkPrefix w j = ∑ i ∈ s, (w i).val := by simp [walkPrefix, s, Finset.sum_filter]
    rw [hp]
    calc
      normsq (∑ i ∈ s, (w i).val) = latticeDot (∑ i ∈ s, (w i).val) (∑ i ∈ s, (w i).val) := by
        simp only [normsq, latticeDot, pow_two]
      _ = _ := by
        simp only [dot_sum_left, dot_sum_right]
        exact Finset.sum_comm
  have hi (i : Fin t) (hi : i ∈ s) :
      (∑ k ∈ s, walkCross x i k) = Jpow t x + ((j : ℝ) - 1) * D := by
    rw [← Finset.sum_erase_add _ _ hi, walkCross_diagonal]
    have hcard : ((s.erase i).card : ℝ) = (j : ℝ) - 1 := by
      have h : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub h, hs, Nat.cast_one]
    rw [Finset.sum_congr rfl (fun k hk =>
      hD i k (Finset.ne_of_mem_erase hk).symm), Finset.sum_const, nsmul_eq_mul, hcard, add_comm]
  calc
    _ = ∑ i ∈ s, ∑ k ∈ s, walkCross x i k := by
      simp only [he, Finset.mul_sum, walkCross]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul, hs]
      ring

private theorem sum_prefix_polynomial (t : ℕ) (P D : ℝ) :
    (∑ j ∈ Finset.range (t + 1), ((j : ℝ) * P + (j : ℝ) * ((j : ℝ) - 1) * D)) =
      ((t : ℝ) + 1) / 6 * ((t : ℝ) * P + 2 * ((t : ℝ) * P + (t : ℝ) * ((t : ℝ) - 1) * D)) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- [PROVED] The endpoint-weighted sum of the squared positions of a length-`t` simple walk.
Dividing by `Jpow t x` at a reachable endpoint gives the conditional expectation.
Permuting the increments fixes the endpoint and their common path weight. -/
theorem walk_exchangeable_second_moment (t : ℕ) (x : Site dd) :
    (∑ j ∈ Finset.range (t + 1),
      conv (Jpow (t - j)) (fun y => normsq y * Jpow j y) x) =
        (((t : ℝ) + 1) * ((t : ℝ) + 2 * normsq x) / 6) * Jpow t x := by
  obtain ⟨D, hD⟩ := walkCross_constant t x
  have hfull :
      normsq x * Jpow t x = (t : ℝ) * Jpow t x + (t : ℝ) * ((t : ℝ) - 1) * D := by
    rw [← walkPrefix_polynomial x hD t le_rfl, ← walkMass_eq, walkMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [walkPrefix, Fin.isLt, ite_true]
    change normsq x * walkWeight x w = walkWeight x w * normsq (walkEnd w)
    by_cases hw : walkEnd w = x <;> simp [walkWeight, hw, mul_comm]
  calc
    _ = ∑ j ∈ Finset.range (t + 1), ((j : ℝ) * Jpow t x + (j : ℝ) * ((j : ℝ) - 1) * D) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← walkPrefix_moment t j hle x, walkPrefix_polynomial x hD j hle]
    _ = _ := by rw [sum_prefix_polynomial, ← hfull]; ring

/-- [PROVED] The conditional expected sum of squared positions at a reachable endpoint.
The numerator is the same walk moment restricted to paths ending at `x`. -/
theorem walk_conditional_second_moment (t : ℕ) (x : Site dd) (hx : 0 < Jpow t x) :
    (∑ j ∈ Finset.range (t + 1),
      conv (Jpow (t - j)) (fun y => normsq y * Jpow j y) x) / Jpow t x =
        ((t : ℝ) + 1) * ((t : ℝ) + 2 * normsq x) / 6 := by
  rw [walk_exchangeable_second_moment, mul_div_cancel_right₀ _ hx.ne']

private theorem summable_mul_Jpow (f : Site dd → ℝ) (n : ℕ) :
    Summable (fun y => f y * Jpow n y) := by
  refine summable_of_ne_finset_zero (s := Finset.univ.image (walkEnd (t := n))) fun y hy => ?_
  have h (w : Walk n) : walkEnd w ≠ y :=
    fun he => hy (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, he⟩)
  simp [← walkMass_eq, walkMass, walkWeight, h]

private theorem econv_tsum_right {ι : Type*} (f : Site dd → ℝ≥0∞)
    (g : ι → Site dd → ℝ≥0∞) (x : Site dd) :
    econv f (fun y => ∑' i, g i y) x = ∑' i, econv f (g i) x := by
  rw [econv_comm, econv_tsum_left]
  exact tsum_congr fun i => congrFun (econv_comm (g i) f) x

private theorem econv_ofReal_apply {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : Site dd) (hs : Summable (fun y => f (x - y) * g y)) :
    econv (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) x = ENNReal.ofReal (conv f g x) := by
  rw [conv, ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (hf _) (hg _)) hs]
  simp only [econv, Function.comp_apply, ENNReal.ofReal_mul (hf _)]

private def weightedGreen (x : Site dd) : ℝ := normsq x * G x

private theorem Jpow_nonneg (n : ℕ) (x : Site dd) : 0 ≤ Jpow n x := (Jpow_bounds n x).1

private theorem G_nonneg (x : Site dd) : 0 ≤ G x := tsum_nonneg fun n => Jpow_nonneg n x

private theorem weightedGreen_nonneg (x : Site dd) : 0 ≤ weightedGreen x :=
  mul_nonneg (normsq_nonneg x) (G_nonneg x)

private def walkMomentTerm (x : Site dd) (t : ℕ) : ℝ :=
  (((t : ℝ) + 1) * ((t : ℝ) + 2 * normsq x) / 6) * Jpow t x

private theorem walkMomentTerm_nonneg (x : Site dd) (t : ℕ) : 0 ≤ walkMomentTerm x t := by
  unfold walkMomentTerm
  positivity [normsq_nonneg x, Jpow_nonneg t x]

private theorem weightedGreen_econv_series (x : Site dd) :
    econv (ENNReal.ofReal ∘ G) (ENNReal.ofReal ∘ weightedGreen) x =
      ∑' t, ENNReal.ofReal (walkMomentTerm x t) := by
  have hG : ENNReal.ofReal ∘ G = fun z => ∑' n, ENNReal.ofReal (Jpow n z) := by
    rw [← greenSeries_zero]
    funext z
    simp [greenSeries]
  have hW : ENNReal.ofReal ∘ weightedGreen = fun z =>
      ∑' n, ENNReal.ofReal (normsq z * Jpow n z) := by
    funext z
    simp only [Function.comp_apply, weightedGreen, ENNReal.ofReal_mul (normsq_nonneg z)]
    rw [show ENNReal.ofReal (G z) = _ from congrFun hG z, ENNReal.tsum_mul_left]
  rw [hW, econv_tsum_right, hG]
  simp_rw [econv_tsum_left]
  rw [← ENNReal.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq,
    ENNReal.tsum_sigma']
  refine tsum_congr fun t => ?_
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk, tsum_fintype]
  have he (j k : ℕ) :
      econv (fun y => ENNReal.ofReal (Jpow k y)) (fun y => ENNReal.ofReal (normsq y * Jpow j y)) x =
        ENNReal.ofReal (conv (Jpow k) (fun y => normsq y * Jpow j y) x) :=
    econv_ofReal_apply (Jpow_nonneg k) (fun y => mul_nonneg (normsq_nonneg y) (Jpow_nonneg j y)) x
      (by simpa only [mul_assoc] using summable_mul_Jpow (fun y => Jpow k (x - y) * normsq y) j)
  simp_rw [he]
  let f (p : ℕ × ℕ) := ENNReal.ofReal (conv (Jpow p.2) (fun y => normsq y * Jpow p.1 y) x)
  change (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal t).attach, f p.val) = _
  rw [Finset.sum_attach _ f, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f (j, k))]
  dsimp only [f]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · exact congrArg ENNReal.ofReal (walk_exchangeable_second_moment t x)
  · exact fun _ _ => tsum_nonneg fun y =>
      mul_nonneg (Jpow_nonneg _ _) (mul_nonneg (normsq_nonneg y) (Jpow_nonneg _ y))

private theorem choose_two_real (t : ℕ) :
    ((t + 2).choose 2 : ℝ) = ((t : ℝ) + 2) * ((t : ℝ) + 1) / 2 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show (t + 1 + 2).choose 2 = (t + 2).choose 1 + (t + 2).choose 2 from Nat.choose_succ_succ _ _,
      Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

private theorem walkMomentTerm_eq (x : Site dd) (t : ℕ) :
    walkMomentTerm x t = (((t + 2).choose 2 : ℝ) * Jpow t x +
      (normsq x - 1) * (((t + 1).choose 1 : ℝ) * Jpow t x)) / 3 := by
  rw [walkMomentTerm, choose_two_real, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  ring

private theorem summable_walkMomentTerm (x : Site dd) : Summable (walkMomentTerm x) :=
  (((greenSeries_summable 2 (by decide) x).add
      ((greenSeries_summable 1 (by decide) x).mul_left (normsq x - 1))).div_const 3).congr
    (fun t => (walkMomentTerm_eq x t).symm)

private theorem cpowG_tsum (j : ℕ) (hj : j ≤ 3) (x : Site dd) :
    cpow G (j + 1) x = ∑' t : ℕ, ((t + j).choose j : ℝ) * Jpow t x := by
  have he := congrFun (cpowG_eq_greenSeries j hj) x
  have hn (t : ℕ) : 0 ≤ ((t + j).choose j : ℝ) * Jpow t x :=
    mul_nonneg (Nat.cast_nonneg _) (Jpow_nonneg t x)
  rw [← ENNReal.ofReal_eq_ofReal_iff (cpowG_nonneg _ x) (tsum_nonneg hn),
    ENNReal.ofReal_tsum_of_nonneg hn (greenSeries_summable j hj x)]
  simpa only [Function.comp_apply, greenSeries, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using he

/-- [PROVED] The second unshifted Green identity in manuscript line 88.
The coefficients of the length series are the two binomial convolution coefficients. -/
theorem greenWeighted_one_zero (x : Site dd) :
    greenWeighted 1 0 x = (cpow G 3 x + (normsq x - 1) * cpow G 2 x) / 3 := by
  have hs : econv (ENNReal.ofReal ∘ G) (ENNReal.ofReal ∘ weightedGreen) x =
      ENNReal.ofReal (∑' t, walkMomentTerm x t) := by
    rw [weightedGreen_econv_series, ENNReal.ofReal_tsum_of_nonneg (walkMomentTerm_nonneg x)
      (summable_walkMomentTerm x)]
  have hsum := summable_of_econv_ne_top G_nonneg weightedGreen_nonneg (hs.trans_ne ENNReal.ofReal_ne_top)
  have he := (econv_ofReal_apply G_nonneg weightedGreen_nonneg x hsum).symm.trans hs
  have hEq := (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun y => mul_nonneg (G_nonneg (x - y)) (weightedGreen_nonneg y))
    (tsum_nonneg (walkMomentTerm_nonneg x))).mp he
  rw [greenWeighted, cpow_one, conv_comm G (Jpow 0), conv_delta_left]
  change conv G weightedGreen x = _
  change conv G weightedGreen x = _ at hEq
  rw [hEq, cpowG_tsum 2 (by decide), cpowG_tsum 1 (by decide)]
  simp_rw [walkMomentTerm_eq]
  rw [tsum_div_const, (greenSeries_summable 2 (by decide) x).tsum_add
    ((greenSeries_summable 1 (by decide) x).mul_left _), tsum_mul_left]

private theorem econv_Jpow_right {f : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (l : ℕ) :
    econv (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ Jpow l) =
      ENNReal.ofReal ∘ conv f (Jpow l) :=
  funext fun x => econv_ofReal_apply hf (Jpow_nonneg l) x (summable_mul_Jpow _ l)

private theorem greenWeighted_nonneg (n l : ℕ) :
    ∀ x, 0 ≤ greenWeighted n l x :=
  conv_nonneg (conv_nonneg (cpowG_nonneg n) (Jpow_nonneg l)) weightedGreen_nonneg

private theorem econv_greenWeighted_zero {n : ℕ} (hn : n ≤ 1) :
    econv (ENNReal.ofReal ∘ cpow G n) (ENNReal.ofReal ∘ weightedGreen) =
      ENNReal.ofReal ∘ greenWeighted n 0 := by
  have hconv : conv (cpow G n) (Jpow 0) = cpow G n := by rw [conv_comm, conv_delta_left]
  funext x
  change _ = ENNReal.ofReal (conv (conv (cpow G n) (Jpow 0)) weightedGreen x)
  rw [hconv]
  refine econv_ofReal_apply (cpowG_nonneg n) weightedGreen_nonneg x ?_
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · refine summable_of_ne_finset_zero (s := {x}) fun y hy => ?_
    simp only [Finset.mem_singleton] at hy
    simp [cpow, sub_eq_zero, Ne.symm hy]
  · rw [cpow_one]
    apply summable_of_econv_ne_top G_nonneg weightedGreen_nonneg
    rw [weightedGreen_econv_series,
      ← ENNReal.ofReal_tsum_of_nonneg (walkMomentTerm_nonneg x) (summable_walkMomentTerm x)]
    exact ENNReal.ofReal_ne_top

private theorem econv_greenWeighted_shift {n : ℕ} (hn : n ≤ 1) (l : ℕ) :
    econv (ENNReal.ofReal ∘ conv (cpow G n) (Jpow l)) (ENNReal.ofReal ∘ weightedGreen) =
      ENNReal.ofReal ∘ conv (Jpow l) (greenWeighted n 0) := by
  rw [← econv_Jpow_right (cpowG_nonneg n), econv_comm (ENNReal.ofReal ∘ cpow G n),
    econv_assoc, econv_greenWeighted_zero hn, econv_comm (ENNReal.ofReal ∘ Jpow l),
    econv_Jpow_right (greenWeighted_nonneg n 0), conv_comm (greenWeighted n 0)]

private theorem summable_greenWeighted {n : ℕ} (hn : n ≤ 1) (l : ℕ) (x : Site dd) :
    Summable (fun y => conv (cpow G n) (Jpow l) (x - y) * weightedGreen y) :=
  summable_of_econv_ne_top (conv_nonneg (cpowG_nonneg n) (Jpow_nonneg l)) weightedGreen_nonneg
    (by rw [econv_greenWeighted_shift hn]; exact ENNReal.ofReal_ne_top)

/-- [PROVED] Associativity with a finite step kernel gives the shifted Green diagram. -/
theorem greenWeighted_shift {n : ℕ} (hn : n ≤ 1) (l : ℕ) (x : Site dd) :
    greenWeighted n l x = conv (Jpow l) (greenWeighted n 0) x := by
  apply (ENNReal.ofReal_eq_ofReal_iff (greenWeighted_nonneg n l x)
    (conv_nonneg (Jpow_nonneg l) (greenWeighted_nonneg n 0) x)).mp
  change ENNReal.ofReal (conv (conv (cpow G n) (Jpow l)) weightedGreen x) = _
  rw [← econv_ofReal_apply (conv_nonneg (cpowG_nonneg n) (Jpow_nonneg l)) weightedGreen_nonneg
    x (summable_greenWeighted hn l x), econv_greenWeighted_shift hn]
  rfl

private theorem conv_mono_of_summable {f g F H : Site dd → ℝ} (x : Site dd)
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (hF : f ≤ F) (hH : g ≤ H) (hs : Summable (fun y => F (x - y) * H y)) :
    conv f g x ≤ conv F H x := by
  have hle (y : Site dd) := mul_le_mul (hF (x - y)) (hH y) (hg y) ((hf _).trans (hF _))
  have hfSum := hs.of_nonneg_of_le (fun y => mul_nonneg (hf (x - y)) (hg y)) hle
  exact hfSum.tsum_le_tsum hle hs

/-- [PROVED] The positive convolution comparison at the starting parameter, in line 86. -/
theorem initialWeight_le_green {n : ℕ} (hn : n ≤ 1) (l : ℕ) (x : Site dd) :
    W pTwo n l x ≤ alpha ^ (n + 1) * greenWeighted n l x := by
  have hτ (y : Site dd) : 0 ≤ tau pTwo y := measureReal_nonneg
  have htau := subcrit06_proved.1
  have hpow : cpow (tau pTwo) n ≤ fun y => alpha ^ n * cpow G n y := by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · intro y
      simp [cpow]
    · intro y
      simpa only [cpow_one, pow_one] using htau y
  have hpow_nonneg : ∀ y, 0 ≤ cpow (tau pTwo) n y := by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · intro y
      simp only [cpow]
      split <;> norm_num
    · simpa only [cpow_one] using hτ
  have hV : V pTwo n l ≤ fun y => alpha ^ n * conv (cpow G n) (Jpow l) y := by
    intro y
    have h := conv_mono_of_summable y hpow_nonneg (Jpow_nonneg l) hpow le_rfl
      (summable_mul_Jpow (fun z => alpha ^ n * cpow G n (y - z)) l)
    simpa only [V, conv, mul_assoc, tsum_mul_left] using h
  have hW : w2 pTwo ≤ fun y => alpha * weightedGreen y := by
    intro y
    simpa only [w2, weightedGreen, mul_left_comm] using
      mul_le_mul_of_nonneg_left (htau y) (normsq_nonneg y)
  have hterm (y : Site dd) :
      (alpha ^ n * conv (cpow G n) (Jpow l) (x - y)) * (alpha * weightedGreen y) =
        alpha ^ (n + 1) * (conv (cpow G n) (Jpow l) (x - y) * weightedGreen y) := by
    rw [pow_succ]
    ring
  have hs : Summable (fun y =>
      (alpha ^ n * conv (cpow G n) (Jpow l) (x - y)) * (alpha * weightedGreen y)) :=
    ((summable_greenWeighted hn l x).mul_left _).congr (fun y => (hterm y).symm)
  have h := conv_mono_of_summable x (conv_nonneg hpow_nonneg (Jpow_nonneg l))
    (fun y => mul_nonneg (normsq_nonneg y) (hτ y)) hV hW hs
  change W pTwo n l x ≤ ∑' y, (alpha ^ n * conv (cpow G n) (Jpow l) (x - y)) *
    (alpha * weightedGreen y) at h
  simp_rw [hterm, tsum_mul_left] at h
  exact h

private theorem initial_offOrigin_le {n l : ℕ} (hn : n ≤ 1) {M : ℝ}
    (h : ∀ x : Site dd, x ≠ 0 → alpha ^ (n + 1) * greenWeighted n l x ≤ M) :
    offOriginSup (W pTwo n l) ≤ M := by
  have hne : eOne ≠ (0 : Site dd) := by
    intro he
    simpa [eOne, basisSite] using congrFun he (0 : Fin dd)
  refine csSup_le ⟨_, eOne, hne, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (initialWeight_le_green hn l x).trans (h x hx)

/-- [PROVED] The tight scaled Green enclosures transfer to the six percolation slots. -/
theorem initial_box_tight_caps (cert : NumericCertificate) :
    ∀ i, box pTwo i ≤ tightInitialWeightCaps i := by
  obtain ⟨hroot, hoff⟩ := cert.initial_tight_caps
  intro i
  fin_cases i
  · exact (initialWeight_le_green (n := 1) le_rfl 6 0).trans hroot.le
  · change offOriginSup (W pTwo 0 0) ≤ tightInitialWeightCaps 1
    exact initial_offOrigin_le (n := 0) (l := 0) (by decide) fun x hx => by
      rw [zero_add, pow_one]
      exact (hoff x hx).1.le
  · exact initial_offOrigin_le (n := 1) (l := 0) le_rfl fun x hx => (hoff x hx).2.1.le
  · exact initial_offOrigin_le (n := 1) (l := 1) le_rfl fun x hx => (hoff x hx).2.2.1.le
  · exact initial_offOrigin_le (n := 1) (l := 2) le_rfl fun x hx => (hoff x hx).2.2.2.1.le
  · exact initial_offOrigin_le (n := 1) (l := 3) le_rfl fun x hx => (hoff x hx).2.2.2.2.le

private theorem choose_geometric (j : ℕ) {s : ℝ} (hs : |s| < 1) :
    HasSum (fun t : ℕ => ((t + j).choose j : ℝ) * s ^ t) ((1 - s)⁻¹ ^ (j + 1)) := by
  rw [inv_pow, ← one_div]
  exact hasSum_choose_mul_geometric_of_norm_lt_one j (by rwa [Real.norm_eq_abs])

private theorem step_inversion (l : ℕ) (x : Site dd) :
    torusIntegral (fun k => stepSymbol k ^ l * Real.cos (phase k x)) = Jpow l x := by
  obtain ⟨hl, hl₀⟩ := cpow_summable J_summable J_nonneg l
  have he (k : Frequency) : fourier (fun y => (cpow J l y : ℂ)) k =
      ((stepSymbol k ^ l : ℝ) : ℂ) := by
    rw [cpow_fourier J_summable J_nonneg, fourier_J_eq, stepSymbol_eq, Complex.ofReal_pow]
  obtain ⟨hi, hcoeff⟩ := fourierInversion (fun y => (cpow J l y : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_of_nonneg (hl₀ _)] using hl)
  rw [funext he] at hi hcoeff
  have hi' : Integrable (fun k => stepSymbol k ^ l) torusMeasure := by
    simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hi.re
  rw [← inverseFourier_real_eq _ hi', hcoeff, Complex.ofReal_re, ← Jpow_eq_cpow]

private theorem walk_fourier_majorant {j : ℕ} (hj : j ≤ 3) :
    ∀ᵐ k ∂torusMeasure, ∀ s : Finset ℕ,
      (∑ t ∈ s, ((t + j).choose j : ℝ) * |stepSymbol k| ^ t) ≤
        16 * ∑' t, greenMajorantTerm t k := by
  filter_upwards [abs_stepSymbol_ae_lt_one] with k hk s
  let a := |stepSymbol k|
  have ha : 0 ≤ a := abs_nonneg _
  have h₁ : 0 < 1 - a := sub_pos.mpr hk
  have h₂ : 0 < 1 - stepSymbol k ^ 2 := by rw [← sq_abs]; nlinarith
  have hA := choose_geometric j (by rwa [abs_of_nonneg ha] : |a| < 1)
  have hB := choose_geometric 3
    (show |stepSymbol k ^ 2| < 1 by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith)
  have hle : (1 - a)⁻¹ ≤ 2 * (1 - stepSymbol k ^ 2)⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ h₁ h₂, ← sq_abs]
    change 1 * (1 - a ^ 2) ≤ 2 * (1 - a)
    nlinarith [sq_nonneg (1 - a)]
  have hinv : 1 ≤ (1 - a)⁻¹ := by
    rw [← one_div, le_div_iff₀ h₁]
    linarith
  calc
    _ ≤ (1 - a)⁻¹ ^ (j + 1) := hA.tsum_eq ▸
      hA.summable.sum_le_tsum s (fun _ _ => by positivity)
    _ ≤ (1 - a)⁻¹ ^ 4 := pow_le_pow_right₀ hinv (by omega)
    _ ≤ (2 * (1 - stepSymbol k ^ 2)⁻¹) ^ 4 :=
      pow_le_pow_left₀ (inv_nonneg.mpr h₁.le) hle _
    _ = _ := by
      rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num]
      exact congrArg (16 * ·) hB.tsum_eq.symm

private theorem greenIntegral_walk_series (j l : ℕ) (hj : j ≤ 3) (x : Site dd) :
    Summable (fun t : ℕ => ((t + j).choose j : ℝ) * Jpow (t + l) x) ∧
      greenIntegral (j + 1) l x = ∑' t : ℕ, ((t + j).choose j : ℝ) * Jpow (t + l) x := by
  let T (t : ℕ) (k : Frequency) := ((t + j).choose j : ℝ) * stepSymbol k ^ (t + l) * Real.cos (phase k x)
  have hT (t : ℕ) : Integrable (T t) torusMeasure := by
    apply integrable_cos_mul _ x
    rw [torusMeasure_eq]
    exact continuous_integrable_box (continuous_const.mul (stepSymbol_continuous.pow _))
  have hnorm (t : ℕ) (k : Frequency) : ‖T t k‖ ≤ ((t + j).choose j : ℝ) * |stepSymbol k| ^ t := by
    simp only [T, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) (abs_stepSymbol_le_one k)
        (Nat.le_add_right t l)) (Nat.cast_nonneg _))
  have hTA : Summable (fun t => ∫ k, ‖T t k‖ ∂torusMeasure) := by
    refine summable_of_sum_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (c := ∫ k, 16 * ∑' t, greenMajorantTerm t k ∂torusMeasure) fun s => ?_
    rw [← integral_finsetSum s (fun t _ => (hT t).norm)]
    apply integral_mono_ae (integrable_finsetSum s fun t _ => (hT t).norm)
      (greenMajorant_tsum_integrable.const_mul _)
    filter_upwards [walk_fourier_majorant hj] with k hk
    exact (Finset.sum_le_sum fun t _ => hnorm t k).trans (hk s)
  have hcoeff (t : ℕ) : (∫ k, T t k ∂torusMeasure) = ((t + j).choose j : ℝ) * Jpow (t + l) x := by
    simp only [T, mul_assoc, integral_const_mul]
    exact congrArg (((t + j).choose j : ℝ) * ·) (step_inversion (t + l) x)
  have hsum : Summable (fun t => ∫ k, T t k ∂torusMeasure) :=
    Summable.of_norm_bounded hTA (fun _ => norm_integral_le_integral_norm _)
  refine ⟨hsum.congr hcoeff, ?_⟩
  rw [greenIntegral_cos (by omega : j + 1 ≤ 4), torusIntegral]
  calc
    _ = ∫ k, ∑' t, T t k ∂torusMeasure := by
      apply integral_congr_ae
      filter_upwards [abs_stepSymbol_ae_lt_one] with k hk
      rw [greenSymbol, ← (choose_geometric j hk).tsum_eq, ← tsum_mul_right, ← tsum_mul_right]
      exact tsum_congr fun t => by dsimp [T]; rw [pow_add]; ring
    _ = ∑' t, ∫ k, T t k ∂torusMeasure :=
      (integral_tsum_of_summable_integral_norm hT hTA).symm
    _ = _ := tsum_congr hcoeff

/-- [PROVED] The Green integral products through convolution power four are ordinary
walk convolutions. Both representations have the same absolutely convergent length series. -/
theorem greenIntegral_eq_conv (j l : ℕ) (hj : j ≤ 3) (x : Site dd) :
    greenIntegral (j + 1) l x = conv (cpow G (j + 1)) (Jpow l) x := by
  obtain ⟨hs, he⟩ := greenIntegral_walk_series j l hj x
  have hn (t : ℕ) : 0 ≤ ((t + j).choose j : ℝ) * Jpow (t + l) x :=
    mul_nonneg (Nat.cast_nonneg _) (Jpow_nonneg _ x)
  have hscale (t : ℕ) :
      econv (fun z => ((t + j).choose j : ℝ≥0∞) * ENNReal.ofReal (Jpow t z))
        (ENNReal.ofReal ∘ Jpow l) x =
      ((t + j).choose j : ℝ≥0∞) * econv (ENNReal.ofReal ∘ Jpow t) (ENNReal.ofReal ∘ Jpow l) x := by
    simp only [econv, Function.comp_apply, mul_assoc, ENNReal.tsum_mul_left]
  rw [he]
  apply (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hn)
    (conv_nonneg (cpowG_nonneg _) (Jpow_nonneg _) x)).mp
  calc
    _ = ∑' t : ℕ, ((t + j).choose j : ℝ≥0∞) * ENNReal.ofReal (Jpow (t + l) x) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hn hs]
      simp only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = econv (greenSeries j) (ENNReal.ofReal ∘ Jpow l) x := by
      rw [show greenSeries j = (fun z => ∑' t : ℕ,
        ((t + j).choose j : ℝ≥0∞) * ENNReal.ofReal (Jpow t z)) from rfl, econv_tsum_left]
      refine tsum_congr fun t => ?_
      rw [hscale, Jpow_econv_add]
      rfl
    _ = _ := by
      rw [← cpowG_eq_greenSeries j hj]
      exact congrFun (econv_Jpow_right (cpowG_nonneg (j + 1)) l) x

private theorem greenIntegral_eq_cpow {j : ℕ} (hj : j ≤ 3) :
    greenIntegral (j + 1) 0 = cpow G (j + 1) := by
  funext x
  rw [greenIntegral_eq_conv j 0 hj x, conv_comm, conv_delta_left]

private theorem greenIntegral_nonneg {j : ℕ} (hj : j ≤ 3) (l : ℕ) (x : Site dd) :
    0 ≤ greenIntegral (j + 1) l x := by
  rw [greenIntegral_eq_conv j l hj x]
  exact conv_nonneg (cpowG_nonneg _) (Jpow_nonneg l) x

private theorem greenIntegral_le_cpow {j : ℕ} (hj : j ≤ 3) (l : ℕ) (x : Site dd) :
    greenIntegral (j + 1) l x ≤ cpow G (j + 1) x := by
  obtain ⟨hs, he⟩ := greenIntegral_walk_series j l hj x
  have hsum := greenSeries_summable j hj x
  have hshift := hsum.comp_injective (i := fun t => t + l) (add_left_injective l)
  rw [he, cpowG_tsum j hj, ← hsum.sum_add_tsum_nat_add l]
  refine (hs.tsum_le_tsum (fun t => ?_) hshift).trans (le_add_of_nonneg_left ?_)
  · apply mul_le_mul_of_nonneg_right _ (Jpow_nonneg _ x)
    exact_mod_cast Nat.choose_le_choose j (show t + j ≤ t + l + j by omega)
  · exact Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (Jpow_nonneg t x)

private theorem exists_partial_coordinates (u : Fin dd → ℕ) {r : ℕ} (hr : r ≤ ∑ i, u i) :
    ∃ v : Fin dd → ℕ, (∀ i, v i ≤ u i) ∧ (∑ i, v i) = r := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ r ih =>
    obtain ⟨v, hv, hs⟩ := ih (by omega)
    have hex : ∃ i, v i < u i := by
      by_contra! h
      have he : v = u := funext fun i => le_antisymm (hv i) (h i)
      rw [he] at hs
      omega
    obtain ⟨i, hi⟩ := hex
    refine ⟨fun j => v j + if j = i then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simpa using hi
      · simpa [hj] using hv j
    · simp [Finset.sum_add_distrib, hs]

private theorem cpowG_coordinate_mono {j : ℕ} (hj : j ≤ 3) {x y : Site dd}
    (h : ∀ i, (x i).natAbs ≤ (y i).natAbs) : cpow G (j + 1) y ≤ cpow G (j + 1) x := by
  rw [← greenIntegral_eq_cpow hj]
  exact continuation_green_coordinate_mono (by omega) h

private theorem cpowG_le_shell {j r : ℕ} (hj : j ≤ 3) {x : Site dd} (hr : r ≤ latticeL1 x) :
    cpow G (j + 1) x ≤ greenShellSup (j + 1) r := by
  obtain ⟨v, hv, hs⟩ := exists_partial_coordinates (fun i => (x i).natAbs) hr
  let y : Site dd := fun i => v i
  have hr' : latticeL1 y = r := by simpa [latticeL1, y] using hs
  have hxy : ∀ i, (y i).natAbs ≤ (x i).natAbs := by simpa [y] using hv
  have hb : BddAbove (cpow G (j + 1) '' {z | latticeL1 z = r}) := by
    refine ⟨cpow G (j + 1) 0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact cpowG_coordinate_mono hj (fun i => by simp)
  exact (cpowG_coordinate_mono hj hxy).trans (le_csSup hb ⟨y, hr', rfl⟩)

private theorem latticeL1_add_le (x y : Site dd) :
    latticeL1 (x + y) ≤ latticeL1 x + latticeL1 y := by
  simp only [latticeL1, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (x i) (y i)

private theorem latticeL1_two_basis (i : Fin dd) : latticeL1 ((2 : ℕ) • basisSite i) = 2 := by
  unfold latticeL1
  rw [Finset.sum_eq_single i]
  · simp [basisSite, Pi.smul_apply]
  · intro j _ hj
    simp [basisSite, Pi.smul_apply, Pi.single_eq_of_ne hj]
  · simp

private theorem exterior_shift_radius {x : Site dd} (hx : 8 ≤ latticeL1 x) (i : Fin dd) :
    6 ≤ latticeL1 (x + 2 • basisSite i) ∧ 6 ≤ latticeL1 (x - 2 • basisSite i) := by
  let a := (2 : ℕ) • basisSite i
  have ha : latticeL1 a = 2 := latticeL1_two_basis i
  have hneg : latticeL1 (-a) = latticeL1 a := by simp [latticeL1]
  have hp := latticeL1_add_le (x + a) (-a)
  have hm := latticeL1_add_le (x - a) a
  rw [add_neg_cancel_right, hneg, ha] at hp
  rw [sub_add_cancel, ha] at hm
  change 6 ≤ latticeL1 (x + a) ∧ 6 ≤ latticeL1 (x - a)
  omega

/-- [PROVED] The exterior comparison in manuscript lines 90–94. Its shifted identity
is Fitzner–van der Hofstad, arXiv:1506.07969v2, (3.30). -/
theorem greenWeighted_le_exterior (input : GeneralizedNoBLEInput) {n : ℕ}
    (hn : n ≤ 1) (l : ℕ) (x : Site dd) (hx : 8 ≤ latticeL1 x) :
    greenWeighted n l x ≤ greenShellSup (n + 2) 8 + greenShellSup (n + 3) 6 / 10 := by
  have hn₂ : n + 1 ≤ 3 := by omega
  have hn₃ : n + 2 ≤ 3 := by omega
  have hfirst := (greenIntegral_le_cpow hn₂ (l + 1) x).trans (cpowG_le_shell hn₂ hx)
  have hneg := greenIntegral_nonneg hn₃ l x
  let M := greenShellSup (n + 3) 6
  have hsum : (∑ i : Fin dd, (greenIntegral (n + 3) l (x + 2 • basisSite i) +
      greenIntegral (n + 3) l (x - 2 • basisSite i))) ≤ 20 * M := by
    calc
      _ ≤ ∑ _i : Fin dd, (M + M) := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨hp, hm⟩ := exterior_shift_radius hx i
        exact add_le_add
          ((greenIntegral_le_cpow hn₃ l _).trans (cpowG_le_shell hn₃ hp))
          ((greenIntegral_le_cpow hn₃ l _).trans (cpowG_le_shell hn₃ hm))
      _ = _ := by simp [dd]; ring
  rw [input.greenWeightIdentity n hn l x]
  change _ ≤ greenShellSup (n + 2) 8 + M / 10
  linarith only [hfirst, hneg, hsum]

private theorem exterior_shell_caps (cert : NumericCertificate) :
    greenShellSup 2 8 + greenShellSup 3 6 / 10 < 825 / 10^6 ∧
    greenShellSup 3 8 + greenShellSup 4 6 / 10 < 9449 / 10^6 := by
  simpa only [greenShellSup, greenIntegral_eq_cpow (j := 1) (by decide),
    greenIntegral_eq_cpow (j := 2) (by decide), greenIntegral_eq_cpow (j := 3) (by decide)]
    using cert.initial_exterior

/-- [PROVED] Given the shifted Green identity and the starting numerical enclosures,
the initial Fourier estimate is the remaining conjunct of `claim06`. -/
theorem claim06_iff_initial_fourier (input : GeneralizedNoBLEInput) (cert : NumericCertificate) :
    claim06 ↔ F2 pTwo < 23 / 20 := by
  constructor
  · intro h
    exact h.2.2.2.2.2.2
  · intro hFourier
    obtain ⟨hfar₀, hfar₁⟩ := exterior_shell_caps cert
    exact ⟨fun x => ⟨greenWeighted_zero_zero x, greenWeighted_one_zero x⟩,
      fun n hn l x => ⟨greenWeighted_shift hn l x, initialWeight_le_green hn l x⟩,
      fun n hn l x hx => greenWeighted_le_exterior input hn l x hx,
      hfar₀, hfar₁, initial_box_tight_caps cert, hFourier⟩

end MSF10
