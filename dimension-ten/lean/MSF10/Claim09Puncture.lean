import MSF10.InitialWeightIdentities
import MSF10.OdeBlock

/-! Square choices at a deleted edge and the deleted triangle comparison. -/

noncomputable section

namespace MSF10

open MeasureTheory Set Subcritical
open MSF.Highdim (SpreadBond SpreadWgt spreadAdj spreadGraph spreadLaw spreadOpened)
open WP2 (Site)
open scoped Classical ENNReal

open private fullWalkKernel from MSF10.Statements
open private G_nonneg from MSF10.InitialWeightIdentities
open private deletedTau_le_tau chainTerm chainTerm_le matrix_cube_eq_chain_green adj_sub from MSF10.OdeBlock
open private unitStep_iff_signed unitStep_neg perpendicular_ne perpendicular_symm mem_perpSteps
  perpSteps card_perpSteps squarePool mem_squarePool unitSteps mem_unitSteps from MSF10.Subcritical
open private firstSquares firstSquares_bound extraSquares card_extraSquares freeRuns mem_freeRuns
  allowedRuns mem_allowedRuns extendSquareRuns
  mem_extendSquare_cons nil_not_mem_extendSquare card_extendSquare followingSquare
  followingSquare_unit qWeight from MSF10.Subcritical
open private decorationFactor from MSF10.Numeric
open private spreadOpened_symm spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private increments scan_increments increments_length increments_sum increments_unit walkBonds
  mem_walkBonds card_walkBonds SimpleEnding scanl_sum_getElem avoidsReturn_two_iff mem_nbEnding
  NBEndingIndex decoratedPath decoratedPath_injective from MSF10.Subcritical
open private insertionFactor insertion_product prefix_sum_ne preceding_directions tsum_fin_product
  SiteSquareLists from MSF10.Subcritical
open private walkIncrements puncturedWalks_finite from MSF10.OdeBlock
open private puncturedWalks from MSF10.Numeric

private abbrev Sites := Site dd

private def pathBonds (a : Sites) : List Sites → List (Sym2 Sites)
  | [] => []
  | b :: w => s(a, a + b) :: pathBonds (a + b) w

private theorem pathBonds_append (a : Sites) (w z : List Sites) :
    pathBonds a (w ++ z) = pathBonds a w ++ pathBonds (a + w.sum) z := by
  induction w generalizing a with
  | nil => simp [pathBonds]
  | cons b w ih => simp [pathBonds, ih, add_assoc]

private def forbiddenSquares (a u v : Sites) : Finset (Square dd) :=
  (squarePool (unitSteps dd)).filter fun q => s(u, v) ∈ pathBonds a (squareSteps q)

private def nearbyBases (u v : Sites) : Finset Sites :=
  let d := v - u
  (perpSteps d).image (u - ·) ∪ (perpSteps d).image (v - ·)

private theorem nearbyBases_card {u v : Sites} (huv : spreadAdj 1 u v) :
    (nearbyBases u v).card ≤ 36 := by
  have hd : UnitStep (v - u) := (adj_sub u v).mp huv
  exact (Finset.card_union_le _ _).trans
    ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by rw [card_perpSteps hd]))

private theorem mem_forbiddenSquares {a u v : Sites} {q : Square dd} :
    q ∈ forbiddenSquares a u v ↔ UnitStep q.1 ∧ UnitStep q.2 ∧ Perpendicular q.1 q.2 ∧
      (s(a, a + q.1) = s(u, v) ∨ s(a + q.1, a + q.1 + q.2) = s(u, v) ∨
       s(a + q.1 + q.2, a + q.2) = s(u, v) ∨ s(a + q.2, a) = s(u, v)) := by
  simp only [forbiddenSquares, Finset.mem_filter, mem_squarePool, mem_unitSteps, squareSteps,
    pathBonds, List.mem_cons, List.not_mem_nil, or_false, eq_comm,
    show ∀ a b c : Sites, a + b + c + -b = a + c by intros; abel, add_neg_cancel_right]
  tauto

private theorem unitStep_sum_values {a : Sites} (h : UnitStep a) :
    (∑ i, a i) = 1 ∨ (∑ i, a i) = -1 := by
  obtain ⟨i, e, he, rfl⟩ := unitStep_iff_signed.mp h
  simpa [Pi.single_apply, Finset.sum_ite_eq'] using he

private theorem unitStep_add_not {a b : Sites} (ha : UnitStep a) (hb : UnitStep b) :
    ¬ UnitStep (a + b) := by
  intro h
  have hsum := unitStep_sum_values h
  simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum
  rcases unitStep_sum_values ha with he | he <;>
    rcases unitStep_sum_values hb with hf | hf <;> omega

private theorem unitStep_ne_zero' {a : Sites} (ha : UnitStep a) : a ≠ 0 := by
  intro h
  subst a
  simpa using unitStep_sum_values ha

private theorem forbiddenSquares_swap (a u v : Sites) :
    forbiddenSquares a u v = forbiddenSquares a v u := by
  simp only [forbiddenSquares, Sym2.eq_swap (a := u) (b := v)]

private theorem forbiddenSquares_at_endpoint {u v : Sites} (huv : spreadAdj 1 u v) :
    (forbiddenSquares u u v).card ≤ 36 := by
  let d := v - u
  have hd : UnitStep d := (adj_sub u v).mp huv
  let perpendicular := perpSteps d
  have hsub : forbiddenSquares u u v ⊆ perpendicular.image (fun z => (d, z)) ∪
      perpendicular.image (fun z => (z, d)) := by
    intro q hq
    obtain ⟨hq₁, hq₂, hperp, h⟩ := mem_forbiddenSquares.mp hq
    have h₁ : u + q.1 ≠ u := fun h => unitStep_ne_zero' hq₁ (add_left_cancel (h.trans (add_zero _).symm))
    have h₂ : u + q.2 ≠ u := fun h => unitStep_ne_zero' hq₂ (add_left_cancel (h.trans (add_zero _).symm))
    have h₃ : u + q.1 + q.2 ≠ u := fun h =>
      (perpendicular_ne hq₁ hperp).2 (add_eq_zero_iff_eq_neg.mp
        (add_left_cancel ((add_assoc _ _ _).symm.trans (h.trans (add_zero _).symm))))
    have he : q.1 = d ∨ q.2 = d := by
      rcases h with h | h | h | h
      · rcases Sym2.eq_iff.mp h with h | h
        · left; dsimp [d]; rw [← h.2]; abel
        · exact (h₁ h.2).elim
      · rcases Sym2.eq_iff.mp h with h | h
        · exact (h₁ h.1).elim
        · exact (h₃ h.2).elim
      · rcases Sym2.eq_iff.mp h with h | h
        · exact (h₃ h.1).elim
        · exact (h₂ h.2).elim
      · rcases Sym2.eq_iff.mp h with h | h
        · exact (h₂ h.1).elim
        · right; dsimp [d]; rw [← h.1]; abel
    rcases he with he | he
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨q.2, (mem_perpSteps hd).mpr ⟨hq₂, he ▸ hperp⟩, Prod.ext he.symm rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨q.1, (mem_perpSteps hd).mpr ⟨hq₁, he ▸ perpendicular_symm hperp⟩, Prod.ext rfl he.symm⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by
      change (perpSteps d).card + (perpSteps d).card ≤ 36
      rw [card_perpSteps hd])))

private theorem middle_edge_inj {a : Sites} {q r : Square dd}
    (hq₁ : UnitStep q.1) (hq₂ : UnitStep q.2) (hr₁ : UnitStep r.1)
    (h : s(a + q.1, a + q.1 + q.2) = s(a + r.1, a + r.1 + r.2)) : q = r := by
  rcases Sym2.eq_iff.mp h with h | h
  · have h₁ : q.1 = r.1 := add_left_cancel h.1
    exact Prod.ext h₁ (add_left_cancel (by simpa only [h₁] using h.2))
  · have he : r.1 = q.1 + q.2 := by rw [← add_left_cancel_iff (a := a), ← add_assoc, h.2]
    exact (unitStep_add_not hq₁ hq₂ (he ▸ hr₁)).elim

private theorem forbiddenSquares_between_endpoints {a u v : Sites} (hau : a ≠ u) (hav : a ≠ v)
    (huv : spreadAdj 1 u v) : (forbiddenSquares a u v).card ≤ 2 ∧
      ((forbiddenSquares a u v).Nonempty → a ∈ nearbyBases u v) := by
  let left (q : Square dd) := s(a + q.1, a + q.1 + q.2) = s(u, v)
  have hcases {q : Square dd} (hq : q ∈ forbiddenSquares a u v) :
      UnitStep q.1 ∧ UnitStep q.2 ∧ Perpendicular q.1 q.2 ∧ (left q ∨ left q.swap) := by
    obtain ⟨h₁, h₂, hp, h | h | h | h⟩ := mem_forbiddenSquares.mp hq
    · rcases Sym2.eq_iff.mp h with h | h
      · exact (hau h.1).elim
      · exact (hav h.1).elim
    · exact ⟨h₁, h₂, hp, Or.inl h⟩
    · refine ⟨h₁, h₂, hp, Or.inr ?_⟩
      dsimp [left]
      rw [add_right_comm a q.2 q.1, Sym2.eq_swap (a := a + q.2), h]
    · rcases Sym2.eq_iff.mp h with h | h
      · exact (hav h.2).elim
      · exact (hau h.2).elim
  have hcard : (forbiddenSquares a u v).card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn (fun q => decide (left q)) (fun _ _ => Finset.mem_univ _)
    intro q hq r hr he
    obtain ⟨hq₁, hq₂, _, hq'⟩ := hcases hq
    obtain ⟨hr₁, hr₂, _, hr'⟩ := hcases hr
    have hiff : left q ↔ left r := by simpa only [decide_eq_decide] using he
    by_cases h : left q
    · exact middle_edge_inj hq₁ hq₂ hr₁ (h.trans (hiff.mp h).symm)
    · exact Prod.swap_injective (middle_edge_inj hq₂ hq₁ hr₂
        ((hq'.resolve_left h).trans (hr'.resolve_left (fun h' => h (hiff.mpr h'))).symm))
  refine ⟨hcard.trans_eq (by decide), ?_⟩
  rintro ⟨q, hq⟩
  have hmem {q : Square dd} (h₁ : UnitStep q.1) (hp : Perpendicular q.1 q.2) (h : left q) :
      a ∈ nearbyBases u v := by
    have hd : UnitStep (v - u) := (adj_sub u v).mp huv
    rcases Sym2.eq_iff.mp h with h | h
    · have hstep : v - u = q.2 := by rw [← h.1, ← h.2]; abel
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨q.1, (mem_perpSteps hd).mpr ⟨h₁, hstep.symm ▸ perpendicular_symm hp⟩, by rw [← h.1]; abel⟩))
    · have hstep : v - u = -q.2 := by rw [← h.1, ← h.2]; abel
      have hp' : Perpendicular (v - u) q.1 := by
        rw [hstep]
        simpa [Perpendicular, Finset.sum_neg_distrib] using perpendicular_symm hp
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨q.1, (mem_perpSteps hd).mpr ⟨h₁, hp'⟩, by rw [← h.1]; abel⟩))
  obtain ⟨h₁, h₂, hp, h | h⟩ := hcases hq
  · exact hmem h₁ hp h
  · exact hmem (q := q.swap) h₂ (perpendicular_symm hp) h

private def squareExclusion (a u v : Sites) : ℕ :=
  if a = u ∨ a = v then 36 else if a ∈ nearbyBases u v then 2 else 0

private theorem forbiddenSquares_card {a u v : Sites} (huv : spreadAdj 1 u v) :
    (forbiddenSquares a u v).card ≤ squareExclusion a u v := by
  by_cases hau : a = u
  · subst a
    simpa [squareExclusion] using forbiddenSquares_at_endpoint huv
  by_cases hav : a = v
  · subst a
    have hvu : spreadAdj 1 v u := by
      apply (adj_sub v u).mpr
      rw [← neg_sub v u]
      exact unitStep_neg ((adj_sub u v).mp huv)
    rw [forbiddenSquares_swap]
    simpa [squareExclusion] using forbiddenSquares_at_endpoint hvu
  obtain ⟨hcard, hclose⟩ := forbiddenSquares_between_endpoints hau hav huv
  by_cases h : a ∈ nearbyBases u v
  · simpa [squareExclusion, hau, hav, h] using hcard
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp (mt hclose h)
    simp [hempty, squareExclusion, hau, hav, h]

private theorem squareExclusion_le (a u v : Sites) : squareExclusion a u v ≤ 36 := by
  unfold squareExclusion
  split
  · exact le_rfl
  · split <;> decide

private def WithoutSquares (F : Finset (Square dd)) (qs : List (Square dd)) : Prop :=
  ∀ q ∈ qs, q ∉ F

private def retainedFreeRuns (F : Finset (Square dd)) (w : Sites) (n : ℕ) : Finset (List (Square dd)) :=
  (freeRuns w n).filter (WithoutSquares F)

private def retainedRuns (F : Finset (Square dd)) (A : Sites) (B : Option Sites) (w : Sites) (n : ℕ) :
    Finset (List (Square dd)) :=
  (allowedRuns A B w n).filter (WithoutSquares F)

private theorem retainedFreeRuns_succ (F : Finset (Square dd)) (w : Sites) (n : ℕ) :
    retainedFreeRuns F w (n + 1) = extendSquareRuns (retainedFreeRuns F w n)
      (fun qs => extraSquares (followingSquare w qs) \ F) := by
  ext qs
  cases qs with
  | nil => simp [retainedFreeRuns, freeRuns, nil_not_mem_extendSquare]
  | cons q qs =>
    simp only [retainedFreeRuns, freeRuns, mem_extendSquare_cons, Finset.mem_filter, Finset.mem_sdiff,
      WithoutSquares, List.forall_mem_cons]
    tauto

private theorem retainedRuns_succ (F : Finset (Square dd)) (A : Sites) (B : Option Sites) (w : Sites) (n : ℕ) :
    retainedRuns F A B w (n + 1) = extendSquareRuns (retainedFreeRuns F w n)
      (fun qs => firstSquares A B (followingSquare w qs) \ F) := by
  ext qs
  cases qs with
  | nil => simp [retainedRuns, allowedRuns, nil_not_mem_extendSquare]
  | cons q qs =>
    simp only [retainedRuns, allowedRuns, retainedFreeRuns, mem_extendSquare_cons, Finset.mem_filter,
      Finset.mem_sdiff, WithoutSquares, List.forall_mem_cons]
    tauto

private theorem card_sdiff_lower {F G : Finset (Square dd)} {s k : ℕ}
    (hF : F.card ≤ s) (hG : k ≤ G.card) : k - s ≤ (G \ F).card := by
  have h := Finset.card_sdiff_add_card_inter G F
  have hle : (G ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
  omega

private theorem retainedFreeRuns_card {F : Finset (Square dd)} {s : ℕ} (hF : F.card ≤ s)
    {w : Sites} (hw : UnitStep w) (n : ℕ) : (342 - s) ^ n ≤ (retainedFreeRuns F w n).card := by
  induction n with
  | zero => simp [retainedFreeRuns, freeRuns, Finset.filter_singleton, WithoutSquares]
  | succ n ih =>
    rw [retainedFreeRuns_succ, card_extendSquare, pow_succ]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    rw [← Finset.sum_const_nat (f := fun _ => 342 - s) (m := 342 - s) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro qs hqs
    have ht := followingSquare_unit hw (mem_freeRuns.mp (Finset.mem_filter.mp hqs).1).2
    exact card_sdiff_lower hF (card_extraSquares ht).ge

private theorem retainedRuns_card {F : Finset (Square dd)} {s : ℕ} (hF : F.card ≤ s)
    {A w : Sites} (hA : UnitStep A) (hw : UnitStep w)
    (B : Option Sites) (hB : ∀ b, B = some b → UnitStep b ∧ Perpendicular A b) (n : ℕ) :
    ((if B.isSome then 290 else 306) - s) * (342 - s) ^ n ≤ (retainedRuns F A B w (n + 1)).card := by
  rw [retainedRuns_succ, card_extendSquare, mul_comm]
  refine (Nat.mul_le_mul_right _ (retainedFreeRuns_card hF hw n)).trans ?_
  rw [← Finset.sum_const_nat (f := fun _ => (if B.isSome then 290 else 306) - s)
    (m := (if B.isSome then 290 else 306) - s) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro qs hqs
  have ht := followingSquare_unit hw (mem_freeRuns.mp (Finset.mem_filter.mp hqs).1).2
  exact card_sdiff_lower hF (firstSquares_bound hA ht B hB)

private abbrev RetainedSquares (F : Finset (Square dd)) (A : Sites) (B : Option Sites) (w : Sites) :=
  {qs : List (Square dd) // AllowedSquares A B w qs ∧ WithoutSquares F qs}

private theorem tsum_lower_of_shift {f : ℕ → ℝ} {g : ℕ → ℝ≥0∞} (hf : Summable f)
    (hnonneg : ∀ n, 0 ≤ f n) (hzero : g 0 = 1) (hle : ∀ n, ENNReal.ofReal (f n) ≤ g (n + 1)) :
    ENNReal.ofReal (1 + ∑' n, f n) ≤ ∑' n, g n := by
  have hg : (∑' n, g n) = g 0 + ∑' n, g (n + 1) := tsum_eq_zero_add' ENNReal.summable
  rw [ENNReal.ofReal_add zero_le_one (tsum_nonneg hnonneg), ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg hnonneg hf, hg, hzero]
  exact add_le_add_right (ENNReal.tsum_le_tsum hle) 1

set_option maxHeartbeats 1000000 in
private theorem retainedSquares_mass {F : Finset (Square dd)} {s : ℕ} (hF : F.card ≤ s) (hs : s ≤ 36)
    {A w : Sites} (hA : UnitStep A) (hw : UnitStep w)
    (B : Option Sites) (hB : ∀ b, B = some b → UnitStep b ∧ Perpendicular A b) :
    ENNReal.ofReal (decorationFactor (if B.isSome then 290 else 306) s) ≤
      ∑' qs : RetainedSquares F A B w, qWeight ^ (4 * qs.val.length) := by
  let K : ℕ := if B.isSome then 290 else 306
  have hKs : s ≤ K := hs.trans (by cases B <;> norm_num [K])
  have hs₀ : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hs₁ : s ≤ 342 := hs.trans (by decide)
  let b : ℝ := (1 / 19) ^ 4
  let r : ℝ := (342 - (s : ℝ)) * b
  have hr₀ : 0 ≤ r := by dsimp [r, b]; positivity [sub_nonneg.mpr (show (s : ℝ) ≤ 342 by exact_mod_cast hs₁)]
  have hr₁ : r < 1 := by dsimp [r, b]; linarith
  have hK₀ : 0 ≤ ((K : ℝ) - s) * b := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hKs)) (by positivity)
  have hgeom := (summable_geometric_of_lt_one hr₀ hr₁).mul_left (((K : ℝ) - s) * b)
  have hval : (∑' n : ℕ, ((K : ℝ) - s) * b * r ^ n) =
      ((K : ℝ) - s) / (19 ^ 4 - 342 + s) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁]
    have hr : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'
    have hden : 0 < (19 : ℝ) ^ 4 - 342 + s := by linarith
    have hfactor : b * (1 - r)⁻¹ = (19 ^ 4 - 342 + (s : ℝ))⁻¹ := by
      field_simp [hr, hden.ne']
      dsimp [r, b]
      ring
    rw [mul_assoc, hfactor, div_eq_mul_inv]
  let e : RetainedSquares F A B w ≃ Σ n : ℕ, {qs // qs ∈ retainedRuns F A B w n} :=
    { toFun := fun qs => ⟨qs.val.length, qs.val, Finset.mem_filter.mpr
        ⟨mem_allowedRuns.mpr ⟨rfl, qs.property.1⟩, qs.property.2⟩⟩
      invFun := fun z => ⟨z.2.1, (mem_allowedRuns.mp (Finset.mem_filter.mp z.2.2).1).2,
        (Finset.mem_filter.mp z.2.2).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨n, qs, hqs⟩
        have h := (mem_allowedRuns.mp (Finset.mem_filter.mp hqs).1).1
        subst n
        rfl }
  let term (n : ℕ) : ℝ≥0∞ := (retainedRuns F A B w n).card * qWeight ^ (4 * n)
  have hseries : (∑' qs : RetainedSquares F A B w, qWeight ^ (4 * qs.val.length)) = ∑' n, term n := by
    change (∑' qs, qWeight ^ (4 * (e qs).1)) = _
    rw [e.tsum_eq (fun z => qWeight ^ (4 * z.1)), ENNReal.tsum_sigma']
    apply tsum_congr
    intro n
    change (∑' _ : ↥(retainedRuns F A B w n), qWeight ^ (4 * n)) = term n
    simp only [term, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  have hzero : term 0 = 1 := by simp [term, retainedRuns, allowedRuns, Finset.filter_singleton, WithoutSquares]
  have hpow (n : ℕ) : (qWeight : ℝ≥0∞) ^ (4 * (n + 1)) = ENNReal.ofReal (b * b ^ n) := by
    rw [qWeight, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 19), pow_mul, pow_succ']
  have hscale : ((if B.isSome then 290 else 306 : ℝ)) = (K : ℝ) := by cases B <;> norm_num [K]
  have hnonneg (n : ℕ) : 0 ≤ ((K : ℝ) - s) * b * r ^ n :=
    mul_nonneg hK₀ (pow_nonneg hr₀ _)
  have hlower (n : ℕ) : ENNReal.ofReal (((K : ℝ) - s) * b * r ^ n) ≤ term (n + 1) := by
    have hcardNat : (K - s) * (342 - s) ^ n ≤ (retainedRuns F A B w (n + 1)).card :=
      retainedRuns_card hF hA hw B hB n
    have hcard : ((K : ℝ) - s) * (342 - (s : ℝ)) ^ n ≤ (retainedRuns F A B w (n + 1)).card := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hKs, Nat.cast_sub hs₁, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr hcardNat
    change ENNReal.ofReal _ ≤ ((retainedRuns F A B w (n + 1)).card : ℝ≥0∞) * qWeight ^ (4 * (n + 1))
    rw [hpow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (((K : ℝ) - s) * (342 - (s : ℝ)) ^ n) * (b * b ^ n) := by dsimp [r]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by dsimp [b]; positivity)
  have hmain := tsum_lower_of_shift hgeom hnonneg hzero hlower
  calc
    _ = ENNReal.ofReal (1 + ∑' n : ℕ, ((K : ℝ) - s) * b * r ^ n) := by rw [hscale, decorationFactor, hval]
    _ ≤ ∑' n : ℕ, term n := hmain
    _ = _ := hseries.symm

private def deletedOpenGraph (ω : SpreadWgt dd 1) (p : ℝ) (u v : Sites) : SimpleGraph Sites where
  Adj x y := spreadOpened ω p x y ∧ s(x, y) ≠ s(u, v)
  symm := ⟨fun _ _ h => ⟨spreadOpened_symm h.1, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h => (spreadGraph dd 1).loopless.irrefl x h.1.1⟩

private theorem deletedOpenGraph_le (ω : SpreadWgt dd 1) (p : ℝ) (u v : Sites) :
    deletedOpenGraph ω p u v ≤ spreadGraph dd 1 := fun _ _ h => h.1.1

private theorem walk_of_deleted_reachable {ω : SpreadWgt dd 1} {p : ℝ} {u v a b : Sites}
    (h : Relation.ReflTransGen (deletedOpenGraph ω p u v).Adj a b) :
    Nonempty ((deletedOpenGraph ω p u v).Walk a b) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | tail _ h ih => obtain ⟨w⟩ := ih; exact ⟨w.concat h⟩

private theorem pathBonds_increments {H : SimpleGraph Sites} {a b : Sites} (w : H.Walk a b) :
    pathBonds a (increments w) = w.edges := by
  induction w with
  | nil => rfl
  | @cons a x b _ w ih =>
    simp only [increments, pathBonds, SimpleGraph.Walk.edges_cons, show a + (x - a) = x by abel, ih]

private theorem deleted_walk_edges {ω : SpreadWgt dd 1} {p : ℝ} {u v a b : Sites}
    (w : (deletedOpenGraph ω p u v).Walk a b) :
    (∀ e : SpreadBond dd 1, e.1 ∈ w.edges → (ω e : ℝ) ≤ p) ∧ s(u, v) ∉ w.edges := by
  induction w with
  | nil => simp
  | @cons x y _ h w ih =>
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_cons.mp he with he | he
      · have he' : e = ⟨s(x, y), h.1.1⟩ := Subtype.ext he
        rw [he', ← spreadWeight_eq_label ω h.1.1]
        exact h.1.2
      · exact ih.1 e he
    · exact fun he => (List.mem_cons.mp he).elim (fun h' => h.2 h'.symm) ih.2

private abbrev DeletedSimpleEnding (u v a b : Sites) :=
  {w : SimpleEnding (b - a) // s(u, v) ∉ pathBonds a w.val}

private def deletedWordEvent (p : unitInterval) (a b : Sites) (w : List Sites) : Set (SpreadWgt dd 1) :=
  if h : ∃ z : (spreadGraph dd 1).Walk a b, increments z = w ∧ z.IsPath then
    (↑(walkBonds h.choose) : Set (SpreadBond dd 1)).pi (fun _ => Iic p)
  else ∅

private theorem deletedWordEvent_measure_le (p : unitInterval) (a b : Sites) (w : List Sites) :
    spreadLaw dd 1 (deletedWordEvent p a b w) ≤ ENNReal.ofReal (p : ℝ) ^ w.length := by
  unfold deletedWordEvent
  split
  · rename_i h
    have hlen : h.choose.length = w.length := (increments_length _).symm.trans
      (congrArg List.length h.choose_spec.1)
    rw [spreadLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
    simp [unitInterval.volume_Iic, card_walkBonds h.choose_spec.2, hlen]
  · simp

private theorem deleted_walk_series (p : unitInterval) (u v a b : Sites) :
    spreadLaw dd 1 {ω | Relation.ReflTransGen (deletedOpenGraph ω p u v).Adj a b} ≤
      ∑' w : DeletedSimpleEnding u v a b, ENNReal.ofReal (p : ℝ) ^ w.val.val.length := by
  have hsub : {ω | Relation.ReflTransGen (deletedOpenGraph ω p u v).Adj a b} ⊆
      ⋃ w : DeletedSimpleEnding u v a b, deletedWordEvent p a b w.val.val := by
    intro ω hω
    obtain ⟨w⟩ := walk_of_deleted_reachable hω
    let w' := w.toPath.val
    let path := w'.mapLe (deletedOpenGraph_le ω p u v)
    have hp : path.IsPath := SimpleGraph.Walk.IsPath.mk' (by
      rw [SimpleGraph.Walk.support_mapLe_eq_support]
      exact w.toPath.2.support_nodup)
    let word := increments path
    have hs : SimplePath word := by
      refine ⟨increments_unit path, ?_⟩
      have h := hp.support_nodup
      rw [← scan_increments] at h
      have hshift : ∀ (w : List Sites) z, w.scanl (· + ·) z =
          (w.scanl (· + ·) 0).map (z + ·) := by
        intro w z
        apply List.ext_getElem (by simp)
        intro i hi hj
        rw [List.getElem_map, scanl_sum_getElem, scanl_sum_getElem, zero_add]
      rw [hshift, List.nodup_map_iff (add_right_injective a)] at h
      exact h
    have havoid : s(u, v) ∉ pathBonds a word := by
      rw [pathBonds_increments, SimpleGraph.Walk.edges_mapLe_eq_edges]
      exact (deleted_walk_edges w').2
    refine mem_iUnion.mpr ⟨⟨⟨word, hs, increments_sum path⟩, havoid⟩, ?_⟩
    have hex : ∃ z : (spreadGraph dd 1).Walk a b, increments z = word ∧ z.IsPath := ⟨path, rfl, hp⟩
    change ω ∈ deletedWordEvent p a b word
    rw [deletedWordEvent, dite_eq_left hex]
    have heq : hex.choose = path := by
      apply SimpleGraph.Walk.ext_support
      rw [← scan_increments, ← scan_increments, hex.choose_spec.1]
    intro e he
    have hmem := mem_walkBonds.mp he
    rw [heq, SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
    exact (deleted_walk_edges w').1 e hmem
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun w => deletedWordEvent_measure_le p a b w.val.val))

private def pathVertex (a : Sites) (w : List Sites) (i : ℕ) : Sites := a + (w.take i).sum

private theorem pathVertex_succ (a : Sites) (w : List Sites) {i : ℕ} (hi : i < w.length) :
    pathVertex a w (i + 1) = pathVertex a w i + w[i] := by
  simp only [pathVertex, List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton, add_assoc]

private theorem pathBonds_pathVertex (a : Sites) (w : List Sites) {i : ℕ} (hi : i < w.length) :
    s(pathVertex a w i, pathVertex a w (i + 1)) ∈ pathBonds a w := by
  induction w generalizing a i with
  | nil => simp at hi
  | cons y w ih =>
    cases i with
    | zero => simp [pathVertex, pathBonds]
    | succ i =>
      simp only [pathBonds, List.mem_cons, pathVertex, List.take_succ_cons, List.sum_cons, ← add_assoc]
      exact Or.inr (ih (a + y) (by simpa using hi))

private theorem puncturedSites_spec {u v a b : Sites} {w : List Sites}
    (hw : Nonbacktracking w) (hend : w.sum = b - a) (havoid : s(u, v) ∉ pathBonds a w) :
    (fun i : Fin (w.length + 1) => pathVertex a w i) ∈ puncturedWalks u v a b w.length := by
  refine ⟨by simp [pathVertex], ?_, ?_, ?_⟩
  · simp [pathVertex, hend]
  · intro i
    change spreadAdj 1 (pathVertex a w i.val) (pathVertex a w (i.val + 1)) ∧ _
    refine ⟨(adj_sub _ _).mpr ?_, fun h => havoid (h ▸ pathBonds_pathVertex a w i.isLt)⟩
    rw [pathVertex_succ a w i.isLt, add_sub_cancel_left]
    exact hw.1 _ (List.getElem_mem i.isLt)
  · intro i j k hij hjk he
    have hlen : i.val + 1 < w.length := by omega
    have hind := (List.isChain_iff_getElem.mp (avoidsReturn_two_iff.mp hw.2)) i.val hlen
    change pathVertex a w i.val = pathVertex a w k.val at he
    rw [← hjk, ← hij, pathVertex_succ a w hlen,
      pathVertex_succ a w (show i.val < w.length by omega)] at he
    exact hind (add_eq_zero_iff_eq_neg.mp (add_left_cancel (by
      simpa only [add_assoc, add_zero] using he.symm)))

private theorem walkIncrements_pathVertex (a : Sites) (w : List Sites) :
    walkIncrements (fun i : Fin (w.length + 1) => pathVertex a w i) = w := by
  rw [walkIncrements]
  calc
    _ = List.ofFn w.get := by
      congr 1
      funext i
      change pathVertex a w (i.val + 1) - pathVertex a w i.val = w[i.val]
      rw [pathVertex_succ a w i.isLt, add_sub_cancel_left]
    _ = _ := List.ofFn_get w

private abbrev SafeDecoration (initial u v a b : Sites) :=
  Σ w : DeletedSimpleEnding u v a b, (i : Fin w.val.val.length) →
    RetainedSquares (forbiddenSquares (pathVertex a w.val.val i) u v)
      (-(preceding false w.val.val i).headD (-initial)) (thirdBack (preceding false w.val.val i)) (w.val.val.get i)

private def squareBlock {u v a b initial : Sites} (z : SafeDecoration initial u v a b)
    (i : Fin z.1.val.val.length) : List Sites :=
  (z.2 i).val.flatMap squareSteps ++ [z.1.val.val.get i]

private theorem squareSteps_sum (q : Square dd) : (squareSteps q).sum = 0 := by
  simp only [squareSteps, List.sum_cons, List.sum_nil, add_zero]
  abel

private theorem squareList_sum (qs : List (Square dd)) : (qs.flatMap squareSteps).sum = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [List.sum_append, squareSteps_sum, ih]

private theorem pathBonds_squareList (a : Sites) (qs : List (Square dd)) :
    pathBonds a (qs.flatMap squareSteps) = qs.flatMap (fun q => pathBonds a (squareSteps q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [pathBonds_append, squareSteps_sum, ih]

private theorem safeDecoration_avoids {u v a b initial : Sites} (z : SafeDecoration initial u v a b) :
    s(u, v) ∉ pathBonds a (decorate ⟨z.1.val.val, fun i => (z.2 i).val⟩) := by
  let w := z.1.val.val
  let block (i : Fin w.length) := squareBlock z i
  let initialBlocks (m : ℕ) := ((List.finRange w.length).take m).flatMap block
  have hblock (i : Fin w.length) : (block i).sum = w.get i := by
    simp [block, squareBlock, List.sum_append, squareList_sum, w]
  have hprefix (m : ℕ) (hm : m < w.length) : initialBlocks (m + 1) = initialBlocks m ++ block ⟨m, hm⟩ := by
    change ((List.finRange w.length).take (m + 1)).flatMap block = _
    rw [List.take_succ_eq_append_getElem (by simpa using hm), List.flatMap_append, List.flatMap_singleton]
    simp only [List.getElem_finRange, initialBlocks, Fin.cast_mk]
  have hsum (m : ℕ) (hm : m ≤ w.length) : (initialBlocks m).sum = (w.take m).sum := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hprefix m (by omega), List.sum_append, ih (by omega), hblock,
        List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton]
      rfl
  have hlocal (i : Fin w.length) : s(u, v) ∉ pathBonds (pathVertex a w i) (block i) := by
    change s(u, v) ∉ pathBonds (pathVertex a w i) (squareBlock z i)
    rw [squareBlock, pathBonds_append, squareList_sum, add_zero, pathBonds_squareList, List.mem_append]
    rintro (he | he)
    · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
      obtain ⟨h₁, h₂, hp⟩ := (z.2 i).property.1.1 q hq
      exact (z.2 i).property.2 q hq (Finset.mem_filter.mpr
        ⟨mem_squarePool.mpr ⟨mem_unitSteps.mpr h₁, h₂, hp⟩, he⟩)
    · have h' : s(u, v) = s(pathVertex a w i, pathVertex a w i + w.get i) := by
        simpa [pathBonds, w] using he
      change s(u, v) = s(pathVertex a w i, pathVertex a w i + w[i.val]) at h'
      rw [← pathVertex_succ a w i.isLt] at h'
      exact z.1.property ((congrArg (fun e : Sym2 Sites => e ∈ pathBonds a w) h').mpr
        (pathBonds_pathVertex a w i.isLt))
  have hretain (m : ℕ) (hm : m ≤ w.length) : s(u, v) ∉ pathBonds a (initialBlocks m) := by
    induction m with
    | zero => simp [initialBlocks, pathBonds]
    | succ m ih =>
      rw [hprefix m (by omega), pathBonds_append, hsum m (by omega), List.mem_append]
      exact fun he => he.elim (ih (by omega)) (hlocal ⟨m, by omega⟩)
  have he : (List.finRange w.length).take w.length = List.finRange w.length :=
    List.take_of_length_le (by simp)
  simpa only [initialBlocks, he, block, squareBlock, decorate] using hretain w.length le_rfl

private abbrev PuncturedIndex (u v a b : Sites) :=
  Σ n : ℕ, {w // w ∈ puncturedWalks u v a b n}

private def safeDecoratedWord {u v a b initial : Sites} (hI : UnitStep initial)
    (z : SafeDecoration initial u v a b) : NBEndingIndex (b - a) :=
  decoratedPath hI ⟨z.1.val, fun i => ⟨(z.2 i).val, (z.2 i).property.1⟩⟩

private def safeDecoratedWalk {u v a b initial : Sites} (hI : UnitStep initial)
    (z : SafeDecoration initial u v a b) : PuncturedIndex u v a b := by
  let word := (safeDecoratedWord hI z).2.val
  obtain ⟨_, hend, hn, hnb⟩ := mem_nbEnding.mp (safeDecoratedWord hI z).2.property
  exact ⟨word.length, (fun i => pathVertex a word i), puncturedSites_spec ⟨hn, hnb⟩ hend
    (safeDecoration_avoids z)⟩

private theorem safeDecoratedWalk_injective {u v a b initial : Sites} (hI : UnitStep initial) :
    Function.Injective (safeDecoratedWalk (u := u) (v := v) (a := a) (b := b) hI) := by
  intro z y hy
  have h := congrArg (fun w : PuncturedIndex u v a b => walkIncrements w.2.val) hy
  simp only [safeDecoratedWalk, walkIncrements_pathVertex] at h
  have hn : (safeDecoratedWord hI z).1 = (safeDecoratedWord hI y).1 := by
    rw [← (mem_nbEnding.mp (safeDecoratedWord hI z).2.property).1,
      ← (mem_nbEnding.mp (safeDecoratedWord hI y).2.property).1, h]
  have hwords : safeDecoratedWord hI z = safeDecoratedWord hI y := by
    apply Sigma.ext hn
    generalize safeDecoratedWord hI z = r at h hn ⊢
    generalize safeDecoratedWord hI y = s at h hn ⊢
    rcases r with ⟨n, w⟩
    rcases s with ⟨m, w'⟩
    dsimp at hn
    subst m
    exact heq_of_eq (Subtype.ext h)
  have hplain := decoratedPath_injective hI hwords
  have hw : z.1 = y.1 := Subtype.ext (congrArg Sigma.fst hplain)
  obtain ⟨w, qs⟩ := z
  obtain ⟨w', rs⟩ := y
  change w = w' at hw
  subst w'
  congr
  funext i
  apply Subtype.ext
  exact congrArg (fun q : SiteSquareLists initial w.val.val i => q.val)
    (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hplain).2) i)

private def insertionRatio (s : ℝ) : ℝ :=
  max (decorationFactor 290 0 / decorationFactor 290 s)
    (decorationFactor 306 0 / decorationFactor 306 s)

private theorem decorationFactor_pos {K s : ℝ} (hK : 290 ≤ K) (hs : 0 ≤ s) (hs' : s ≤ 36) :
    0 < decorationFactor K s := by
  unfold decorationFactor
  have hnum : 0 ≤ K - s := by linarith
  have hden : 0 < (19 : ℝ) ^ 4 - 342 + s := by linarith
  positivity

private theorem insertionRatio_two_ge_one : 1 ≤ insertionRatio 2 := by
  norm_num [insertionRatio, decorationFactor, max_def]

private theorem insertionRatio_end_ge_one : 1 ≤ insertionRatio 36 := by
  norm_num [insertionRatio, decorationFactor, max_def]

private theorem decorationLoss_nonneg : 0 ≤ decorationLoss := by
  change 0 ≤ insertionRatio 36 ^ 2 * insertionRatio 2 ^ 36
  exact mul_nonneg (pow_nonneg (zero_le_one.trans insertionRatio_end_ge_one) _)
    (pow_nonneg (zero_le_one.trans insertionRatio_two_ge_one) _)

private def retainedFactor (u v a : Sites) (w : List Sites) (i : Fin w.length) : ℝ :=
  decorationFactor (if (thirdBack (preceding false w i)).isSome then 290 else 306)
    (squareExclusion (pathVertex a w i) u v)

private theorem retainedFactor_pos (u v a : Sites) (w : List Sites) (i : Fin w.length) :
    0 < retainedFactor u v a w i := by
  apply decorationFactor_pos
  · split <;> norm_num
  · exact Nat.cast_nonneg _
  · exact_mod_cast squareExclusion_le (pathVertex a w i) u v

private theorem retainedInsertion_product {u v a : Sites} (huv : spreadAdj 1 u v)
    {w : List Sites} (hw : SimplePath w) :
    (19 * pTwo) ^ w.length ≤ decorationLoss * ∏ i : Fin w.length, retainedFactor u v a w i := by
  let base (i : Fin w.length) := pathVertex a w i
  let E := Finset.univ.filter (fun i : Fin w.length => base i = u ∨ base i = v)
  let N := Finset.univ.filter (fun i : Fin w.length => base i ∈ nearbyBases u v)
  let charge (i : Fin w.length) :=
    (if i ∈ E then insertionRatio 36 else 1) * (if i ∈ N then insertionRatio 2 else 1)
  have hbase : Function.Injective base := by
    intro i j h
    have he := add_left_cancel h
    by_contra hij
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with hl | hl
    · exact prefix_sum_ne hw.2 hl j.isLt.le he
    · exact prefix_sum_ne hw.2 hl i.isLt.le he.symm
  have hE : E.card ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (s := E) (t := {u, v}) base
      (fun i hi => by simpa [E] using hi) hbase.injOn
    exact h.trans ((Finset.card_insert_le u {v}).trans (by simp))
  have hN : N.card ≤ 36 :=
    (Finset.card_le_card_of_injOn (s := N) (t := nearbyBases u v) base
      (fun _ hi => (Finset.mem_filter.mp hi).2) hbase.injOn).trans (nearbyBases_card huv)
  have hcharge : (∏ i : Fin w.length, charge i) ≤ decorationLoss := by
    change (∏ i : Fin w.length, charge i) ≤ insertionRatio 36 ^ 2 * insertionRatio 2 ^ 36
    simp only [charge, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using
      mul_le_mul (pow_le_pow_right₀ insertionRatio_end_ge_one hE)
        (pow_le_pow_right₀ insertionRatio_two_ge_one hN)
        (pow_nonneg (zero_le_one.trans insertionRatio_two_ge_one) _)
        (pow_nonneg (zero_le_one.trans insertionRatio_end_ge_one) _)
  have hlocal (i : Fin w.length) : insertionFactor w i ≤ charge i * retainedFactor u v a w i := by
    let K : ℝ := if (thirdBack (preceding false w i)).isSome then 290 else 306
    have hK : 290 ≤ K := by dsimp [K]; split <;> norm_num
    have hwhole : insertionFactor w i = decorationFactor K 0 := by
      cases hb : thirdBack (preceding false w i) <;> norm_num [insertionFactor, K, hb, decorationFactor, L₁, L₂]
    have hratio {s : ℝ} (hs₀ : 0 ≤ s) (hs' : s ≤ 36) :
        decorationFactor K 0 ≤ insertionRatio s * decorationFactor K s := by
      apply (div_le_iff₀ (decorationFactor_pos hK hs₀ hs')).mp
      dsimp [K]
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [hwhole]
    change decorationFactor K 0 ≤ charge i * decorationFactor K (squareExclusion (base i) u v)
    have he : i ∈ E ↔ base i = u ∨ base i = v := by simp [E]
    have hn : i ∈ N ↔ base i ∈ nearbyBases u v := by simp [N]
    by_cases h : i ∈ E
    · have hcharge₀ : insertionRatio 36 ≤ charge i := by
        simp only [charge, h, ite_true]
        split
        · exact le_mul_of_one_le_right (zero_le_one.trans insertionRatio_end_ge_one) insertionRatio_two_ge_one
        · rw [mul_one]
      simp only [squareExclusion, he.mp h, ite_true, Nat.cast_ofNat]
      exact (hratio (by norm_num) le_rfl).trans (mul_le_mul_of_nonneg_right hcharge₀
        (decorationFactor_pos hK (by norm_num) le_rfl).le)
    · rw [squareExclusion, ite_eq_right (mt he.mpr h)]
      by_cases hnear : i ∈ N
      · simp only [charge, h, ite_false, hnear, hn.mp hnear, ite_true, one_mul, Nat.cast_ofNat]
        exact hratio (by norm_num) (by norm_num)
      · simp [charge, h, hnear, mt hn.mpr hnear]
  calc
    _ ≤ ∏ i : Fin w.length, insertionFactor w i := insertion_product w hw
    _ ≤ ∏ i : Fin w.length, charge i * retainedFactor u v a w i := by
      apply Finset.prod_le_prod₀
      · intro i _
        unfold insertionFactor
        split <;> norm_num [L₁, L₂]
      · exact fun i _ => hlocal i
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hcharge (Finset.prod_nonneg fun i _ => (retainedFactor_pos u v a w i).le)

private theorem safeDecoration_mass {u v a b initial : Sites} (huv : spreadAdj 1 u v)
    (hI : UnitStep initial) (w : DeletedSimpleEnding u v a b) :
    (ENNReal.ofReal pTwo)^w.val.val.length ≤ ENNReal.ofReal decorationLoss *
      ∑' qs : (i : Fin w.val.val.length) → RetainedSquares
          (forbiddenSquares (pathVertex a w.val.val i) u v) (-(preceding false w.val.val i).headD (-initial))
          (thirdBack (preceding false w.val.val i)) (w.val.val.get i),
        qWeight ^ (safeDecoratedWalk hI ⟨w, qs⟩).1 := by
  let base := w.val.val
  have hlen (z : SafeDecoration initial u v a b) :
      (safeDecoratedWalk hI z).1 = z.1.val.val.length + 4 * (∑ i, (z.2 i).val.length) :=
    ((decoder_correct initial hI false).1 ⟨z.1.val.val, fun i => (z.2 i).val⟩
      ⟨z.1.val.property.1, fun i => (z.2 i).property.1⟩).2.2.1
  have hterm (z : SafeDecoration initial u v a b) :
      qWeight ^ (safeDecoratedWalk hI z).1 =
        qWeight ^ z.1.val.val.length * ∏ i, qWeight ^ (4 * (z.2 i).val.length) := by
    rw [hlen, pow_add, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [tsum_fin_product (fun (i : Fin base.length) (qs : RetainedSquares _ _ _ _) => qWeight ^ (4 * qs.val.length))]
  have hp : ENNReal.ofReal pTwo = qWeight * ENNReal.ofReal (19 * pTwo) := by
    rw [qWeight, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 19)]
    congr 1
    ring
  rw [hp, mul_pow, mul_left_comm (ENNReal.ofReal decorationLoss)]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← ENNReal.ofReal_pow (by norm_num [pTwo] : (0 : ℝ) ≤ 19 * pTwo)]
  calc
    _ ≤ ENNReal.ofReal (decorationLoss * ∏ i : Fin base.length, retainedFactor u v a base i) :=
      ENNReal.ofReal_le_ofReal (retainedInsertion_product huv w.val.property.1)
    _ = ENNReal.ofReal decorationLoss * ∏ i : Fin base.length,
        ENNReal.ofReal (retainedFactor u v a base i) := by
      rw [ENNReal.ofReal_mul decorationLoss_nonneg, ENNReal.ofReal_prod_of_nonneg]
      exact fun _ _ => (retainedFactor_pos u v a base _).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply Finset.prod_le_prod
      intro i _
      have h := preceding_directions hI w.val.property.1 i
      exact retainedSquares_mass (forbiddenSquares_card huv) (squareExclusion_le (pathVertex a base i) u v)
        h.1 (w.val.property.1.1 _ (List.get_mem _ _)) _ h.2

/-- [PROVED] Square insertion for open paths preserves the deleted bond. Only the two endpoints
and at most 36 other sites lose choices, with the total multiplicative loss `decorationLoss`. -/
theorem deletedTau_pTwo_le_puncturedWalk {u v : Sites} (huv : spreadAdj 1 u v) (a b : Sites) :
    deletedTau pTwo u v a b ≤ decorationLoss * puncturedWalkKernel u v (1 / 19) a b := by
  let initial : Sites := basisSite 0
  have hI : UnitStep initial := unitStep_iff_signed.mpr ⟨0, 1, Or.inl rfl, rfl⟩
  let P : unitInterval := ⟨pTwo, by norm_num [pTwo]⟩
  have hbound := (deleted_walk_series P u v a b).trans (calc
    _ ≤ ∑' w : DeletedSimpleEnding u v a b, ENNReal.ofReal decorationLoss * _ :=
      ENNReal.tsum_le_tsum (safeDecoration_mass huv hI)
    _ = ENNReal.ofReal decorationLoss * ∑' z : SafeDecoration initial u v a b, qWeight ^ (safeDecoratedWalk hI z).1 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma' (fun z : SafeDecoration initial u v a b =>
        qWeight ^ (safeDecoratedWalk hI z).1)]
    _ ≤ ENNReal.ofReal decorationLoss * ∑' z : PuncturedIndex u v a b, qWeight ^ z.1 :=
      mul_le_mul_of_nonneg_left (ENNReal.tsum_comp_le_tsum_of_injective (safeDecoratedWalk_injective hI)
        (fun z : PuncturedIndex u v a b => qWeight ^ z.1)) zero_le)
  have hseries : (∑' z : PuncturedIndex u v a b, qWeight ^ z.1) =
      ENNReal.ofReal (puncturedWalkKernel u v (1 / 19) a b) := by
    rw [ENNReal.tsum_sigma', puncturedWalkKernel, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (puncturedWalkKernel_le_full u v a b).1]
    apply tsum_congr
    intro n
    let _ : Fintype (puncturedWalks u v a b n) := (puncturedWalks_finite u v a b n).fintype
    change (∑' _ : ↥(puncturedWalks u v a b n), qWeight ^ n) = _
    rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Set.fintypeCard_eq_ncard,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    rfl
  rw [hseries, ← ENNReal.ofReal_mul decorationLoss_nonneg] at hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal
    (mul_nonneg decorationLoss_nonneg (puncturedWalkKernel_le_full u v a b).2.1))

/-- [PROVED] The deleted-kernel comparison controls the triangle by the cube of the
punctured walk kernel. The triple sums converge by domination by the full Green kernel. -/
theorem deletedTriangle_le_punctured_cube (u v : Site dd)
    (h : ∀ a b, deletedTau pTwo u v a b ≤ decorationLoss * puncturedWalkKernel u v (1 / 19) a b) :
    deletedTriangle u v pTwo ≤ decorationLoss ^ 3 * matrixPow (puncturedWalkKernel u v (1 / 19)) 3 u v := by
  let T := deletedTau pTwo u v
  let B := puncturedWalkKernel u v (1 / 19)
  have hα : ∀ x : Site dd, alpha * G x ≤ G x := fun x =>
    mul_le_of_le_one_left (G_nonneg x) (by norm_num [alpha])
  have hT₀ (a b) : 0 ≤ T a b := measureReal_nonneg
  have hT (a b) : T a b ≤ G (b - a) :=
    (deletedTau_le_tau pTwo u v a b).trans ((claim04_proved.2.1 (b - a)).trans (hα _))
  have hB₀ (a b) : 0 ≤ B a b := (puncturedWalkKernel_le_full u v a b).2.1
  have hB (a b) : B a b ≤ G (b - a) := (puncturedWalkKernel_le_full u v a b).2.2.trans (hα _)
  obtain ⟨hTs, hTc⟩ := matrix_cube_eq_chain_green T hT₀ hT u v
  obtain ⟨hBs, hBc⟩ := matrix_cube_eq_chain_green B hB₀ hB u v
  change matrixPow T 3 u v ≤ decorationLoss ^ 3 * matrixPow B 3 u v
  rw [hTc, hBc, ← tsum_mul_left]
  refine hTs.tsum_le_tsum (fun z => ?_) (hBs.mul_left _)
  have hchain := chainTerm_le h h h hT₀ hT₀ hT₀ u v z
  refine hchain.trans_eq ?_
  unfold chainTerm
  ring

end MSF10
