import Insertion.Generations

/-! B06–B11, lines 953–992. Group the polygon charges by ancestor depth
and partition the rejection events before summing the depth bounds. -/
noncomputable section
namespace C710.Search

open MeasureTheory Numeric StartingPoint Punctured
open MSF10.Subcritical MSF10.Exploration
open scoped Classical ENNReal
open private ChargeIndex chargeLeftWord indexedCharge armCharge measurableSet_armCharge
  rejection_sub_charge_union measurableSet_coinRejected polygonWeight_nonneg
  degree_charge_le allowedPolygons_card AllowedWord SplitIndex splitEvent
  tsum_option_ennreal coinRetained_none coinRetained_some from MSF10.Subcritical

private abbrev Index := ChargeIndex 10
private abbrev fiber (a : Word) (n : ℕ) :=
  {t : Index // chargeLeftWord t = a.val ∧ depth t.1 = n}

private def covered (a : Word) (n : ℕ) :=
  {ω | coinRejected earlier ω a} ∩ ⋃ t : fiber a n, indexedCharge earlier t.val

private theorem measurable_covered (a : Word) (n : ℕ) : MeasurableSet (covered a n) :=
  (measurableSet_coinRejected _ _).inter
    (MeasurableSet.iUnion fun _ => measurableSet_armCharge _ _ _ _)

private theorem all_depths (a : Word) :
    ⋃ n, covered a n = {ω | coinRejected earlier ω a} := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun n => Set.inter_subset_left) ?_
  intro ω hr
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (rejection_sub_charge_union earlier a hr)
  exact Set.mem_iUnion.mpr ⟨depth t.val.1,hr,Set.mem_iUnion.mpr ⟨⟨t.val,t.property,rfl⟩,ht⟩⟩

/-- Count a rejection once, at the first depth that certifies its polygon. -/
private def bill (n : ℕ) := ∑' a : Word, μ (disjointed (covered a) n)

private theorem conservation : ∑' n, bill n = ∑' a, rejection a := by
  unfold bill
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← measure_iUnion (disjoint_disjointed _) (MeasurableSet.disjointed (measurable_covered a)),
    iUnion_disjointed, all_depths]
  rfl

private def mass (t : Index) := μ (indexedCharge earlier t)

private theorem depth_cost (n : ℕ) :
    bill n ≤ ∑' t : Index, if depth t.1 = n then mass t else 0 := by
  let f (a : Word) (t : Index) :=
    if chargeLeftWord t = a.val ∧ depth t.1 = n then mass t else 0
  have hcover (a : Word) : μ (disjointed (covered a) n) ≤ ∑' t, f a t := by
    have he : disjointed (covered a) n ⊆ ⋃ t : fiber a n, indexedCharge earlier t.val :=
      Set.Subset.trans (disjointed_le _ _) Set.inter_subset_right
    refine ((measure_mono he).trans (measure_iUnion_le _)).trans_eq ?_
    exact (tsum_subtype {t | chargeLeftWord t = a.val ∧ depth t.1 = n} mass).trans
      (tsum_congr fun t => by simp [Set.indicator, f])
  apply (ENNReal.tsum_le_tsum hcover).trans
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun t => ?_
  by_cases ht : ∃ a : Word, chargeLeftWord t = a.val
  · obtain ⟨a,ha⟩ := ht
    have he (b : Word) : chargeLeftWord t = b.val ↔ b = a := by rw [ha, Subtype.ext_iff, eq_comm]
    by_cases hd : depth t.1 = n <;> simp [f,he,hd]
  · have he (b : Word) : chargeLeftWord t ≠ b.val := fun h => ht ⟨b,h⟩
    simp [f,he]

private def budget := polygonBudget 10 pStar
private def ρ (u : Option Word) : ℝ := if u = none then 1 else 18/20

private theorem ancestor_bound (u : Option Word) :
    (∑' t : Σ n : ℕ, SplitIndex n × AllowedWord 10 u n, mass ⟨u,t⟩) ≤
      μ {ω | coinRetained earlier ω u} * ENNReal.ofReal (ρ u) * ENNReal.ofReal budget := by
  have hρ : 0 ≤ ρ u := by cases u <;> norm_num [ρ]
  have hterm (n : ℕ) : 0 ≤ polygonTerm 10 pStar n :=
    mul_nonneg (mul_nonneg (polygonWeight_nonneg earlier n) (Nat.cast_nonneg _))
      (pow_nonneg earlier.property.1 _)
  have hseries : (∑' n, ENNReal.ofReal (polygonTerm 10 pStar n)) = ENNReal.ofReal budget :=
    (ENNReal.ofReal_tsum_of_nonneg hterm MSF10.subcrit08_proved.1).symm
  rw [ENNReal.tsum_sigma (fun n t => mass ⟨u,n,t⟩)]
  simp only [ENNReal.tsum_prod', mass, indexedCharge]
  rw [← hseries, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hc : (Fintype.card (AllowedWord 10 u n) : ℝ≥0∞) =
      ENNReal.ofReal (ρ u) * ENNReal.ofReal (polygonCount 10 n : ℝ) := by
    rw [← ENNReal.ofReal_mul hρ]
    unfold ρ
    rw [← allowedPolygons_card n u, ENNReal.ofReal_natCast, Fintype.card_coe]
  refine (degree_charge_le earlier u n).trans_eq ?_
  change _ = _ * ENNReal.ofReal (polygonTerm 10 (earlier : ℝ) n)
  rw [hc, polygonTerm, ENNReal.ofReal_mul (mul_nonneg (polygonWeight_nonneg earlier n) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (polygonWeight_nonneg earlier n), ENNReal.ofReal_pow earlier.property.1]
  ac_rfl

private theorem depth_bound (n : ℕ) :
    bill n ≤ (if n = 0 then ENNReal.ofReal budget else 0) +
      ENNReal.ofReal (18/20) * ENNReal.ofReal budget *
        ∑' a : Word, if a.val.length = n then acceptance a else 0 := by
  apply (depth_cost n).trans
  let price := fun u : Option Word =>
    μ {ω | coinRetained earlier ω u} * ENNReal.ofReal (ρ u) * ENNReal.ofReal budget
  have h (u : Option Word) :
      (∑' t : Σ k : ℕ, SplitIndex k × AllowedWord 10 u k,
        if depth u = n then mass ⟨u,t⟩ else 0) ≤ if depth u = n then price u else 0 := by
    by_cases he : depth u = n
    · simp only [he, ite_true]
      exact ancestor_bound u
    · simp [he]
  rw [ENNReal.tsum_sigma (fun u t => if depth u = n then mass ⟨u,t⟩ else 0)]
  apply (ENNReal.tsum_le_tsum h).trans_eq
  rw [tsum_option_ennreal, ← ENNReal.tsum_mul_left]
  simp only [price, ρ, coinRetained_none, Set.ofPred_true, measure_univ, ite_true, reduceCtorEq,
    ite_false, ENNReal.ofReal_one, one_mul, coinRetained_some, depth_some,
    show depth none = 0 from rfl, eq_comm (a := 0) (b := n), acceptance, mul_ite, mul_zero]
  congr 1
  refine tsum_congr fun a => ?_
  split <;> first | rfl | ac_rfl

private theorem budget_nonneg : 0 ≤ budget := by
  exact tsum_nonneg fun n =>
    mul_nonneg (mul_nonneg (polygonWeight_nonneg earlier n) (Nat.cast_nonneg _))
      (pow_nonneg earlier.property.1 _)

/-- The root charge and charges at all nonroot depths have exactly the
required total and use the common B22 budget. -/
private def allocation : Charges.Allocation (mean acceptance) (mean rejection) budget where
  root := (bill 0).toReal
  byDepth n := (bill (n+1)).toReal
  conserved := by
    have h := sum_finite (f := bill) (by rw [conservation]; exact rejected_finite)
    rw [conservation, ← layers rejection] at h
    have hr := sum_finite (f := layer rejection) (by rw [layers]; exact rejected_finite)
    rw [show ∑' n, mean rejection n = _ from hr.tsum_eq, ← h.tsum_eq,
      h.summable.tsum_eq_zero_add, add_sub_cancel_left]
    exact ((summable_nat_add_iff 1).mpr h.summable).hasSum
  root_le := by
    have h (a : Word) : a.val.length ≠ 0 := depth_pos a
    exact ENNReal.toReal_le_of_le_ofReal budget_nonneg (by simpa [h] using depth_bound 0)
  depth_le n := by
    have h : bill (n+1) ≤ ENNReal.ofReal (18/20) * ENNReal.ofReal budget * layer acceptance n :=
      by simpa [layer] using depth_bound (n+1)
    have hf := finite_layer accepted_total.1 n
    refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal budget_nonneg,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 18/20), mean]
    ring

/-- B05, B06, CHARGE and B22, lines 938–992 and 1038. -/
theorem charges : Punctured.ChargeEstimate :=
  ⟨_,_,_,_,exploration,⟨allocation⟩,Transfer.budget_lt⟩

end C710.Search
