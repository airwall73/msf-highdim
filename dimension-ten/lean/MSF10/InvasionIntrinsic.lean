import MSF10.Invasion

/-! Comparison of intrinsic arms under thinning in a vertex-restricted graph. -/

noncomputable section

namespace MSF10

open MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal

open private mask measurable_mask thinning_mask_map volume_mask_true pathBond pathBond_weight
  measurable_boundedOpenWitness intrinsic_thinning_retention from MSF10.Invasion
open private source_pc_pos from MSF10.FiniteSource

local notation "μI" => (volume : Measure unitInterval)

/-- Sites reached by open paths of length at most `r` whose vertices all lie in `D`. -/
def restrictedIntrinsicBall (D : Set (Site dd)) (ω : WP2.Wgt dd) (p : ℝ) (r : ℕ)
    (o : Site dd) : Set (Site dd) :=
  {x | ∃ w : WP2.Walk dd, w.len ≤ r ∧ w.atSite 0 = o ∧ w.atSite w.len = x ∧
    w.inside D (WP2.opened ω p)}

/-- The event that the open intrinsic sphere of radius `r` in `D` is nonempty. -/
def restrictedIntrinsicArm (D : Set (Site dd)) (p : ℝ) (r : ℕ) (o : Site dd) :
    Set (WP2.Wgt dd) :=
  {ω | ∃ x ∈ restrictedIntrinsicBall D ω p r o, x ∉ restrictedIntrinsicBall D ω p (r - 1) o}

/-- Thinning preserves the event whenever it preserves the chosen bonds, provided
that the other open bonds can be deleted arbitrarily. -/
private theorem thinning_of_retained_paths {ι : Type*} (A : Set (ι → Bool)) (hA : MeasurableSet A)
    (k : ℕ) (hkeep : ∀ b ∈ A, ∃ F : Finset ι, F.card ≤ k ∧ (∀ e ∈ F, b e = true) ∧
      ∀ c : ι → Bool, (∀ e, c e = true → b e = true) → (∀ e ∈ F, c e = true) → c ∈ A)
    {p r : ℝ} (hp : p ∈ Icc 0 1) (hr : r ∈ Icc 0 1) :
    ENNReal.ofReal r ^ k * Measure.infinitePi (fun _ : ι => μI) (mask p ⁻¹' A) ≤
      Measure.infinitePi (fun _ : ι => μI) (mask (p * r) ⁻¹' A) := by
  let μ := Measure.infinitePi (fun _ : ι => μI)
  let R (x : (ι → unitInterval) × (ι → unitInterval)) (i : ι) := mask p x.1 i && mask r x.2 i
  have hm : Measurable R := measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun pair : Bool × Bool => pair.1 && pair.2)).comp
      (((measurable_pi_iff.mp (measurable_mask p) i).comp measurable_fst).prodMk
        ((measurable_pi_iff.mp (measurable_mask r) i).comp measurable_snd))
  have hEq : (μ.prod μ) (R ⁻¹' A) = μ (mask (p * r) ⁻¹' A) := by
    rw [← Measure.map_apply hm hA, ← Measure.map_apply (measurable_mask _) hA, thinning_mask_map hp hr]
  have hFibre (ω : ι → unitInterval) :
      (mask p ⁻¹' A).indicator (fun _ => ENNReal.ofReal r ^ k) ω ≤ μ (Prod.mk ω ⁻¹' (R ⁻¹' A)) := by
    by_cases h : ω ∈ mask p ⁻¹' A
    · rw [indicator_of_mem h]
      obtain ⟨F, hcard, hOpen, hCert⟩ := hkeep (mask p ω) h
      let S : Set (ι → unitInterval) := (F : Set ι).pi (fun _ => {x | (x : ℝ) ≤ r})
      have hsub : S ⊆ Prod.mk ω ⁻¹' (R ⁻¹' A) := by
        intro ξ hξ
        apply hCert (R (ω, ξ))
        · exact fun i hi => (Bool.and_eq_true_iff.mp hi).1
        · exact fun i hi => Bool.and_eq_true_iff.mpr ⟨hOpen i hi, decide_eq_true_eq.mpr (hξ i hi)⟩
      have hS : μ S = ENNReal.ofReal r ^ F.card := by
        change Measure.infinitePi (fun _ : ι => μI) ((F : Set ι).pi (fun _ => {x | (x : ℝ) ≤ r})) = _
        rw [Measure.infinitePi_pi]
        · simp only [volume_mask_true hr, Finset.prod_const]
        · exact fun _ _ => measurableSet_le continuous_subtype_val.measurable measurable_const
      have hr' : ENNReal.ofReal r ≤ 1 := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.2
      exact (pow_le_pow_right_of_le_one' hr' hcard).trans (hS.symm.le.trans (measure_mono hsub))
    · simp [indicator_of_notMem h]
  change ENNReal.ofReal r ^ k * μ (mask p ⁻¹' A) ≤ μ (mask (p * r) ⁻¹' A)
  rw [← hEq, Measure.prod_apply (hm hA), ← lintegral_indicator_const ((measurable_mask p) hA)]
  exact lintegral_mono hFibre

private def bitIntrinsicBall (D : Set (Site dd)) (o : Site dd) (r : ℕ) (b : WP2.Bond dd → Bool) :
    Set (Site dd) :=
  {x | ∃ w : WP2.Walk dd, w.len ≤ r ∧ w.atSite 0 = o ∧ w.atSite w.len = x ∧
    w.inside D (fun u v => b (pathBond u v) = true)}

private def walkBonds (w : WP2.Walk dd) : Finset (WP2.Bond dd) :=
  (Finset.range w.len).image (fun i => pathBond (w.atSite i) (w.atSite (i + 1)))

private theorem mem_walkBonds (w : WP2.Walk dd) (i : ℕ) (hi : i < w.len) :
    pathBond (w.atSite i) (w.atSite (i + 1)) ∈ walkBonds w :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

private theorem walkBonds_card_le (w : WP2.Walk dd) : (walkBonds w).card ≤ w.len :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

private theorem measurable_bitIntrinsicBall (D : Set (Site dd)) (o x : Site dd) (r : ℕ) :
    MeasurableSet {b | x ∈ bitIntrinsicBall D o r b} := by
  let P (F : Finset (WP2.Bond dd)) := ∃ w : WP2.Walk dd,
    w.len ≤ r ∧ w.atSite 0 = o ∧ w.atSite w.len = x ∧
      w.inside D (fun u v => pathBond u v ∈ F)
  have eq : {b | x ∈ bitIntrinsicBall D o r b} = boundedOpenWitness P r := by
    ext b
    constructor
    · rintro ⟨w, hlen, hs, hf, hD, hEdges⟩
      refine ⟨walkBonds w, (walkBonds_card_le w).trans hlen,
        ⟨w, hlen, hs, hf, hD, fun i hi => ⟨(hEdges i hi).1, mem_walkBonds w i hi⟩⟩, ?_⟩
      intro e he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact (hEdges i (Finset.mem_range.mp hi)).2
    · rintro ⟨F, _, ⟨w, hlen, hs, hf, hD, hEdges⟩, hF⟩
      exact ⟨w, hlen, hs, hf, hD, fun i hi => ⟨(hEdges i hi).1, hF _ (hEdges i hi).2⟩⟩
  rw [eq]
  exact measurable_boundedOpenWitness _ _

private theorem bitIntrinsicBall_mask (D : Set (Site dd)) (ω : WP2.Wgt dd) (p : ℝ) (r : ℕ)
    (o : Site dd) : bitIntrinsicBall D o r (mask p ω) = restrictedIntrinsicBall D ω p r o := by
  ext x
  constructor
  · rintro ⟨w, hlen, hs, hf, hD, hEdges⟩
    refine ⟨w, hlen, hs, hf, hD, fun i hi => ?_⟩
    obtain ⟨ha, he⟩ := hEdges i hi
    exact ⟨ha, ha, (pathBond_weight ω ha).trans_le (decide_eq_true_eq.mp he)⟩
  · rintro ⟨w, hlen, hs, hf, hD, hEdges⟩
    refine ⟨w, hlen, hs, hf, hD, fun i hi => ?_⟩
    obtain ⟨ha, _, he⟩ := hEdges i hi
    exact ⟨ha, decide_eq_true_eq.mpr ((pathBond_weight ω ha) ▸ he)⟩

private theorem measurable_sphere_event {Ω : Type*} [MeasurableSpace Ω]
    {B C : Ω → Set (Site dd)} (hB : ∀ x, MeasurableSet {ω | x ∈ B ω})
    (hC : ∀ x, MeasurableSet {ω | x ∈ C ω}) : MeasurableSet {ω | ∃ x ∈ B ω, x ∉ C ω} := by
  have hEq : {ω | ∃ x ∈ B ω, x ∉ C ω} = ⋃ x : Site dd, {ω | x ∈ B ω} \ {ω | x ∈ C ω} := by
    ext ω
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun x => (hB x).diff (hC x)

private theorem measurable_restrictedIntrinsicBall (D : Set (Site dd)) (p : ℝ) (r : ℕ)
    (o x : Site dd) : MeasurableSet {ω | x ∈ restrictedIntrinsicBall D ω p r o} := by
  simp_rw [← bitIntrinsicBall_mask]
  exact measurable_mask p (measurable_bitIntrinsicBall D o x r)

/-- [PROVED] The vertex-restricted arm event is measurable at every finite radius. -/
theorem measurable_restrictedIntrinsicArm (D : Set (Site dd)) (p : ℝ) (r : ℕ) (o : Site dd) :
    MeasurableSet (restrictedIntrinsicArm D p r o) :=
  measurable_sphere_event (measurable_restrictedIntrinsicBall D p r o)
    (measurable_restrictedIntrinsicBall D p (r - 1) o)

/-- [PROVED] Retaining one geodesic preserves the arm. Every path in the thinned
graph was already available at the original level, so the distance cannot decrease. -/
theorem invasion_intrinsic_arm_thinning {p₀ p : ℝ} (hp₀ : 0 < p₀) (h₀p : p₀ ≤ p) (hp₁ : p ≤ 1)
    (D : Set (Site dd)) (r : ℕ) (o : Site dd) :
    ENNReal.ofReal (p₀ / p) ^ r * WP2.law dd (restrictedIntrinsicArm D p r o) ≤
      WP2.law dd (restrictedIntrinsicArm D p₀ r o) := by
  let A : Set (WP2.Bond dd → Bool) :=
    {b | ∃ x ∈ bitIntrinsicBall D o r b, x ∉ bitIntrinsicBall D o (r - 1) b}
  have hA : MeasurableSet A := measurable_sphere_event
    (fun x => measurable_bitIntrinsicBall D o x r) (fun x => measurable_bitIntrinsicBall D o x (r - 1))
  have hPos := hp₀.trans_le h₀p
  have hRet : p₀ / p ∈ Icc 0 1 := ⟨div_nonneg hp₀.le hPos.le, (div_le_one hPos).mpr h₀p⟩
  have hp (s : ℝ) : mask s ⁻¹' A = restrictedIntrinsicArm D s r o := by
    ext ω
    simp only [A, restrictedIntrinsicArm, mem_preimage, mem_ofPred_eq, bitIntrinsicBall_mask]
  have hkeep : ∀ b ∈ A, ∃ F : Finset (WP2.Bond dd), F.card ≤ r ∧ (∀ e ∈ F, b e = true) ∧
      ∀ c : WP2.Bond dd → Bool, (∀ e, c e = true → b e = true) → (∀ e ∈ F, c e = true) → c ∈ A := by
    rintro b ⟨x, ⟨w, hl, hs, hf, hD, hEdges⟩, hFar⟩
    refine ⟨walkBonds w, (walkBonds_card_le w).trans hl, ?_, ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact (hEdges i (Finset.mem_range.mp hi)).2
    · intro c hsub hF
      refine ⟨x, ⟨w, hl, hs, hf, hD, fun i hi => ⟨(hEdges i hi).1, hF _ (mem_walkBonds w i hi)⟩⟩, ?_⟩
      rintro ⟨v, hvl, hvs, hvf, hvD, hvEdges⟩
      exact hFar ⟨v, hvl, hvs, hvf, hvD, fun i hi => ⟨(hvEdges i hi).1, hsub _ (hvEdges i hi).2⟩⟩
  have h := thinning_of_retained_paths A hA r hkeep ⟨hPos.le, hp₁⟩ hRet
  rwa [show p * (p₀ / p) = p₀ by field, hp, hp] at h

/-- [PROVED] At radius `⌊h⁻¹⌋₊`, the near-critical arm probability in every
fixed vertex restriction is at most a constant times its critical counterpart. -/
theorem invasion_intrinsic_arm_near_critical {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hp : pc + h ≤ 1)
    (D : Set (Site dd)) (o : Site dd) :
    WP2.law dd (restrictedIntrinsicArm D (pc + h) ⌊h⁻¹⌋₊ o) ≤
      ENNReal.ofReal (Real.exp (4 / pc)) * WP2.law dd (restrictedIntrinsicArm D pc ⌊h⁻¹⌋₊ o) := by
  let a := Real.exp (4 / pc)
  have ha : 0 < a := Real.exp_pos _
  have hret₁ : pc / (pc + h) ≤ 1 :=
    (div_le_one (add_pos source_pc_pos hh)).mpr (le_add_of_nonneg_right hh.le)
  have hret : a⁻¹ ≤ (pc / (pc + h)) ^ ⌊h⁻¹⌋₊ := (intrinsic_thinning_retention hh hh₁).trans
    (pow_le_pow_of_le_one (div_nonneg source_pc_pos.le (add_pos source_pc_pos hh).le)
      hret₁ (by omega))
  have hThin := invasion_intrinsic_arm_thinning source_pc_pos (le_add_of_nonneg_right hh.le) hp D ⌊h⁻¹⌋₊ o
  have hENN : (ENNReal.ofReal a)⁻¹ ≤ ENNReal.ofReal (pc / (pc + h)) ^ ⌊h⁻¹⌋₊ := by
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_pow (div_nonneg source_pc_pos.le
      (add_pos source_pc_pos hh).le)]
    exact ENNReal.ofReal_le_ofReal hret
  have hMul := (mul_le_mul' hENN (le_refl (WP2.law dd (restrictedIntrinsicArm D (pc + h) ⌊h⁻¹⌋₊ o)))).trans hThin
  calc
    _ = ENNReal.ofReal a * ((ENNReal.ofReal a)⁻¹ * WP2.law dd (restrictedIntrinsicArm D (pc + h) ⌊h⁻¹⌋₊ o)) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by simpa using ha) ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hMul

end MSF10
