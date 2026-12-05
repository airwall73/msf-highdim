import MSF.Highdim.StatementsA
import MSF.Highdim.Vocabulary

namespace MSF.Highdim

open MeasureTheory
open WP2 (Site)
open private capExponent fewDeletedEdgesProb prefixSites prefixTargetEdgeCount retainedPrefix
  from MSF.Highdim.StatementsA

private theorem retainedPrefix_sites {d R : ℕ} {D : Finset (Site d)}
    {ω : WeakExitWgt R D} {o : D} {n : ℕ} (hn : 1 ≤ n)
    (hRetained : retainedPrefix ω o n) :
    (prefixSites ω o n).Nonempty ∧ prefixSites ω o n ⊆ D := by
  classical
  have visited (j : ℕ) (hj : j < n) :
      (weakPrimVisited ω o j).Nonempty ∧ weakPrimVisited ω o j ⊆ D := by
    induction j with
    | zero => simpa only [weakPrimVisited, Finset.singleton_subset_iff] using
        And.intro (Finset.singleton_nonempty o.val) o.property
    | succ j ih =>
        obtain ⟨_, hSubset⟩ := ih (by omega)
        obtain ⟨z, hz, hAt⟩ := hRetained (j + 1) hj
        cases hEdge : weakPrimEdge ω o j with
        | none => simp [weakPrimAt, hEdge] at hAt
        | some e =>
            have he : e.2 = z := by simpa [weakPrimAt, hEdge] using hAt
            have hVisited :
                weakPrimVisited ω o (j + 1) = insert e.2 (weakPrimVisited ω o j) := by
              change (match weakPrimEdge ω o j with
                | some f => insert f.2 (weakPrimVisited ω o j)
                | none => weakPrimVisited ω o j) = _
              rw [hEdge]
            rw [hVisited, he]
            exact ⟨Finset.insert_nonempty _ _, Finset.insert_subset hz hSubset⟩
  exact visited (n - 1) (by omega)

/-- A measurable cover of the exceptional event has the same measure as the event. -/
private theorem integral_le_add_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {A : Set Ω} {t : ℝ}
    (hf₀ : ∀ ω, 0 ≤ f ω) (hf₁ : ∀ ω, f ω ≤ 1) (ht : 0 ≤ t)
    (hf : ∀ ω ∉ A, f ω ≤ t) :
    (∫ ω, f ω ∂μ) ≤ t + μ.real A := by
  let cover := toMeasurable μ A
  have hCover : MeasurableSet cover := measurableSet_toMeasurable μ A
  let g := cover.indicator (1 : Ω → ℝ)
  have hg : Integrable g μ := (integrable_const (1 : ℝ)).indicator hCover
  calc
    _ ≤ ∫ ω, t + g ω ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all μ hf₀)
        ((integrable_const t).add hg) (ae_of_all μ ?_)
      intro ω
      change f ω ≤ t + g ω
      by_cases hω : ω ∈ cover
      · simp only [g, Set.indicator_of_mem hω, Pi.one_apply]
        exact (hf₁ ω).trans (le_add_of_nonneg_left ht)
      · simp only [g, Set.indicator_of_notMem hω, add_zero]
        exact hf ω (fun h => hω (subset_toMeasurable μ A h))
    _ = t + μ.real A := by
      have hMass : (∫ ω, g ω ∂μ) = μ.real cover := integral_indicator_one hCover
      rw [integral_add (integrable_const t) hg, integral_const, probReal_univ, one_smul, hMass]
      simp only [cover, measureReal_def, measure_toMeasurable]

private noncomputable def escapeRate (b γ v : ℝ) : ℝ := b ^ (2 : ℕ) * v / (1 + b * v ^ γ)

private theorem escapeRate_le_of_le {b γ M v : ℝ} (hb : 0 < b) (hγ : γ ≤ 1)
    (hM : 0 < M) (hMv : M ≤ v) : escapeRate b γ M ≤ escapeRate b γ v := by
  have hv := hM.trans_le hMv
  have hPower := Real.rpow_le_rpow_of_nonpos hM hMv (sub_nonpos.mpr hγ)
  rw [Real.rpow_sub_one hv.ne', Real.rpow_sub_one hM.ne'] at hPower
  have hCross := (div_le_div_iff₀ hv hM).mp hPower
  unfold escapeRate
  refine (div_le_div_iff₀ (by positivity) (by positivity)).2 ?_
  calc
    _ = b ^ 2 * (M + b * (v ^ γ * M)) := by ring
    _ ≤ b ^ 2 * (v + b * (M ^ γ * v)) :=
      mul_le_mul_of_nonneg_left (add_le_add hMv (mul_le_mul_of_nonneg_left hCross hb.le))
        (sq_nonneg b)
    _ = _ := by ring

private theorem min_div_two_le_escapeRate {b γ M : ℝ} (hb : 0 < b) (hM : 0 < M) :
    min (b ^ (2 : ℕ) * M) (b * M ^ (1 - γ)) / 2 ≤ escapeRate b γ M := by
  let a := b * M ^ γ
  let numerator := b ^ (2 : ℕ) * M
  let s := min numerator (b * M ^ (1 - γ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hs : 0 ≤ s := le_min (by dsimp only [numerator]; positivity) (by positivity)
  have hsa : s * a ≤ numerator := calc
    _ ≤ (b * M ^ (1 - γ)) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha
    _ = b ^ 2 * (M ^ (1 - γ) * M ^ γ) := by dsimp only [a]; ring
    _ = numerator := by rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
  have hDenom : 1 + a ≤ 2 * max 1 a := calc
    _ ≤ max 1 a + max 1 a := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = _ := by ring
  change s / 2 ≤ numerator / (1 + a)
  refine (div_le_div_iff₀ (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one ha)).2 ?_
  calc
    _ ≤ s * (2 * max 1 a) := mul_le_mul_of_nonneg_left hDenom hs
    _ = 2 * (s * max 1 a) := by ring
    _ = 2 * max s (s * a) := by rw [mul_max_of_nonneg _ _ hs, mul_one]
    _ ≤ 2 * numerator := mul_le_mul_of_nonneg_left (max_le (min_le_left _ _) hsa) (by norm_num)
    _ = _ := mul_comm _ _

/-- Combine the fixed-set escape bound and the two target estimates to transfer the capacity tail. -/
theorem prefixTransfer_of_inputs :
    paperLemWeakEscape → paperLemTargetManyEdges → paperLemTargetFewEdges →
      paperPropPrefixTransfer := by
  classical
  intro escape many few d R mf
  obtain ⟨c, hc, C, hC, escapeBound⟩ := escape d R mf
  let ε := c / 2 / C
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεC : C * ε = c / 2 := by
    rw [mul_comm C ε]
    exact div_mul_cancel₀ _ hC.ne'
  let δ := min (ε / 2) (c / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ / 2, by positivity, 1 + Real.exp C, by positivity, ?_⟩
  intro armMax cCube absorbCoeff cut D o b hb hbMax n M hn hM
  let γ := capExponent d
  have hd : (6 : ℝ) < (d : ℝ) := by exact_mod_cast mf.dim_gt_six
  have hγ : γ ≤ 1 := by
    change 2 / ((d : ℝ) - 2) ≤ 1
    exact (div_le_one (by linarith only [hd])).2 (by linarith only [hd])
  have hPc : 0 ≤ (spreadPc d R : ℝ) := (spreadPc d R).property.1
  have hbOne : b ≤ 1 := by linarith only [hPc, hb, hbMax, cut.b_max_bounds.2.2]
  have hpBar : (spreadPc d R : ℝ) + b < 1 := by
    linarith only [hb, hbMax, cut.b_max_bounds.2.2]
  let Λ := escapeRate b γ M
  have hΛ : 0 < Λ := by dsimp only [Λ, escapeRate]; positivity
  let m := ⌈ε * Λ / b⌉₊
  have hCeilArg : 0 < ε * Λ / b := by positivity
  have hm : 1 ≤ m := Nat.ceil_pos.mpr hCeilArg
  have hLower : ε * Λ ≤ b * (m : ℝ) := by
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp (Nat.le_ceil (ε * Λ / b))
  have hUpper : b * (m : ℝ) ≤ ε * Λ + b := calc
    _ ≤ b * (ε * Λ / b + 1) :=
      mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hCeilArg.le).le hb.le
    _ = _ := by rw [mul_add, mul_one, mul_comm b (ε * Λ / b), div_mul_cancel₀ _ hb.ne']

  let μ := weakExitLaw R D
  let : IsProbabilityMeasure (weakExitLaw R D) := by
    unfold weakExitLaw
    refine @Measure.instIsProbabilityMeasureForallInfinitePi _ _ _ _ ?_
    intro e
    split <;> infer_instance
  let bad : Set (WeakExitWgt R D) := {ω | retainedPrefix ω o n ∧ Cap (prefixSites ω o n) < M}
  let manyEvent : Set (WeakExitWgt R D) :=
    {ω | n ≤ X_b ω o b ∧ m ≤ prefixTargetEdgeCount ω o b n}
  let fewEvent : Set (WeakExitWgt R D) :=
    {ω | n ≤ X_b ω o b ∧ prefixTargetEdgeCount ω o b n < m}
  have hSplit : {ω : WeakExitWgt R D | n ≤ X_b ω o b} ⊆ manyEvent ∪ fewEvent := by
    intro ω hω
    exact (le_or_gt m (prefixTargetEdgeCount ω o b n)).elim
      (fun h => Or.inl ⟨hω, h⟩) (fun h => Or.inr ⟨hω, h⟩)
  have hMany : μ.real manyEvent ≤ Real.exp (-b / 2 * (m : ℝ)) :=
    (many d R mf armMax cCube absorbCoeff cut D o b hb hbMax n m hn hm).trans
      (WP2.PrefixAssembly.largeContact_factor_le_exp hPc hb hpBar m)
  let ψ : WeakExitWgt R D → ℝ := fun ω =>
    if retainedPrefix ω o n then fewDeletedEdgesProb R D (prefixSites ω o n) b m else 0
  have hProb (ω : WeakExitWgt R D) : 0 ≤ ψ ω ∧ ψ ω ≤ 1 := by
    dsimp only [ψ]
    split
    · exact ⟨measureReal_nonneg, measureReal_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hEscape (ω : WeakExitWgt R D) (hω : ω ∉ bad) :
      ψ ω ≤ Real.exp (C * b * (m : ℝ) - c * Λ) := by
    by_cases hRetained : retainedPrefix ω o n
    · have hCap : M ≤ Cap (prefixSites ω o n) := le_of_not_gt fun h => hω ⟨hRetained, h⟩
      obtain ⟨hNonempty, hSubset⟩ := retainedPrefix_sites hn hRetained
      have hFixed := (escapeBound armMax cCube absorbCoeff cut D b hb hbMax
        (prefixSites ω o n) hNonempty hSubset).2.2.2 m hm
      dsimp only [ψ]
      rw [if_pos hRetained]
      refine hFixed.trans (Real.exp_le_exp.mpr ?_)
      change C * b * (m : ℝ) - c * escapeRate b γ (Cap (prefixSites ω o n)) ≤ _
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (escapeRate_le_of_le hb hγ hM hCap) hc.le) _
    · dsimp only [ψ]
      rw [if_neg hRetained]
      exact (Real.exp_pos _).le
  have hFew : μ.real fewEvent ≤ Real.exp (C * b * (m : ℝ) - c * Λ) + μ.real bad :=
    (few d R mf armMax cCube absorbCoeff cut D o b hb hbMax n m hn hm).trans
      (integral_le_add_measure (fun ω => (hProb ω).1) (fun ω => (hProb ω).2) (Real.exp_pos _).le hEscape)

  let scale := min (b ^ (2 : ℕ) * M) (b * M ^ (1 - γ))
  have hScale : δ / 2 * scale ≤ δ * Λ := calc
    _ = δ * (scale / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (min_div_two_le_escapeRate hb hM) hδ.le
  let tail := Real.exp (-(δ / 2) * scale)
  have hManyTail : Real.exp (-b / 2 * (m : ℝ)) ≤ tail := by
    apply Real.exp_le_exp.mpr
    have hδΛ : δ * Λ ≤ (ε / 2) * Λ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hΛ.le
    nlinarith only [hLower, hδΛ, hScale]
  have hFewTail : Real.exp (C * b * (m : ℝ) - c * Λ) ≤ Real.exp C * tail := by
    dsimp only [tail]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hδΛ : δ * Λ ≤ (c / 2) * Λ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hΛ.le
    have hPenalty := mul_le_mul_of_nonneg_left hUpper hC.le
    rw [mul_add, ← mul_assoc C ε, hεC] at hPenalty
    have hCb := mul_le_of_le_one_right hC.le hbOne
    nlinarith only [hδΛ, hScale, hPenalty, hCb]
  change μ.real {ω | n ≤ X_b ω o b} ≤ (1 + Real.exp C) * tail + μ.real bad
  calc
    _ ≤ μ.real (manyEvent ∪ fewEvent) := measureReal_mono hSplit
    _ ≤ μ.real manyEvent + μ.real fewEvent := measureReal_union_le _ _
    _ ≤ tail + (Real.exp C * tail + μ.real bad) :=
      add_le_add (hMany.trans hManyTail) (hFew.trans (add_le_add hFewTail le_rfl))
    _ = _ := by ring

end MSF.Highdim
