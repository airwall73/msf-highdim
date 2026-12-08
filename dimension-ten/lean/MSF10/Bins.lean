import MSF10.BootstrapContinuity
import MSF10.InitialPoint

/-! The five continuation intervals and the strict critical-point window in §5. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory ProbabilityTheory Set
open MSF.Highdim (SpreadBond SpreadWgt spreadAdj spreadGraph spreadLaw spreadOpened spreadPc)
open WP2 (Site)
open scoped Classical ENNReal Topology

open private binStartCaps from MSF10.Numeric
open private adj_sub eOne_adj increment_le_of_hasDerivAt J_sum J_nonneg J_summable
  stepSymbol_le_one abs_stepSymbol_le_one from MSF10.OdeBlock
open private chi_one_le signedStep signedStep_injective unitStep_iff_signed from MSF10.Subcritical
open private fourierReal_tsum_cos from MSF10.Continuation
open private fourier_difference_le fourierReal_zero_kernel zero_mem_torusBox
  stepSymbol_lt_one_on_torus from MSF10.BootstrapContinuity
open private spreadLaw_probability spreadWeight_eq_label measurable_reachable measurable_spreadOpened
  from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

private theorem pTwo_pos : 0 < pTwo := by norm_num [pTwo]

section SquareDetours

private abbrev Detour := Fin 9 × Bool

private def detourStep (i : Detour) : Site dd := signedStep (i.1.succ, i.2)

private theorem detourStep_injective : Function.Injective detourStep := by
  intro i j h
  have e := signedStep_injective h
  have h₁ := Fin.succ_injective _ (congrArg (fun z : Fin dd × Bool => z.1) e)
  have h₂ := congrArg (fun z : Fin dd × Bool => z.2) e
  exact Prod.ext h₁ h₂

private theorem detourStep_ne_zero (i : Detour) : detourStep i ≠ 0 := by
  intro h
  have hcoord := congrFun h i.1.succ
  cases hi : i.2 <;> simp [detourStep, signedStep, hi] at hcoord

private theorem detourStep_first_coord (i : Detour) : detourStep i 0 = 0 := by
  simp [detourStep, signedStep]

private theorem eOne_first_coord : eOne (0 : Fin dd) = 1 := by simp [eOne, basisSite]

private def detourVertex (i : Detour) : Fin 4 → Site dd :=
  ![0, detourStep i, detourStep i + eOne, eOne]

private theorem detour_adj (i : Detour) (j : Fin 3) :
    spreadAdj 1 (detourVertex i j.castSucc) (detourVertex i j.succ) := by
  have hstep : spreadAdj 1 0 (detourStep i) := by
    cases hi : i.2 with
    | false => exact unitStep_iff_signed.mpr ⟨i.1.succ, -1, Or.inr rfl, by simp [detourStep, signedStep, hi]⟩
    | true => exact unitStep_iff_signed.mpr ⟨i.1.succ, 1, Or.inl rfl, by simp [detourStep, signedStep, hi]⟩
  fin_cases j
  · exact hstep
  · change spreadAdj 1 (detourStep i) (detourStep i + eOne)
    apply (adj_sub _ _).mpr
    simpa only [add_sub_cancel_left] using eOne_adj
  · change spreadAdj 1 (detourStep i + eOne) eOne
    apply SimpleGraph.Adj.symm (G := spreadGraph dd 1)
    apply (adj_sub _ _).mpr
    simpa only [add_sub_cancel_right] using hstep

private def detourBond (i : Detour × Fin 3) : SpreadBond dd 1 :=
  ⟨s(detourVertex i.1 i.2.castSucc, detourVertex i.1 i.2.succ), detour_adj i.1 i.2⟩

-- The first coordinate distinguishes the two parallel layers of each detour.
private theorem different_layers {x y : Site dd} (hx : x 0 = 0) (hy : y 0 = 1) : x ≠ y := by
  intro he
  have h := congrFun he 0
  rw [hx, hy] at h
  exact zero_ne_one h

private theorem detour_shift_first_coord (i : Detour) : (detourStep i + eOne) 0 = 1 := by
  simp only [Pi.add_apply, detourStep_first_coord, eOne_first_coord, zero_add]

private theorem detourBond_injective : Function.Injective detourBond := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hv := congrArg Subtype.val h
  have h0e : (0 : Site dd) ≠ eOne := different_layers rfl eOne_first_coord
  have h0s (k : Detour) : (0 : Site dd) ≠ detourStep k + eOne := different_layers rfl (detour_shift_first_coord k)
  have hte (k : Detour) : detourStep k ≠ eOne := different_layers (detourStep_first_coord k) eOne_first_coord
  have hts (k l : Detour) : detourStep k ≠ detourStep l + eOne :=
    different_layers (detourStep_first_coord k) (detour_shift_first_coord l)
  have hes (k : Detour) : detourStep k + eOne ≠ eOne := by simpa using detourStep_ne_zero k
  fin_cases a <;> fin_cases b <;>
    simp [detourBond, detourVertex, detourStep_ne_zero, Ne.symm (detourStep_ne_zero _),
      h0e, h0e.symm, h0s, (h0s _).symm, hte, (hte _).symm, hts, (hts _ _).symm, hes, (hes _).symm,
      detourStep_injective.eq_iff] at hv ⊢ <;> exact hv

private theorem detour_avoids_bond (i : Detour) (j : Fin 3) : (detourBond (i, j)).val ≠ s(0, eOne) := by
  have h0e : (0 : Site dd) ≠ eOne := different_layers rfl eOne_first_coord
  have h0s : (0 : Site dd) ≠ detourStep i + eOne := different_layers rfl (detour_shift_first_coord i)
  have hte : detourStep i ≠ eOne := different_layers (detourStep_first_coord i) eOne_first_coord
  have hes : detourStep i + eOne ≠ eOne := by simpa using detourStep_ne_zero i
  fin_cases j <;> simp [detourBond, detourVertex, detourStep_ne_zero, h0e, h0e.symm, h0s.symm, hte, hes]

private theorem detours_failure_bound {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    1 - deletedTau p 0 eOne 0 eOne ≤ (1 - p ^ 3) ^ 18 := by
  let ν := (volume : Measure unitInterval)
  let ν₃ := Measure.infinitePi (fun _ : Fin 3 => ν)
  let A : Set (Fin 3 → unitInterval) := univ.pi fun _ => Iic (⟨p, hp⟩ : unitInterval)
  let N : Set (Detour → Fin 3 → unitInterval) := univ.pi fun _ => Aᶜ
  let labels (ω : SpreadWgt dd 1) (i : Detour) (j : Fin 3) := ω (detourBond (i, j))
  have hlabels : Measurable labels := by unfold labels; fun_prop
  have hmap : (spreadLaw dd 1).map labels = Measure.infinitePi (fun _ : Detour => ν₃) := by
    let e := MeasurableEquiv.curry Detour (Fin 3) unitInterval
    change (spreadLaw dd 1).map (e ∘ fun ω i => ω (detourBond i)) = _
    rw [← Measure.map_map e.measurable (by fun_prop), spreadLaw,
      Measure.map_infinitePi_infinitePi_of_inj detourBond_injective]
    exact Measure.infinitePi_map_curry (fun _ _ => ν)
  have hA : MeasurableSet A := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Iic
  have hN : MeasurableSet N := MeasurableSet.pi countable_univ fun _ _ => hA.compl
  have hAprob : ν₃.real A = p ^ 3 := by
    rw [Measure.real, Measure.infinitePi_pi_univ _ (fun _ => measurableSet_Iic), tprod_fintype]
    simp [ν, unitInterval.volume_Iic, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp.1]
  have hfail : ν₃.real Aᶜ = 1 - p ^ 3 := by rw [measureReal_compl hA, probReal_univ, hAprob]
  have hNprob : (Measure.infinitePi (fun _ : Detour => ν₃)).real N = (1 - p ^ 3) ^ 18 := by
    rw [Measure.real, Measure.infinitePi_pi_univ _ (fun _ => hA.compl), tprod_fintype,
      Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
    change (ν₃.real Aᶜ) ^ Fintype.card Detour = _
    rw [hfail]
    norm_num [Detour]
  let conn : Set (SpreadWgt dd 1) := {ω | Relation.ReflTransGen
    (fun x y => spreadOpened ω p x y ∧ s(x, y) ≠ s(0, eOne)) 0 eOne}
  have hconn : MeasurableSet conn := by
    apply (measurable_reachable ?_ 0 eOne).setOf
    exact fun x y => (measurable_spreadOpened p x y).and measurable_const
  have hsubset : connᶜ ⊆ labels ⁻¹' N := by
    intro ω hω i _ hi
    have hopen (j : Fin 3) : spreadOpened ω p (detourVertex i j.castSucc) (detourVertex i j.succ) ∧
        s(detourVertex i j.castSucc, detourVertex i j.succ) ≠ s(0, eOne) := by
      refine ⟨⟨detour_adj i j, ?_⟩, detour_avoids_bond i j⟩
      rw [spreadWeight_eq_label ω (detour_adj i j)]
      exact hi j (mem_univ j)
    apply hω
    change Relation.ReflTransGen (fun x y => spreadOpened ω p x y ∧ s(x, y) ≠ s(0, eOne)) 0 eOne
    exact .tail (.tail (.single (hopen 0)) (hopen 1)) (hopen 2)
  have h := measureReal_mono (μ := spreadLaw dd 1) hsubset
  rw [measureReal_compl hconn, probReal_univ, ← map_measureReal_apply hlabels hN, hmap, hNprob] at h
  exact h

/-- [PROVED] The eighteen edge-disjoint square detours give `claim03`. -/
theorem claim03_proved : claim03 := by
  intro p hp
  have hp₀ := pTwo_pos.trans_le hp.1
  have hpow : (1 - p ^ 3) ^ 18 ≤ (1 - pTwo ^ 3) ^ 18 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp.2))
      (sub_le_sub_left (pow_le_pow_left₀ pTwo_pos.le hp.1 _) _) _
  have h₁ : cMu * mu p ≤ cMu * p * (1 - pTwo ^ 3) ^ 18 := by
    rw [mu, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((detours_failure_bound ⟨hp₀.le, hp.2⟩).trans hpow)
      (mul_nonneg (by norm_num [cMu]) hp₀.le)
  have h₂ : cMu * p * (1 - pTwo ^ 3) ^ 18 < p := by
    have hnum : cMu * (1 - pTwo ^ 3) ^ 18 < 1 := by norm_num [cMu, pTwo]
    calc
      _ = (cMu * (1 - pTwo ^ 3) ^ 18) * p := by ring
      _ < 1 * p := mul_lt_mul_of_pos_right hnum hp₀
      _ = p := one_mul p
  exact ⟨h₁, h₂, by rw [F1, max_eq_left (h₁.trans h₂.le)]⟩

end SquareDetours

/-- [PROVED] The signed coefficient comparison and Fourier equation give the
denominator, supremum, and inverse-denominator bounds in `claim15`. -/
theorem claim15_proved : claim15 := by
  intro p _ hτ data a s hsplit heq hsum ha hA hR hΦ
  dsimp only
  let A := a + s
  let M := (fun k => |data.Φ k|) '' torusBox
  have hj₀ : stepSymbol 0 = 1 := by
    rw [stepSymbol, fourierReal_tsum_cos (f := J) (by simpa only [abs_of_nonneg (J_nonneg _)] using J_summable)]
    simpa [phase] using J_sum
  have hτ₀ : fourierReal (tau p) 0 = chi p := by
    have hn (x : Site dd) : 0 ≤ tau p x := measureReal_nonneg
    rw [fourierReal_tsum_cos (by simpa only [abs_of_nonneg (hn _)] using hτ)]
    simp [phase, chi]
  have hχ : 0 < chi p := zero_lt_one.trans_le (chi_one_le hτ)
  have hzero : 1 - data.F 0 = data.Φ 0 / chi p := by
    apply (eq_div_iff hχ.ne').mpr
    simpa only [hτ₀] using (heq 0 zero_mem_torusBox).1
  have hzero_pos : 0 < 1 - data.F 0 := hzero ▸ div_pos (hΦ 0 zero_mem_torusBox) hχ
  have hgap (k : Frequency) (hk : k ∈ torusBox) :
      1 - data.F 0 + A * (1 - stepSymbol k) ≤ 1 - data.F k := by
    have hdiff : data.F 0 - data.F k = data.stepF * (1 - stepSymbol k) +
        (fourierReal data.remainderF 0 - fourierReal data.remainderF k) := by
      rw [(hsplit 0).1, (hsplit k).1, hj₀]
      ring
    have hstep := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (stepSymbol_le_one k))
    dsimp [A]
    linarith only [hdiff, hstep, hR k hk]
  have hdenom (k : Frequency) (hk : k ∈ torusBox) : A * (1 - stepSymbol k) ≤ 1 - data.F k := by
    linarith only [hgap k hk, hzero_pos]
  have hpos (k : Frequency) (hk : k ∈ torusBox) : 0 < 1 - data.F k :=
    (add_pos_of_pos_of_nonneg hzero_pos (mul_nonneg hA.le (sub_nonneg.mpr (stepSymbol_le_one k)))).trans_le
      (hgap k hk)
  have hquot (k : Frequency) (hk : k ∈ torusBox) := (heq k hk).2 (hΦ k hk).ne'
  have hM : BddAbove M := by
    refine ⟨|data.constantΦ| + |data.stepΦ| + ∑' x, |data.remainderΦ x|, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    have hrem := fourier_difference_le (g := fun _ => 0) hsum (by simp) k
    simp only [fourierReal_zero_kernel, sub_zero] at hrem
    have hstep : |data.stepΦ * stepSymbol k| ≤ |data.stepΦ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_stepSymbol_le_one k)
    change |data.Φ k| ≤ _
    rw [(hsplit k).2]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right hstep _)) hrem)
  have hsup : sSup ((fun k => (1 - stepSymbol k) * fourierReal (tau p) k) '' torusBox) ≤ sSup M / A := by
    apply csSup_le (Nonempty.image _ ⟨0, zero_mem_torusBox⟩)
    rintro _ ⟨k, hk, rfl⟩
    apply (le_div_iff₀ hA).mpr
    have hu : 0 ≤ fourierReal (tau p) k := by rw [hquot k hk]; exact (div_pos (hΦ k hk) (hpos k hk)).le
    calc
      _ = (A * (1 - stepSymbol k)) * fourierReal (tau p) k := by ring
      _ ≤ (1 - data.F k) * fourierReal (tau p) k := mul_le_mul_of_nonneg_right (hdenom k hk) hu
      _ = data.Φ k := (heq k hk).1
      _ ≤ sSup M := (le_abs_self _).trans (le_csSup hM (mem_image_of_mem _ hk))
  refine ⟨hzero, hzero_pos, hM, fun k hk => ⟨hquot k hk, hdenom k hk⟩, ?_, ?_⟩
  · rw [F2, ← div_eq_inv_mul, mul_comm alpha, ← div_div]
    exact div_le_div_of_nonneg_right hsup (by norm_num [alpha])
  · intro k hk hk₀
    refine ⟨inv_pos.mpr (hpos k hk), ?_⟩
    have h := inv_anti₀ (mul_pos hA (sub_pos.mpr (stepSymbol_lt_one_on_torus hk hk₀))) (hdenom k hk)
    change (1 - data.F k)⁻¹ ≤ A⁻¹ * greenSymbol k
    rw [greenSymbol, mul_comm (A⁻¹)]
    simpa only [mul_inv_rev] using h

private theorem binEndpoint_zero : binEndpoint 0 = pTwo := by simp [binEndpoint]

private theorem binEndpoint_mono : Monotone binEndpoint := by
  intro i j hij
  unfold binEndpoint
  gcongr

/-- [PROVED] The fifth right endpoint has the exact increment in `claim:five-bins`. -/
theorem binEndpoint_five : binEndpoint 5 = pTwo + 787 / 2000000 := by
  simp only [binEndpoint, Nat.cast_ofNat]
  ring

private theorem binEndpoint_five_lt : binEndpoint 5 < 53146 / 10^6 := by
  norm_num [binEndpoint_five, pTwo]

private theorem binEndpoint_lower (n : ℕ) : pTwo ≤ binEndpoint n :=
  binEndpoint_zero ▸ binEndpoint_mono (Nat.zero_le n)

private theorem mem_some_bin {n : ℕ} (hn : n ≤ 5) (hn₀ : 0 < n) {p : ℝ}
    (hp : p ∈ Icc pTwo (binEndpoint n)) :
    ∃ row : Fin 5, row.val < n ∧ p ∈ Icc (binEndpoint row.val) (binEndpoint (row.val + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : binEndpoint n ≤ p
    · exact ⟨⟨n, by omega⟩, Nat.lt_succ_self n, h, hp.2⟩
    · have hpos : 0 < n := by
        by_contra! hzero
        have he : n = 0 := by omega
        rw [he, binEndpoint_zero] at h
        exact h hp.1
      obtain ⟨row, hrow, hmem⟩ := ih (by omega) hpos ⟨hp.1, le_of_not_ge h⟩
      exact ⟨row, hrow.trans (Nat.lt_succ_self n), hmem⟩

private theorem binValues_le {p : ℝ} {cap : Fin 8 → ℝ} (h₁ : F1 p ≤ cap 0)
    (h₂ : F2 p ≤ cap 1) (hW : ∀ i : Fin 6, box p i ≤ cap i.succ.succ) :
    ∀ i, binValues p i ≤ cap i :=
  Fin.cases h₁ (Fin.cases h₂ hW)

private theorem binImproved_lt_assumed (row : Fin 5) (i : Fin 8) :
    binImproved row i < binAssumed row i := by
  fin_cases row <;> fin_cases i <;> norm_num [binImproved, binAssumed]

private theorem binStartCaps_lt_assumed (row : Fin 5) (i : Fin 6) :
    binStartCaps row i < binAssumed row i.succ.succ := by
  cases row using Fin.cases with
  | zero =>
    change initialWeightCaps i < binAssumed 0 i.succ.succ
    fin_cases i <;> norm_num [initialWeightCaps, binAssumed]
  | succ prev =>
    change binAssumed prev.castSucc i.succ.succ < binAssumed prev.succ i.succ.succ
    fin_cases prev <;> fin_cases i <;> norm_num [binAssumed]

private theorem initialFourier_lt_firstCap : (1126388 / 10^6 : ℝ) < binAssumed 0 1 := by
  norm_num [binAssumed]

private theorem binFourierCap_mono : Monotone (fun row : Fin 5 => binAssumed row 1) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at hij
  all_goals norm_num [binAssumed]

private theorem binFourierCap_bound (row : Fin 5) : binAssumed row 1 ≤ 5 / 4 := by
  fin_cases row <;> norm_num [binAssumed]

private theorem binEndpoint_F1_le (row : Fin 5) : 19 * binEndpoint (row.val + 1) ≤ binImproved row 0 := by
  fin_cases row <;> norm_num [binEndpoint, pTwo, binImproved]

private theorem certified_weights (cert : NumericCertificate) (row : Fin 5) {p : ℝ}
    (h : BinBootstrap row p) (i : Fin 6) : box p i ≤ binImproved row i.succ.succ := by
  fin_cases row
  · exact (cert.bin_1 p h i).le
  · exact (cert.bin_2 p h i).le
  · exact (cert.bin_3 p h i).le
  · exact (cert.bin_4 p h i).le
  · exact (cert.bin_5 p h i).le

private theorem bin_row_bounds (h02 : claim02) (cert : NumericCertificate)
    (hinit : F2 pTwo < 1126388 / 10^6)
    (hfourier : ∀ row p, BinBootstrap row p → F2 p ≤ binImproved row 1) (row : Fin 5) :
    ∀ p ∈ Icc (binEndpoint row.val) (binEndpoint (row.val + 1)) ∩ Ico pTwo pc,
      ∀ i, binValues p i ≤ binImproved row i := by
  induction row using (wellFounded_lt (α := Fin 5)).induction with
  | h row earlier =>
    intro p hp
    let a := binEndpoint row.val
    let b := binEndpoint (row.val + 1)
    have ha : a ∈ Ico pTwo pc := ⟨binEndpoint_lower row.val, hp.1.1.trans_lt hp.2.2⟩
    have hstartWeights : ∀ i, box a i < binStartCaps row i := by
      cases row using Fin.cases with
      | zero =>
        change ∀ i, box (binEndpoint 0) i < initialWeightCaps i
        rw [binEndpoint_zero]
        exact cert.initial_caps
      | succ r =>
        intro i
        have hr : r.castSucc < r.succ := Nat.lt_succ_self r.val
        have hmem : a ∈ Icc (binEndpoint r.castSucc.val) (binEndpoint (r.castSucc.val + 1)) ∩ Ico pTwo pc :=
          ⟨right_mem_Icc.mpr (binEndpoint_mono hr.le), ha⟩
        exact (earlier _ hr a hmem i.succ.succ).trans_lt (binImproved_lt_assumed _ _)
    have hprevFourier {q : ℝ} (hq : q ∈ Icc pTwo a) (hqpc : q < pc) : F2 q < binAssumed row 1 := by
      by_cases hzero : row = 0
      · subst row
        have he : q = pTwo := le_antisymm (by simpa only [a, Fin.val_zero, binEndpoint_zero] using hq.2) hq.1
        exact he ▸ hinit.trans initialFourier_lt_firstCap
      · have hpos : 0 < row.val := Nat.pos_of_ne_zero (fun h => hzero (Fin.ext h))
        obtain ⟨prev, hprev, hbin⟩ := mem_some_bin row.isLt.le hpos hq
        have hbound := earlier prev hprev q ⟨hbin, hq.1, hqpc⟩ 1
        exact (hbound.trans_lt (binImproved_lt_assumed prev 1)).trans_le (binFourierCap_mono hprev.le)
    have hF1 {q : ℝ} (hq : q ∈ Ico pTwo pc) (hqb : q ≤ b) : F1 q ≤ binImproved row 0 := by
      rw [(claim03_proved q ⟨hq.1, hq.2.le.trans (spreadPc dd 1).property.2⟩).2.2]
      exact (mul_le_mul_of_nonneg_left hqb (by norm_num)).trans (binEndpoint_F1_le row)
    have hstep (t : ℝ) (ht : t ∈ Icc a b ∩ Ico 0 pc)
        (hlocal : ∀ s ∈ Icc a t, F2 s ≤ binAssumed row 1 ∧ ∀ i, box s i ≤ binAssumed row i.succ.succ) :
        F2 t ≤ binImproved row 1 ∧ ∀ i, box t i ≤ binImproved row i.succ.succ := by
      have hbt : BinBootstrap row t := by
        refine ⟨⟨ht.1, ha.1.trans ht.1.1, ht.2.2⟩, fun i => (hstartWeights i).le, ?_, ?_⟩
        · intro s hs
          have h := hlocal s hs
          exact binValues_le
            ((hF1 ⟨ha.1.trans hs.1, hs.2.trans_lt ht.2.2⟩ (hs.2.trans ht.1.2)).trans (binImproved_lt_assumed row 0).le)
            h.1 h.2
        · intro s hs
          by_cases h : a ≤ s
          · exact (hlocal s ⟨h, hs.2⟩).1
          · exact (hprevFourier ⟨hs.1, le_of_not_ge h⟩ (hs.2.trans_lt ht.2.2)).le
      exact ⟨hfourier row t hbt, certified_weights cert row hbt⟩
    obtain ⟨hF, hW, _⟩ := bootstrap_first_exit h02 (pTwo_pos.le.trans ha.1)
      (hprevFourier ⟨ha.1, le_rfl⟩ ha.2) (fun i => (hstartWeights i).trans (binStartCaps_lt_assumed row i))
      (binImproved_lt_assumed row 1) (fun i => binImproved_lt_assumed row i.succ.succ) hstep
      p ⟨hp.1, pTwo_pos.le.trans hp.2.1, hp.2.2⟩
    exact binValues_le (hF1 hp.2 hp.1.2) hF hW

private theorem chi_start : 15359 / 100 < chi pTwo :=
  claim04_proved.2.2.2.1.trans_le claim04_proved.2.2.2.2

/-- [PROVED] The reciprocal bound and the certified strict sign at the fifth endpoint
exclude criticality there, by continuity of the polynomial upper bound. -/
theorem binEndpoint_upper_of_infrared (cert : NumericCertificate)
    (hIR : ∀ q ∈ Ico pTwo pc, q ≤ binEndpoint 5 → InfraredBound q (alpha * (5 / 4))) :
    pc < binEndpoint 5 := by
  by_contra! hpc
  let M : ℝ := (1054 / 1000)⁻¹ ^ 2 - 63 / 1000
  let B : ℝ := 3 * 20 * (alpha * (5 / 4)) ^ 4 * returnIntegral
  let R (p : ℝ) := 100 / 15359 - 20 * (M * (p - pTwo) - B * (p - pTwo) ^ 2 / 2)
  have hcont : Continuous R := by unfold R; fun_prop
  obtain ⟨_, htest⟩ := exitLengthTests_of_certificate cert (Γ₂ := 5 / 4) (δ := 787 / 100000) (by simp)
  have hdelta : binEndpoint 5 - pTwo = 787 / 2000000 := by rw [binEndpoint_five]; ring
  have hneg : R (binEndpoint 5) < 0 := by
    dsimp only [R]
    rw [hdelta]
    dsimp [M, B]
    linarith only [htest]
  have hnonneg : Ico pTwo (binEndpoint 5) ⊆ {p | 0 ≤ R p} := by
    intro p hp
    have hIRp (q) (hq : q ∈ Icc pTwo p) : InfraredBound q (alpha * (5 / 4)) :=
      hIR q ⟨hq.1, (hq.2.trans_lt hp.2).trans_le hpc⟩ (hq.2.trans hp.2.le)
    have h10 := (claim10_of_claim07 claim07_proved cert p (5 / 4)
      ⟨hp.1, hp.2.trans_le hpc⟩ chi_start hIRp).1
    rw [show pTwo + (p - pTwo) = p by ring] at h10
    obtain ⟨hpos, hle⟩ := h10 (hp.2.le.trans (binEndpoint_five_lt.le.trans (by norm_num)))
    exact hpos.le.trans hle
  have hb : binEndpoint 5 ∈ closure (Ico pTwo (binEndpoint 5)) := by
    have hlt : pTwo < binEndpoint 5 := by rw [binEndpoint_five]; linarith
    rw [closure_Ico hlt.ne]
    exact right_mem_Icc.mpr hlt.le
  exact hneg.not_ge (closure_minimal hnonneg (isClosed_le continuous_const hcont) hb)

/-- [PROVED] On the continued interval the deleted-edge triangle stays below its
stated ceiling, and the susceptibility satisfies the differential inequality in §5. -/
theorem bin_triangle_and_chi (cert : NumericCertificate) (hpc : pc < binEndpoint 5)
    (hIR : ∀ p ∈ Ico pTwo pc, InfraredBound p (alpha * (5 / 4))) :
    ∀ p ∈ Ico pTwo pc,
      (∀ u v : Site dd, spreadAdj 1 u v → deletedTriangle u v p < 83 / 1000) ∧
      DifferentiableAt ℝ chi p ∧ 15 * chi p ^ 2 ≤ deriv chi p := by
  intro p hp
  have hsub : Icc pTwo p ⊆ Ioo (0 : ℝ) pc :=
    fun q hq => ⟨pTwo_pos.trans_le hq.1, hq.2.trans_lt hp.2⟩
  have hIRp (q) (hq : q ∈ Icc pTwo p) := hIR q ⟨hq.1, hq.2.trans_lt hp.2⟩
  have htri (u v : Site dd) (huv : spreadAdj 1 u v) : deletedTriangle u v p < 83 / 1000 := by
    let rate : ℝ := 3 * 20 * (alpha * (5 / 4)) ^ 4 * (405 / 1000)
    have hdiff : deletedTriangle u v p ≤ deletedTriangle u v pTwo + rate * (p - pTwo) := by
      apply increment_le_of_hasDerivAt hp.1
      intro q hq
      obtain ⟨_, _, hd, _⟩ := claim08_proved.2 u v huv pTwo p (alpha * (5 / 4)) hsub hIRp q hq
      exact ⟨_, deletedTriangle_deriv_le_certificate cert huv hsub hIRp hq, hd.hasDerivAt⟩
    have htime : p - pTwo ≤ 787 / 2000000 := by
      have h := hp.2.trans hpc
      rw [binEndpoint_five] at h
      linarith only [h]
    have hbudget := mul_le_mul_of_nonneg_left htime (show 0 ≤ rate by norm_num [rate, alpha])
    have hnum : (63 / 1000 : ℝ) + rate * (787 / 2000000) < 83 / 1000 := by norm_num [rate, alpha]
    linarith only [cert.edge_T u v huv, hdiff, hbudget, hnum]
  obtain ⟨hd, hder⟩ := claim07_proved 0 eOne eOne_adj p (hsub (right_mem_Icc.mpr hp.1))
  have hpos : 0 < 1 + p := by linarith [pTwo_pos, hp.1]
  have htop : p ≤ 54 / 1000 := hp.2.le.trans (hpc.le.trans (binEndpoint_five_lt.le.trans (by norm_num)))
  have hm : (1054 / 1000 : ℝ)⁻¹ ^ 2 ≤ (1 + p)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (inv_anti₀ hpos (by linarith only [htop])) 2
  have h15 : (15 : ℝ) ≤ deriv chi p / chi p ^ 2 := by
    have hnum : (15 : ℝ) < 20 * ((1054 / 1000)⁻¹ ^ 2 - 83 / 1000) := by norm_num
    linarith only [hder, hm, htri 0 eOne eOne_adj, hnum]
  have hχ : 0 < chi p :=
    zero_lt_one.trans_le (chi_one_le (summable_tau_of_claim07 claim07_proved hp))
  exact ⟨htri, hd, (le_div_iff₀ (pow_pos hχ 2)).mp h15⟩

/-- [PROVED] The five weighted bin certificates and the initial and per-bin Fourier
enclosures imply the complete five-bin statement, including the derivative bound. -/
theorem claim16_of_fourier (h02 : claim02) (cert : NumericCertificate)
    (hinit : F2 pTwo < 1126388 / 10^6)
    (hfourier : ∀ row p, BinBootstrap row p → F2 p ≤ binImproved row 1) : claim16 := by
  have hbins := bin_row_bounds h02 cert hinit hfourier
  have hIR (p) (hp : p ∈ Ico pTwo pc) (hpb : p ≤ binEndpoint 5) : InfraredBound p (alpha * (5 / 4)) := by
    obtain ⟨row, _, hrow⟩ := mem_some_bin (n := 5) (by decide) (by decide) ⟨hp.1, hpb⟩
    have hf := (hbins row p ⟨hrow, hp⟩ 1).trans (binImproved_lt_assumed row 1).le
    exact infraredBound_of_F2_le (summable_tau_of_claim07 claim07_proved hp) (hf.trans (binFourierCap_bound row))
  have hpc := binEndpoint_upper_of_infrared cert hIR
  exact ⟨hinit, fun row => ⟨binImproved_lt_assumed row, fun p hp _ => hbins row p hp⟩,
    claim05_proved.2.2, hpc, binEndpoint_five_lt,
    bin_triangle_and_chi cert hpc fun p hp => hIR p hp (hp.2.trans hpc).le⟩

/-- [PROVED] The strict critical-point window with its rational endpoint. -/
theorem critical_window_of_claim16 (h : claim16) : pTwo < pc ∧ pc < pTwo + 787 / 2000000 :=
  ⟨h.2.2.1, binEndpoint_five ▸ h.2.2.2.1⟩

end MSF10
