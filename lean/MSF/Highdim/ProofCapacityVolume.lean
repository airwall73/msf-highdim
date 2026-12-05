import MSF.Highdim.StatementsB
import MSF.Highdim.ProofCountCap
import MSF.Highdim.Vocabulary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site rad)
open scoped BigOperators

open private capExponent from MSF.Highdim.StatementsA
open private isVolumeExponent measurable_X_b preContactMoment V_b_subset_domain
  weakExitLaw_isProbabilityMeasure weakPrefixRetained weakPrefixSites from MSF.Highdim.StatementsB

private theorem stretchedExp_le_rpow {c a p : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-(c * x ^ a)) ≤ K * x ^ (-p) := by
  let m := ⌈p / a⌉₊
  have hm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨(m.factorial : ℝ) / c ^ m, div_pos hm (pow_pos hc _), ?_⟩
  intro x hx
  have hx₀ := zero_lt_one.trans_le hx
  have hp : p ≤ a * (m : ℝ) := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil (p / a))
  have hPower : x ^ p ≤ (x ^ a) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hx hp
  have hExp : c ^ m * x ^ p ≤ Real.exp (c * x ^ a) * (m.factorial : ℝ) := by
    calc
      _ ≤ (c * x ^ a) ^ m := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hPower (pow_nonneg hc.le _)
      _ ≤ _ := (div_le_iff₀ hm).mp (Real.pow_div_factorial_le_exp (c * x ^ a)
        (mul_nonneg hc.le (Real.rpow_nonneg hx₀.le _)) m)
  calc
    _ = 1 / Real.exp (c * x ^ a) := by rw [Real.exp_neg, one_div]
    _ ≤ (m.factorial : ℝ) / (c ^ m * x ^ p) :=
      (div_le_div_iff₀ (Real.exp_pos _) (mul_pos (pow_pos hc _) (Real.rpow_pos_of_pos hx₀ _))).mpr
        (by rw [one_mul, mul_comm (m.factorial : ℝ)]; exact hExp)
    _ = _ := by rw [Real.rpow_neg hx₀.le, ← div_eq_mul_inv, div_div]

/-- Integrate the tail of the scaled moment. Above one the tail decays as `t⁻²`. -/
private theorem moment_le_of_scaled_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ} {j : ℕ} (hj : 0 < j)
    (hX : Integrable (fun ω => (X ω : ℝ) ^ j) μ) {s K : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (tail : ∀ n : ℕ, 1 ≤ s * (n : ℝ) →
      μ.real {ω | n ≤ X ω} ≤ K * (s * (n : ℝ)) ^ (-(2 * (j : ℝ)))) :
    (∫ ω, (X ω : ℝ) ^ j ∂μ) ≤ ((1 + K) * Real.pi) * (s ^ j)⁻¹ := by
  let Y (ω : Ω) := (s * (X ω : ℝ)) ^ j
  have hY : Integrable Y μ := by simpa only [Y, mul_pow] using hX.const_mul (s ^ j)
  have hBound : (∫ ω, Y ω ∂μ) ≤ (1 + K) * Real.pi := by
    rw [hY.integral_eq_integral_meas_lt (ae_of_all _ fun _ => by dsimp only [Y]; positivity)]
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), (2 * (1 + K)) * (1 + t ^ 2)⁻¹ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
          (integrable_inv_one_add_sq.const_mul _).integrableOn
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        change 0 < t at ht
        have hDenom : 0 < 1 + t ^ (2 : ℕ) := by positivity
        change μ.real {ω | t < Y ω} ≤ (2 * (1 + K)) * (1 + t ^ (2 : ℕ))⁻¹
        rw [← div_eq_mul_inv]
        by_cases ht₁ : t ≤ 1
        · apply (measureReal_le_one (μ := μ)).trans
          apply (le_div_iff₀ hDenom).mpr
          have hSquare : t ^ (2 : ℕ) ≤ 1 := by
            simpa only [one_pow] using pow_le_pow_left₀ ht.le ht₁ 2
          linarith only [hSquare, hK]
        · have ht₁' : 1 ≤ t := (lt_of_not_ge ht₁).le
          let x := t ^ (1 / (j : ℝ))
          let n := ⌈x / s⌉₊
          have hx : 1 ≤ x := Real.one_le_rpow ht₁' (by positivity)
          have hx₀ := zero_lt_one.trans_le hx
          have hxn : x ≤ s * (n : ℝ) := by
            calc
              x ≤ (n : ℝ) * s := (div_le_iff₀ hs).mp (Nat.le_ceil (x / s))
              _ = _ := mul_comm _ _
          have hj₀ : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
          have hPow : x ^ j = t := by
            dsimp only [x]
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div_mul_cancel hj₀.ne', Real.rpow_one]
          have hSubset : {ω | t < Y ω} ⊆ {ω | n ≤ X ω} := by
            intro ω hω
            apply Nat.ceil_le.mpr
            apply (div_le_iff₀ hs).mpr
            rw [mul_comm (X ω : ℝ) s]
            exact (pow_le_pow_iff_left₀ hx₀.le (by positivity) hj.ne').mp
              (hPow.trans_le (le_of_lt hω))
          have hPower : (s * (n : ℝ)) ^ (-(2 * (j : ℝ))) ≤ (t ^ (2 : ℕ))⁻¹ := by
            calc
              _ ≤ x ^ (-(2 * (j : ℝ))) :=
                Real.rpow_le_rpow_of_nonpos hx₀ hxn (neg_nonpos.mpr (by positivity))
              _ = _ := by
                rw [Real.rpow_neg hx₀.le,
                  show 2 * (j : ℝ) = ((j * 2 : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_natCast, pow_mul, hPow]
          refine (measureReal_mono hSubset).trans ((tail n (hx.trans hxn)).trans ?_)
          refine (mul_le_mul_of_nonneg_left hPower hK).trans ?_
          rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos ht) hDenom]
          have hSquare : 1 ≤ t ^ (2 : ℕ) := by
            simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) ht₁' 2
          nlinarith only [hSquare, mul_nonneg hK (sub_nonneg.mpr hSquare)]
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
        ring
  simp only [Y, mul_pow, integral_const_mul] at hBound
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _), mul_comm]
  exact hBound

private theorem dim_rate_gt_half {d R : ℕ} (mf : MeanField d R) :
    (1 / 2 : ℝ) < 1 - capExponent d := by
  have hd : (6 : ℝ) < d := by exact_mod_cast mf.dim_gt_six
  have h := (div_lt_iff₀ (show 0 < (d : ℝ) - 2 by linarith)).mpr
    (show (2 : ℝ) < (1 / 2) * ((d : ℝ) - 2) by linarith)
  unfold capExponent
  linarith only [h]

private theorem volumeExponent_of_capacity_tail {d R : ℕ} (mf : MeanField d R)
    {armMax c_cube absorbCoeff : ℝ} (cut : Cutoffs d R armMax c_cube absorbCoeff)
    (transfer : paperPropPrefixTransfer) {A : ℝ} (hA : 0 < A)
    (capacity : ∀ H : ℝ, 0 < H → ∃ c_H : ℝ, 0 < c_H ∧ ∃ C_H : ℝ, 0 < C_H ∧
      ∀ D : Finset (Site d), ∀ (o : D), ∀ n : ℕ, 1 ≤ n →
        (weakExitLaw R D).real {ω | weakPrefixRetained ω o n ∧
          Cap (weakPrefixSites ω o n) < c_H * (n : ℝ) ^ A} ≤ C_H * (n : ℝ) ^ (-H)) :
    isVolumeExponent d R cut.h_0 (2 / A) := by
  intro j hj
  let p := 2 * (j : ℝ)
  let H := p + 1
  let κ := 1 - capExponent d
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hκ : (1 / 2 : ℝ) < κ := dim_rate_gt_half mf
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans hκ
  obtain ⟨c, hc, C, hC, hTransfer⟩ := transfer d R mf
  obtain ⟨c_H, hc_H, C_H, hC_H, hCapacity⟩ := capacity H (by dsimp only [H]; positivity)
  obtain ⟨K₁, hK₁, hExp₁⟩ := stretchedExp_le_rpow (p := p) (mul_pos hc hc_H) hA
  obtain ⟨K₂, hK₂, hExp₂⟩ := stretchedExp_le_rpow (p := p)
    (mul_pos hc (Real.rpow_pos_of_pos hc_H κ)) (mul_pos hA hκ₀)
  let K := C * (K₁ + K₂) + C_H
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨(1 + K) * Real.pi, mul_pos (by linarith only [hK]) Real.pi_pos, ?_⟩
  intro D o b hb hb₀
  have hbMax := hb₀.trans cut.ordered.2.2
  have hb₁ : b ≤ 1 := by
    have hpc : 0 ≤ (spreadPc d R : ℝ) := (spreadPc d R).property.1
    linarith only [hb, hbMax, cut.b_max_bounds.2.2, hpc]
  let s := b ^ (2 / A)
  have hs : 0 < s := Real.rpow_pos_of_pos hb _
  have hs₁ : s ≤ 1 := Real.rpow_le_one hb.le hb₁ (by positivity)
  let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
  have hIntegrable : Integrable (fun ω => (X_b ω o b : ℝ) ^ j) (weakExitLaw R D) := by
    refine (integrable_const ((D.card : ℝ) ^ j)).mono_nonneg
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_X_b o b)).pow_const j).aestronglyMeasurable
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun ω => ?_)
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) j
    simpa only [X_b, Set.ncard_coe_finset] using
      Set.ncard_le_ncard (V_b_subset_domain ω o b) D.finite_toSet
  -- Both stretched exponentials have a uniform power bound at the scale `s * n`.
  have hTail (n : ℕ) (hn : 1 ≤ s * (n : ℝ)) :
      (weakExitLaw R D).real {ω | n ≤ X_b ω o b} ≤ K * (s * (n : ℝ)) ^ (-p) := by
    let x := s * (n : ℝ)
    let M := c_H * (n : ℝ) ^ A
    have hxn : x ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hs₁
    have hnReal : 1 ≤ (n : ℝ) := hn.trans hxn
    have hnNat : 1 ≤ n := by exact_mod_cast hnReal
    have hM : 0 < M := mul_pos hc_H (Real.rpow_pos_of_pos (zero_lt_one.trans_le hnReal) _)
    have hPower : (n : ℝ) ^ (-H) ≤ x ^ (-p) := by
      calc
        _ ≤ (n : ℝ) ^ (-p) := Real.rpow_le_rpow_of_exponent_le hnReal (by dsimp only [H]; linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hn) hxn (neg_nonpos.mpr hp)
    have hRate₁ : (c * c_H) * x ^ A = c * (b ^ (2 : ℕ) * M) := by
      dsimp only [x, s, M]
      rw [Real.mul_rpow hs.le (Nat.cast_nonneg _), ← Real.rpow_mul hb.le,
        div_mul_cancel₀ _ hA.ne', Real.rpow_two]
      ring
    have hRate₂ : (c * c_H ^ κ) * x ^ (A * κ) ≤ c * (b * M ^ κ) := by
      have hbPower : b ^ (2 * κ) ≤ b := by
        calc
          _ ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb₁ (by linarith only [hκ])
          _ = _ := Real.rpow_one _
      have hxPower : x ^ (A * κ) = b ^ (2 * κ) * (n : ℝ) ^ (A * κ) := by
        dsimp only [x, s]
        rw [Real.mul_rpow hs.le (Nat.cast_nonneg _), ← Real.rpow_mul hb.le,
          show 2 / A * (A * κ) = 2 * κ by rw [← mul_assoc, div_mul_cancel₀ _ hA.ne']]
      have hMPower : M ^ κ = c_H ^ κ * (n : ℝ) ^ (A * κ) := by
        dsimp only [M]
        rw [Real.mul_rpow hc_H.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg _)]
      rw [hxPower, hMPower]
      calc
        _ ≤ (c * c_H ^ κ) * (b * (n : ℝ) ^ (A * κ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbPower (by positivity)) (by positivity)
        _ = _ := by ring
    have hMin : Real.exp (-c * min (b ^ (2 : ℕ) * M) (b * M ^ κ)) ≤
        K₁ * x ^ (-p) + K₂ * x ^ (-p) := by
      rcases le_total (b ^ (2 : ℕ) * M) (b * M ^ κ) with h | h
      · rw [min_eq_left h, neg_mul, ← hRate₁]
        exact (hExp₁ x hn).trans (le_add_of_nonneg_right (by positivity))
      · rw [min_eq_right h, neg_mul]
        exact (Real.exp_le_exp.mpr (neg_le_neg hRate₂)).trans
          ((hExp₂ x hn).trans (le_add_of_nonneg_left (by positivity)))
    calc
      _ ≤ C * Real.exp (-c * min (b ^ (2 : ℕ) * M) (b * M ^ κ)) +
          (weakExitLaw R D).real {ω | weakPrefixRetained ω o n ∧
            Cap (weakPrefixSites ω o n) < M} :=
        hTransfer armMax c_cube absorbCoeff cut D o b hb hbMax n M hnNat hM
      _ ≤ C * (K₁ * x ^ (-p) + K₂ * x ^ (-p)) + C_H * x ^ (-p) :=
        add_le_add (mul_le_mul_of_nonneg_left hMin hC.le)
          ((hCapacity D o n hnNat).trans (mul_le_mul_of_nonneg_left hPower hC_H.le))
      _ = _ := by dsimp only [K, x]; ring
  have hScale : (s ^ j)⁻¹ = b ^ (-(j : ℝ) * (2 / A)) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_neg hb.le]
    congr 1
    ring
  simpa only [preContactMoment, hScale] using
    moment_le_of_scaled_tail (Nat.succ_le_iff.mp hj) hIntegrable hs hK hTail

private theorem weakPrefixSites_card {d R : ℕ} {D : Finset (Site d)}
    {ω : WeakExitWgt R D} {o : D} {n : ℕ} (hn : 1 ≤ n)
    (hRetained : weakPrefixRetained ω o n) : (weakPrefixSites ω o n).card = n := by
  classical
  have hCard (j : ℕ) (hj : j < n) : (weakPrimVisited ω o j).card = j + 1 := by
    induction j with
    | zero => simp [weakPrimVisited]
    | succ j ih =>
      obtain ⟨z, _, hAt⟩ := hRetained (j + 1) hj
      cases hEdge : weakPrimEdge ω o j with
      | none => simp [weakPrimAt, hEdge] at hAt
      | some e =>
          have hFresh : e.2 ∉ weakPrimVisited ω o j := by
            dsimp (config := { zetaHave := true }) only [weakPrimEdge, weakPrimNext] at hEdge
            split at hEdge
            · rename_i hExists
              have he : hExists.choose = e := Option.some.inj hEdge
              have hChosen : hExists.choose.2 ∉ weakPrimVisited ω o j := hExists.choose_spec.1.2.2.1
              simpa only [he] using hChosen
            · simp at hEdge
          have hVisited : weakPrimVisited ω o (j + 1) = insert e.2 (weakPrimVisited ω o j) := by
            change (match weakPrimEdge ω o j with
              | some f => insert f.2 (weakPrimVisited ω o j)
              | none => weakPrimVisited ω o j) = _
            rw [hEdge]
          rw [hVisited, Finset.card_insert_of_notMem hFresh, ih (by omega)]
  change (weakPrimVisited ω o (n - 1)).card = n
  rw [hCard (n - 1) (by omega)]
  omega

/-- Bound each kernel row by splitting at a radius of order `|U|^(1/d)`. -/
private theorem count_capacity_power {d R : ℕ} (mf : MeanField d R) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Finset (Site d), U.Nonempty →
      c * (U.card : ℝ) ^ (((d : ℝ) - 2) / (d : ℝ)) ≤ Cap U := by
  classical
  have hd₁ : 1 ≤ d := by have := mf.dim_gt_six; omega
  have hd : (6 : ℝ) < d := by exact_mod_cast mf.dim_gt_six
  have hd₀ : (0 : ℝ) < d := by linarith only [hd]
  let K : ℝ := (2 * d * 2 ^ (d - 1) : ℕ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let c := (2 : ℝ) ^ (2 - (d : ℝ)) / (4 * K + 1)
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro U hU
  let N : ℝ := U.card
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ (U.card : ℝ)
    exact_mod_cast (Nat.succ_le_iff.mpr (Finset.card_pos.mpr hU) : 1 ≤ U.card)
  have hN₀ := zero_lt_one.trans_le hN
  let x := N ^ (1 / (d : ℝ))
  have hx : 1 ≤ x := Real.one_le_rpow hN (by positivity)
  have hx₀ := zero_lt_one.trans_le hx
  let r := ⌈x⌉₊
  have hr : x ≤ (r : ℝ) := Nat.le_ceil _
  have hr₂ : (r : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one hx₀.le).le.trans (by linarith only [hx])
  have hx₂ : x ^ (2 : ℕ) = N ^ (2 / (d : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_two, ← Real.rpow_mul hN₀.le]
    congr 1
    ring
  have hxFar : N * x ^ (2 - (d : ℝ)) = N ^ (2 / (d : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_mul hN₀.le]
    calc
      _ = N ^ (1 + (1 / (d : ℝ)) * (2 - (d : ℝ))) := by rw [Real.rpow_add hN₀, Real.rpow_one]
      _ = _ := by congr 1; field_simp [hd₀.ne'] <;> ring
  have hRow (y : Site d) : ∑ z ∈ U, k 2 (y - z) ≤ (4 * K + 1) * N ^ (2 / (d : ℝ)) := by
    let near := U.filter (fun z => rad (y - z) < r)
    let far := U.filter (fun z => ¬ rad (y - z) < r)
    have hNear : ∑ z ∈ near, k 2 (y - z) ≤ K * (r : ℝ) ^ 2 :=
      WP2.lattice_kernel_row_mass hd₁ y near r (fun z hz => (Finset.mem_filter.mp hz).2)
    have hFar : ∑ z ∈ far, k 2 (y - z) ≤ N ^ (2 / (d : ℝ)) := by
      calc
        _ ≤ ∑ _z ∈ far, x ^ (2 - (d : ℝ)) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hz' : r ≤ rad (y - z) := le_of_not_gt (Finset.mem_filter.mp hz).2
          have hzReal : (r : ℝ) ≤ (rad (y - z) : ℝ) := by exact_mod_cast hz'
          exact Real.rpow_le_rpow_of_nonpos hx₀ (by linarith only [hr, hzReal]) (by linarith only [hd])
        _ = (far.card : ℝ) * x ^ (2 - (d : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ N * x ^ (2 - (d : ℝ)) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_filter_le U (fun z => ¬ rad (y - z) < r)))
          (Real.rpow_nonneg hx₀.le _)
        _ = _ := hxFar
    have hSplit : (∑ z ∈ near, k 2 (y - z)) + (∑ z ∈ far, k 2 (y - z)) =
        ∑ z ∈ U, k 2 (y - z) := Finset.sum_filter_add_sum_filter_not U _ _
    rw [← hSplit]
    calc
      _ ≤ K * (r : ℝ) ^ 2 + N ^ (2 / (d : ℝ)) := add_le_add hNear hFar
      _ ≤ K * (2 * x) ^ 2 + N ^ (2 / (d : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr₂ 2) hK) le_rfl
      _ = _ := by rw [mul_pow, hx₂]; ring
  let M := U.sup' hU (fun y => ∑ z ∈ U, k 2 (y - z))
  have hM : 0 < M := by
    obtain ⟨y, hy⟩ := hU
    exact (Finset.sum_pos (fun z _ => Real.rpow_pos_of_pos (by positivity) _) ⟨y, hy⟩).trans_le
      (Finset.le_sup' (fun y => ∑ z ∈ U, k 2 (y - z)) hy)
  have hMle : M ≤ (4 * K + 1) * N ^ (2 / (d : ℝ)) :=
    Finset.sup'_le hU (fun y => ∑ z ∈ U, k 2 (y - z)) fun y _ => hRow y
  have hPowers : N ^ (((d : ℝ) - 2) / (d : ℝ)) * N ^ (2 / (d : ℝ)) = N := by
    rw [← Real.rpow_add hN₀,
      show ((d : ℝ) - 2) / (d : ℝ) + 2 / (d : ℝ) = 1 by field_simp [hd₀.ne'] <;> ring,
      Real.rpow_one]
  calc
    _ ≤ ((2 : ℝ) ^ (2 - (d : ℝ)) * N) / M := by
      apply (le_div_iff₀ hM).mpr
      change c * N ^ (((d : ℝ) - 2) / (d : ℝ)) * M ≤ _
      calc
        _ ≤ c * N ^ (((d : ℝ) - 2) / (d : ℝ)) * ((4 * K + 1) * N ^ (2 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hMle (by positivity)
        _ = (c * (4 * K + 1)) * (N ^ (((d : ℝ) - 2) / (d : ℝ)) * N ^ (2 / (d : ℝ))) := by ring
        _ = _ := by rw [hPowers]; dsimp only [c]; rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ Cap U := lemCountCap d R mf U hU

/-- Prefix transfer and counting-measure capacity give the moment bounds at any cutoff. -/
theorem capacityVolume_of_prefixTransfer :
    paperPropPrefixTransfer → capacityVolumeAtCutoffs := by
  intro transfer d R mf armMax c_cube absorbCoeff cut
  refine ⟨fun A hA hCapacity => volumeExponent_of_capacity_tail mf cut transfer hA hCapacity, ?_⟩
  let β : ℝ := ((d : ℝ) - 2) / (d : ℝ)
  have hd : (6 : ℝ) < d := by exact_mod_cast mf.dim_gt_six
  have hβ : 0 < β := div_pos (by linarith only [hd]) (by linarith only [hd])
  obtain ⟨c, hc, countBound⟩ := count_capacity_power mf
  apply volumeExponent_of_capacity_tail mf cut transfer hβ
  intro H _
  refine ⟨c, hc, 1, zero_lt_one, ?_⟩
  intro D o n hn
  have hEmpty : {ω : WeakExitWgt R D | weakPrefixRetained ω o n ∧
      Cap (weakPrefixSites ω o n) < c * (n : ℝ) ^ β} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro ω ⟨hRetained, hSmall⟩
    have hCard := weakPrefixSites_card hn hRetained
    have hNonempty := Finset.card_pos.mp (show 0 < (weakPrefixSites ω o n).card by rw [hCard]; omega)
    have hLower := countBound (weakPrefixSites ω o n) hNonempty
    rw [hCard] at hLower
    exact hSmall.not_ge hLower
  rw [hEmpty, measureReal_empty]
  positivity

/-- Specialize the transfer-based result to the certified cutoff in the exact-moment bootstrap. -/
scoped instance : Coe capacityVolumeAtCutoffs paperLemCapacityVolume :=
  ⟨fun h d R mf armMax c_cube absorbCoeff cut _ => h d R mf armMax c_cube absorbCoeff cut⟩

/-- Result 19 at the cutoff certified by the local tests. -/
theorem paperLemCapacityVolume_of_prefixTransfer (transfer : paperPropPrefixTransfer) :
    paperLemCapacityVolume :=
  ↑(capacityVolume_of_prefixTransfer transfer)

end MSF.Highdim

end
