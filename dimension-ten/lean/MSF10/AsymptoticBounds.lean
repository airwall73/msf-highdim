import MSF10.Statements
import MSF10.FiniteSource
import MSF10.Subcritical
import MSF10.TauPositivity

/-! The upper half of `(MF)` from the critical asymptotic.

`criticalAsymptotic` says `tau pc x * |x|^8 --> a > 0` along the cofinite filter. The exceptional set is
therefore finite, and off it `tau pc x < 2 a |x|^{-8} <= 512 a (1+|x|)^{-8}`; on the finite set
`tau pc x <= 1` suffices. No positivity of `tau` is needed, which is why this half is free. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory
open WP2 (Site)
open MSF.Highdim (spreadPc)
open scoped Classical ENNReal Topology

open private spreadLaw_probability from MSF.Highdim.ProofForestLower
open private tau_root from MSF10.Subcritical
open private source_pc_pos from MSF10.FiniteSource

attribute [local instance] spreadLaw_probability

set_option maxHeartbeats 400000

/-- `y ^ (-8 : ℤ) = (y ^ 8)⁻¹` for positive `y`. -/
theorem rpow_neg_eight (y : ℝ) (_hy : 0 < y) : y ^ (-8 : ℤ) = (y ^ 8)⁻¹ := by
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) from by norm_num, zpow_neg, zpow_natCast]

/-- [PROVED] The upper half of `(MF)`: the critical asymptotic bounds `tau pc` above by a constant
times `(1 + |x|)^{-8}`. Only `tau pc x <= 1` is used on the finite exceptional set. -/
theorem exists_upperBound_of_criticalAsymptotic (h : criticalAsymptotic) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Site dd, tau pc x ≤ C * (1 + latticeNorm x) ^ (-8 : ℤ) := by
  obtain ⟨a, ha, hlim⟩ := h
  have hlnn : ∀ x : Site dd, 0 ≤ latticeNorm x := fun x => Real.sqrt_nonneg _
  have hnnsq : ∀ x : Site dd, 0 ≤ normsq x := fun x =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hquad : (0 : ℝ) < a / 2 := by linarith
  have hball : ∀ᶠ x : Site dd in cofinite, tau pc x * normsq x ^ 4 < 2 * a := by
    have hev : ∀ᶠ x : Site dd in cofinite, tau pc x * normsq x ^ 4 ∈ Metric.ball a (a / 2) :=
      hlim.eventually (Metric.ball_mem_nhds a hquad)
    filter_upwards [hev] with x hx
    have h2 := Metric.mem_ball.mp hx
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.mp h2).2]
  have hFin : {x : Site dd | ¬ tau pc x * normsq x ^ 4 < 2 * a}.Finite :=
    Filter.eventually_cofinite.mp hball
  set F : Finset (Site dd) := hFin.toFinset with hFdef
  have hmem : ∀ x : Site dd, x ∈ F ↔ ¬ tau pc x * normsq x ^ 4 < 2 * a := fun x =>
    hFin.mem_toFinset
  set M : ℝ := max (∑ x ∈ F, latticeNorm x) 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hFbound : ∀ x : Site dd, x ∈ F → latticeNorm x ≤ M := by
    intro x hx
    have h1 : latticeNorm x ≤ ∑ y ∈ F, latticeNorm y :=
      Finset.single_le_sum (f := latticeNorm) (fun y _ => hlnn y) hx
    exact h1.trans (le_max_left _ _)
  refine ⟨(1 + M) ^ 8 + 512 * a + 1, by positivity, fun x => ?_⟩
  have hbase : (0 : ℝ) < 1 + latticeNorm x := by linarith [hlnn x]
  have hbaseM : (0 : ℝ) < 1 + M := by linarith
  have hCpos : (0 : ℝ) < (1 + M) ^ 8 + 512 * a + 1 := by positivity
  rw [rpow_neg_eight _ hbase]
  by_cases hxM : latticeNorm x ≤ M
  · -- on the exceptional set: `tau <= 1`
    have hτ : tau pc x ≤ 1 := measureReal_le_one
    have hle : 1 + latticeNorm x ≤ 1 + M := by linarith
    have hpow : (1 + latticeNorm x) ^ 8 ≤ (1 + M) ^ 8 := pow_le_pow_left₀ hbase.le hle 8
    have hinv : ((1 + M) ^ 8)⁻¹ ≤ ((1 + latticeNorm x) ^ 8)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hpow
    have hCM : (1 : ℝ) ≤ ((1 + M) ^ 8 + 512 * a + 1) * ((1 + M) ^ 8)⁻¹ := by
      have h5 : (0 : ℝ) < ((1 + M) ^ 8)⁻¹ := by positivity
      have h6 : (1 : ℝ) ≤ ((1 + M) ^ 8) * ((1 + M) ^ 8)⁻¹ := by
        rw [mul_inv_cancel₀ (by positivity)]
      have h7 : ((1 + M) ^ 8) * ((1 + M) ^ 8)⁻¹
          ≤ ((1 + M) ^ 8 + 512 * a + 1) * ((1 + M) ^ 8)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ h5.le
        linarith only [mul_nonneg (show (0 : ℝ) ≤ 512 by norm_num) ha.le]
      exact h6.trans h7
    calc tau pc x ≤ 1 := hτ
      _ ≤ ((1 + M) ^ 8 + 512 * a + 1) * ((1 + M) ^ 8)⁻¹ := hCM
      _ ≤ ((1 + M) ^ 8 + 512 * a + 1) * ((1 + latticeNorm x) ^ 8)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hCpos.le
  · -- off the exceptional set: `tau * |x|^8 < 2 a`
    have hxM' : M < latticeNorm x := lt_of_not_ge hxM
    have hne : x ∉ F := fun hx => absurd (hFbound x hx) (not_le.mpr hxM')
    have hlt : tau pc x * normsq x ^ 4 < 2 * a := not_not.mp ((hmem x).not.mp hne)
    have hsq : latticeNorm x ^ 2 = normsq x := Real.sq_sqrt (hnnsq x)
    have hpos : (0 : ℝ) < normsq x := by
      have h1 : 1 < latticeNorm x := lt_of_le_of_lt hM1 hxM'
      nlinarith [sq_nonneg (latticeNorm x)]
    have hnorm8 : normsq x ^ 4 = latticeNorm x ^ 8 := by
      rw [← hsq, show (8 : ℕ) = 2 * 4 from rfl, pow_mul]
    have hτ : tau pc x < 2 * a * (latticeNorm x ^ 8)⁻¹ := by
      rw [← hnorm8]
      have hN : (0 : ℝ) < (normsq x ^ 4)⁻¹ := inv_pos.mpr (pow_pos hpos 4)
      have h1 : (tau pc x * normsq x ^ 4) * (normsq x ^ 4)⁻¹
          < (2 * a) * (normsq x ^ 4)⁻¹ := mul_lt_mul_of_pos_right hlt hN
      have h2 : (tau pc x * normsq x ^ 4) * (normsq x ^ 4)⁻¹ = tau pc x := by
        rw [mul_assoc, mul_inv_cancel₀ (a := normsq x ^ 4) (ne_of_gt (pow_pos hpos 4)), mul_one]
      rw [h2] at h1
      exact h1
    have hbig : (1 + latticeNorm x) ^ 8 ≤ 256 * latticeNorm x ^ 8 := by
      have h2 : (1 + latticeNorm x) ^ 8 ≤ (2 * latticeNorm x) ^ 8 :=
        pow_le_pow_left₀ hbase.le (by linarith) 8
      calc (1 + latticeNorm x) ^ 8 ≤ (2 * latticeNorm x) ^ 8 := h2
        _ = 256 * latticeNorm x ^ 8 := by ring
    have hinv : (latticeNorm x ^ 8)⁻¹ ≤ 256 * ((1 + latticeNorm x) ^ 8)⁻¹ := by
      have hlx : (0 : ℝ) < latticeNorm x := by linarith
      have h1 : (256 * latticeNorm x ^ 8)⁻¹ ≤ ((1 + latticeNorm x) ^ 8)⁻¹ :=
        (inv_le_inv₀ (by positivity) (pow_pos hbase 8)).mpr hbig
      have h2 : (256 * latticeNorm x ^ 8)⁻¹ = 256⁻¹ * (latticeNorm x ^ 8)⁻¹ := by
        rw [mul_inv]
      rw [h2] at h1
      have h3 : (256⁻¹ : ℝ) = 1 / 256 := by norm_num
      calc (latticeNorm x ^ 8)⁻¹ = 256 * ((1 / 256 : ℝ) * (latticeNorm x ^ 8)⁻¹) := by
            rw [show (256 : ℝ) * ((1 / 256 : ℝ) * (latticeNorm x ^ 8)⁻¹)
              = (latticeNorm x ^ 8)⁻¹ by ring]
        _ ≤ 256 * ((1 + latticeNorm x) ^ 8)⁻¹ := by
            rw [h3] at h1
            exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    exact (calc tau pc x < 2 * a * (latticeNorm x ^ 8)⁻¹ := hτ
      _ ≤ 2 * a * (256 * ((1 + latticeNorm x) ^ 8)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by linarith only [ha.le])
      _ = 512 * a * ((1 + latticeNorm x) ^ 8)⁻¹ := by ring
      _ ≤ ((1 + M) ^ 8 + 512 * a + 1) * ((1 + latticeNorm x) ^ 8)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h4 : (0 : ℝ) ≤ (1 + M) ^ 8 := pow_nonneg hbaseM.le 8
          linarith only [h4]).le

/-- [PROVED] `normsq` is positive off the origin. -/
theorem normsq_pos_of_ne_zero {x : Site dd} (hx : x ≠ 0) : 0 < normsq x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx (funext h)
  have hterm : (0 : ℝ) < (x i : ℝ) ^ 2 := by
    have hc : (x i : ℝ) ≠ 0 := by
      simpa using hi
    positivity
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))

/-- [PROVED] `latticeNorm` is positive off the origin. -/
theorem latticeNorm_pos_of_ne_zero {x : Site dd} (hx : x ≠ 0) : 0 < latticeNorm x :=
  Real.sqrt_pos.mpr (normsq_pos_of_ne_zero hx)

/-- [PROVED] The lower half of `(MF)`, conditional on positivity of `tau pc` off the origin. The
hypothesis is used only on the finite exceptional set of the cofinite limit. -/
theorem exists_lowerBound_of_criticalAsymptotic (h : criticalAsymptotic)
    (hpos : ∀ x : Site dd, x ≠ 0 → 0 < tau pc x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Site dd, c * (1 + latticeNorm x) ^ (-8 : ℤ) ≤ tau pc x := by
  obtain ⟨a, ha, hlim⟩ := h
  have hlnn : ∀ x : Site dd, 0 ≤ latticeNorm x := fun x => Real.sqrt_nonneg _
  have hquad : (0 : ℝ) < a / 2 := by linarith
  have hev : ∀ᶠ x : Site dd in cofinite, a / 2 < tau pc x * normsq x ^ 4 := by
    have h1 : ∀ᶠ x : Site dd in cofinite, tau pc x * normsq x ^ 4 ∈ Metric.ball a (a / 2) :=
      hlim.eventually (Metric.ball_mem_nhds a hquad)
    filter_upwards [h1] with x hx
    have h2 := Metric.mem_ball.mp hx
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.mp h2).1]
  have hFin : {x : Site dd | ¬ a / 2 < tau pc x * normsq x ^ 4}.Finite :=
    Filter.eventually_cofinite.mp hev
  set S : Finset (Site dd) := insert 0 hFin.toFinset with hSdef
  set v : Site dd → ℝ := fun x => (1 + latticeNorm x) ^ 8 * tau pc x with hv
  have hvpos : ∀ x ∈ S, 0 < v x := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : latticeNorm (0 : Site dd) = 0 := by simp [latticeNorm, normsq]
      simp only [hv, h0, tau_root]
      norm_num
    · have h1 : 0 < (1 + latticeNorm x) ^ 8 := by
        have := hlnn x
        positivity
      exact mul_pos h1 (hpos x hx0)
  have hne : (S.image v).Nonempty :=
    ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩⟩
  refine ⟨min (Finset.min' (S.image v) hne) (a / 2), lt_min ?_ hquad, fun x => ?_⟩
  · have hmem := Finset.min'_mem (S.image v) hne
    obtain ⟨y, hy, hval⟩ := Finset.mem_image.mp hmem
    rw [← hval]
    exact hvpos y hy
  · have hc_le : min (Finset.min' (S.image v) hne) (a / 2) ≤ a / 2 := min_le_right _ _
    by_cases hx : x ∈ S
    · have hmem : v x ∈ S.image v := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hmin : Finset.min' (S.image v) hne ≤ v x := Finset.min'_le _ _ hmem
      have hcle : min (Finset.min' (S.image v) hne) (a / 2) ≤ v x :=
        le_trans (min_le_left _ _) hmin
      have hp8 : (0 : ℝ) < (1 + latticeNorm x) ^ 8 := by
        have := hlnn x
        positivity
      have hbase : (0 : ℝ) < 1 + latticeNorm x := by
        have := hlnn x
        linarith
      rw [rpow_neg_eight (1 + latticeNorm x) hbase]
      calc min (Finset.min' (S.image v) hne) (a / 2) * ((1 + latticeNorm x) ^ 8)⁻¹
          ≤ v x * ((1 + latticeNorm x) ^ 8)⁻¹ :=
            mul_le_mul_of_nonneg_right hcle (by positivity)
        _ = tau pc x := by
            simp only [hv]
            rw [mul_comm ((1 + latticeNorm x) ^ 8) (tau pc x), mul_assoc,
              mul_inv_cancel₀ (ne_of_gt hp8), mul_one]
    · have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        exact hx (Finset.mem_insert_self _ _)
      have hlt : a / 2 < tau pc x * normsq x ^ 4 := by
        by_contra hcon
        exact hx (Finset.mem_insert_of_mem (hFin.mem_toFinset.mpr hcon))
      have hlx : (0 : ℝ) < latticeNorm x := latticeNorm_pos_of_ne_zero hx0
      have hnsq : normsq x = latticeNorm x ^ 2 := by
        rw [show normsq x = (∑ i, (x i : ℝ) ^ 2) from rfl]
        exact (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
      have hNsq : (0 : ℝ) < normsq x := normsq_pos_of_ne_zero hx0
      have hnorm8 : normsq x ^ 4 = latticeNorm x ^ 8 := by
        rw [hnsq, show (8 : ℕ) = 2 * 4 from rfl, pow_mul]
      have hτ : a / 2 * (latticeNorm x ^ 8)⁻¹ < tau pc x := by
        rw [← hnorm8]
        have hN : (0 : ℝ) < (normsq x ^ 4)⁻¹ := inv_pos.mpr (pow_pos hNsq 4)
        have h1 : (a / 2) * (normsq x ^ 4)⁻¹
            < (tau pc x * normsq x ^ 4) * (normsq x ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right hlt hN
        have h2 : (tau pc x * normsq x ^ 4) * (normsq x ^ 4)⁻¹ = tau pc x := by
          rw [mul_assoc, mul_inv_cancel₀ (a := normsq x ^ 4) (ne_of_gt (pow_pos hNsq 4)),
            mul_one]
        rwa [h2] at h1
      have hbase : (0 : ℝ) < 1 + latticeNorm x := by linarith
      have hle_inv : ((1 + latticeNorm x) ^ 8)⁻¹ ≤ (latticeNorm x ^ 8)⁻¹ := by
        have hbig : latticeNorm x ^ 8 ≤ (1 + latticeNorm x) ^ 8 :=
          pow_le_pow_left₀ hlx.le (by linarith) 8
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hbig
      have hc_le' : min (Finset.min' (S.image v) hne) (a / 2) ≤ a / 2 := min_le_right _ _
      rw [rpow_neg_eight _ hbase]
      calc min (Finset.min' (S.image v) hne) (a / 2) * ((1 + latticeNorm x) ^ 8)⁻¹
          ≤ (a / 2) * ((1 + latticeNorm x) ^ 8)⁻¹ :=
            mul_le_mul_of_nonneg_right hc_le' (by positivity)
        _ ≤ (a / 2) * (latticeNorm x ^ 8)⁻¹ :=
            mul_le_mul_of_nonneg_left hle_inv (by linarith)
        _ ≤ tau pc x := hτ.le

/-- [PROVED] The two-sided critical bounds of `(MF)`, conditional on positivity of `tau pc` off the
origin. `claim22`'s second conjunct is this statement with the positivity discharged. -/
theorem meanField_of_criticalAsymptotic (h : criticalAsymptotic)
    (hpos : ∀ x : Site dd, x ≠ 0 → 0 < tau pc x) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : Site dd,
      c * (1 + latticeNorm x) ^ (-8 : ℤ) ≤ tau pc x ∧
        tau pc x ≤ C * (1 + latticeNorm x) ^ (-8 : ℤ) := by
  obtain ⟨C, hC0, hC⟩ := exists_upperBound_of_criticalAsymptotic h
  obtain ⟨c, hc0, hc⟩ := exists_lowerBound_of_criticalAsymptotic h hpos
  have hlnn : ∀ x : Site dd, 0 ≤ latticeNorm x := fun x => Real.sqrt_nonneg _
  refine ⟨min c C, C, lt_min hc0 hC0, min_le_right _ _, fun x => ⟨?_, hC x⟩⟩
  have hp8 : (0 : ℝ) < (1 + latticeNorm x) ^ 8 := by
    have := hlnn x
    positivity
  have hbase : (0 : ℝ) < 1 + latticeNorm x := by
    have := hlnn x
    linarith
  rw [rpow_neg_eight (1 + latticeNorm x) hbase]
  calc min c C * ((1 + latticeNorm x) ^ 8)⁻¹
      ≤ c * ((1 + latticeNorm x) ^ 8)⁻¹ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    _ ≤ tau pc x := hc x

/-- [PROVED] `(MF)` at `d = 10` follows from the critical asymptotic: the lower bound's positivity
hypothesis is `tau_pos` at `p = pc`. -/
theorem meanField_proved (h : criticalAsymptotic) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x : Site dd,
      c * (1 + latticeNorm x) ^ (-8 : ℤ) ≤ tau pc x ∧
        tau pc x ≤ C * (1 + latticeNorm x) ^ (-8 : ℤ) :=
  meanField_of_criticalAsymptotic h fun x hx =>
    tau_pos source_pc_pos (show pc ≤ 1 from (spreadPc dd 1).2.2) hx

end MSF10
