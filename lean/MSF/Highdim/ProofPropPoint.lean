import MSF.Highdim.ProofDyadicDensity
import MSF.Highdim.ProofForestLower
import MSF.Highdim.Vocabulary
/-! Interior visits and first exits, Proposition 4 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory ProbabilityTheory Set
open WP2 (Site rad)
open WP2.FaceMass (finiteBox mem_finiteBox card_finiteBox)
open scoped BigOperators Classical ENNReal Topology

open private cubeTwoPointBounds rootMass weakVisitProb from MSF.Highdim.StatementsA
open private dyadicExplorationBounds explorationCutoffBounds preContactRadius
  measurable_reflTransGen measurable_weakPrimAt measurable_weakWeight
  weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private arrival_le_radius_tail arrival_off_domain box_indicator_support conv_eq_sum_at_source
  conv_eq_sum_of_support conv_shifted_majorant dyadicArrival_le dyadicLevel dyadicLevel_double
  dyadicLevel_le dyadicLevel_positive kernel_two_pos mem_weakPrimVisited_iff oneR_nonneg
  oneR_support parent_mem_preContact rad_le_of_spreadAdj rad_triangle weakPrimEdge_minimizes
  weightedPrefix_summable from MSF.Highdim.ProofDyadicDensity
open private measurable_affine_label spreadAdj_reachable spreadLaw_probability spreadPc_pos
  spreadWeight_eq_label
  from MSF.Highdim.ProofForestLower
open private count_layer shellCount shellRadius shellRadius_pos from MSF.Highdim.Vocabulary

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure

variable {d R : ℕ} {D : Finset (Site d)}

private theorem kernel_scale (hd : (2 : ℝ) ≤ d) {a b A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (h : a ≤ A * b) : b ^ (2 - (d : ℝ)) ≤ A ^ ((d : ℝ) - 2) * a ^ (2 - (d : ℝ)) := by
  have hab : a / A ≤ b := (div_le_iff₀ hA).mpr (by simpa only [mul_comm] using h)
  calc
    _ ≤ (a / A) ^ (2 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos ha hA) hab (sub_nonpos.mpr hd)
    _ = _ := by
      rw [Real.div_rpow ha.le hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le, neg_sub, mul_comm]

private theorem kernel_near (hd : (2 : ℝ) ≤ d) (x z o : Site d) (h : rad (x - z) ≤ R) :
    k 2 (z - o) ≤ (1 + (R : ℝ)) ^ ((d : ℝ) - 2) * k 2 (x - o) := by
  unfold k
  apply kernel_scale hd (by positivity) (by positivity)
  have hR : (rad (x - z) : ℝ) ≤ R := by exact_mod_cast h
  nlinarith only [rad_triangle x z o, hR,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (rad (z - o)))]

private theorem oneR_kernel_le (hd : (2 : ℝ) ≤ d) (R : ℕ) (x : Site d) :
    conv (oneR R) (k 2) x ≤
      ((2 * (R : ℝ) + 1) ^ d * (1 + (R : ℝ)) ^ ((d : ℝ) - 2)) * k 2 x := by
  rw [conv_eq_sum_of_support _ _ oneR_support]
  calc
    _ ≤ ∑ _z ∈ finiteBox (0 : Site d) R, (1 + (R : ℝ)) ^ ((d : ℝ) - 2) * k 2 x := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hRad : rad z ≤ R := by
        have h : rad (z - 0) ≤ R := (mem_finiteBox _ _ _).mp hz
        simpa only [sub_zero] using h
      have hShift := kernel_near hd x (x - z) 0 (by simpa only [sub_sub_cancel] using hRad)
      simp only [sub_zero] at hShift
      have hIndicator : oneR R z ≤ 1 := by unfold oneR; split <;> norm_num
      exact (mul_le_of_le_one_right (kernel_two_pos _).le hIndicator).trans hShift
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, card_finiteBox, Nat.cast_pow, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_assoc]

/-- The radial sum for the convolution estimate in lines 395–398. -/
private theorem radial_kernel_sum (hd : 6 < d) {r : ℕ} (hr : 0 < r) (S : Finset (Site d)) :
    (∑ z ∈ S, (shellRadius z : ℝ) ^ (2 - (d : ℝ)) *
        (max (r : ℝ) (shellRadius z : ℝ)) ^ (2 - (d : ℝ))) ≤
      2 * shellCount d * (r : ℝ) ^ (4 - (d : ℝ)) := by
  let N := max r (S.sup shellRadius)
  let profile (t : ℕ) : ℝ := (t : ℝ) * (max (r : ℝ) (t : ℝ)) ^ (2 - (d : ℝ))
  have hd₁ : 1 ≤ d := by omega
  have hd₅ : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hRN : r ≤ N := le_max_left _ _
  have hCount : 0 ≤ shellCount d := by unfold shellCount; positivity
  have hSmall : ∑ t ∈ Finset.Ioc 0 r, profile t ≤ (r : ℝ) ^ (4 - (d : ℝ)) := calc
    _ ≤ ∑ _ ∈ Finset.Ioc 0 r, (r : ℝ) ^ (3 - (d : ℝ)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' : (t : ℝ) ≤ r := Nat.cast_le.mpr (Finset.mem_Ioc.mp ht).2
      dsimp only [profile]
      rw [max_eq_left ht', show (3 : ℝ) - d = 1 + (2 - d) by ring,
        Real.rpow_add hr', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      nth_rw 1 [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hr']
      congr 1
      ring
  have hLarge : ∑ t ∈ Finset.Ioc r N, profile t ≤ (r : ℝ) ^ (4 - (d : ℝ)) := by
    have hWeighted : ∑ t ∈ Finset.Ioc r N, profile t ≤
        (r : ℝ) ^ (5 - (d : ℝ)) * ∑ t ∈ Finset.Ioc r N, ((t : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have hrt : (r : ℝ) ≤ t := Nat.cast_le.mpr (Finset.mem_Ioc.mp ht).1.le
      have ht' := hr'.trans_le hrt
      dsimp only [profile]
      rw [max_eq_right hrt]
      nth_rw 1 [← Real.rpow_one (t : ℝ)]
      rw [← Real.rpow_add ht', ← Real.rpow_two,
        ← Real.rpow_neg ht'.le, show (1 : ℝ) + (2 - d) = (5 - d) + (-2) by ring,
        Real.rpow_add ht']
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr' hrt (sub_nonpos.mpr hd₅)) (by positivity)
    refine hWeighted.trans ((mul_le_mul_of_nonneg_left
      ((sum_Ioc_inv_sq_le_sub (α := ℝ) hr.ne' hRN).trans (sub_le_self _ (by positivity)))
      (by positivity)).trans_eq ?_)
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr']
    congr 1
    ring
  have hSum : ∑ t ∈ Finset.Ioc 0 N, profile t ≤ 2 * (r : ℝ) ^ (4 - (d : ℝ)) := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le r) hRN,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
    linarith only [hSmall, hLarge]
  have hLayer (t : ℕ) (ht : 0 < t) :
      (∑ z ∈ S with shellRadius z = t, (shellRadius z : ℝ) ^ (2 - (d : ℝ)) *
        (max (r : ℝ) (shellRadius z : ℝ)) ^ (2 - (d : ℝ))) ≤ shellCount d * profile t := by
    let term := (t : ℝ) ^ (2 - (d : ℝ)) * (max (r : ℝ) (t : ℝ)) ^ (2 - (d : ℝ))
    calc
      _ = ∑ z ∈ S with shellRadius z = t, term := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [(Finset.mem_filter.mp hz).2]
      _ = ((S.filter fun z => shellRadius z = t).card : ℝ) * term := by simp [nsmul_eq_mul]
      _ ≤ (shellCount d * (t : ℝ) ^ (d - 1)) * term :=
        mul_le_mul_of_nonneg_right (count_layer hd₁ S t ht) (by dsimp [term]; positivity)
      _ = _ := by
        dsimp only [term, profile]
        rw [mul_assoc (shellCount d), ← mul_assoc ((t : ℝ) ^ (d - 1)),
          ← Real.rpow_natCast (t : ℝ), ← Real.rpow_add (Nat.cast_pos.mpr ht), Nat.cast_sub hd₁]
        simp only [Nat.cast_one]
        rw [show (d : ℝ) - 1 + (2 - d) = 1 by ring, Real.rpow_one]
  have hMaps (z : Site d) (hz : z ∈ S) : shellRadius z ∈ Finset.Ioc 0 N :=
    Finset.mem_Ioc.mpr ⟨shellRadius_pos z, (Finset.le_sup hz).trans (le_max_right ..)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  calc
    _ ≤ ∑ t ∈ Finset.Ioc 0 N, shellCount d * profile t :=
      Finset.sum_le_sum fun t ht => hLayer t (Finset.mem_Ioc.mp ht).1
    _ = shellCount d * ∑ t ∈ Finset.Ioc 0 N, profile t := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum hCount).trans_eq (by ring)

private theorem kernel_two_conv_finite (hd : 6 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Site d) (S : Finset (Site d)),
      ∑ z ∈ S, k 2 z * k 2 (x - z) ≤ C * k 4 x := by
  classical
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  let A : ℝ := (2 : ℝ) ^ ((d : ℝ) - 2)
  refine ⟨4 * A * shellCount d, by dsimp [A, shellCount]; positivity, fun x S => ?_⟩
  let r := shellRadius x
  let f (z : Site d) := (shellRadius z : ℝ) ^ (2 - (d : ℝ)) *
    (max (r : ℝ) (shellRadius z : ℝ)) ^ (2 - (d : ℝ))
  have hSide (z : Site d) (h : shellRadius z ≤ shellRadius (x - z)) :
      k 2 z * k 2 (x - z) ≤ A * f z := by
    have hTriangle := rad_triangle x z (0 : Site d)
    simp only [sub_zero] at hTriangle
    have h' : (shellRadius z : ℝ) ≤ shellRadius (x - z) := Nat.cast_le.mpr h
    have hScale : max (r : ℝ) (shellRadius z : ℝ) ≤ 2 * (shellRadius (x - z) : ℝ) := by
      apply max_le
      · simp only [r, shellRadius, Nat.cast_add, Nat.cast_one] at h' ⊢
        linarith only [hTriangle, h']
      · linarith only [h', Nat.cast_nonneg (α := ℝ) (shellRadius (x - z))]
    have hPower := kernel_scale hd₂ (lt_of_lt_of_le (Nat.cast_pos.mpr (shellRadius_pos x)) (le_max_left ..))
      (by norm_num) hScale
    calc
      _ ≤ (shellRadius z : ℝ) ^ (2 - (d : ℝ)) *
          (A * (max (r : ℝ) (shellRadius z : ℝ)) ^ (2 - (d : ℝ))) := by
        simpa only [A, r, k, shellRadius, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using
          (mul_le_mul_of_nonneg_left hPower (Real.rpow_nonneg
            (Nat.cast_nonneg (shellRadius z)) (2 - (d : ℝ))))
      _ = _ := by dsimp only [f]; ring
  have hPoint (z : Site d) : k 2 z * k 2 (x - z) ≤ A * f z + A * f (x - z) := by
    rcases le_total (shellRadius z) (shellRadius (x - z)) with h | h
    · exact (hSide z h).trans (le_add_of_nonneg_right (by dsimp [A, f]; positivity))
    · have h' : shellRadius (x - z) ≤ shellRadius (x - (x - z)) := by
        simpa only [sub_sub_cancel] using h
      have hFlip := hSide (x - z) h'
      rw [sub_sub_cancel, mul_comm (k 2 (x - z))] at hFlip
      exact hFlip.trans (le_add_of_nonneg_left (by dsimp [A, f]; positivity))
  have hFirst := radial_kernel_sum hd (shellRadius_pos x) S
  have hSecond := radial_kernel_sum hd (shellRadius_pos x) (S.image fun z => x - z)
  rw [Finset.sum_image (fun _ _ _ _ h => sub_right_injective h)] at hSecond
  calc
    _ ≤ ∑ z ∈ S, (A * f z + A * f (x - z)) := Finset.sum_le_sum fun z _ => hPoint z
    _ = A * (∑ z ∈ S, f z) + A * (∑ z ∈ S, f (x - z)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ A * (2 * shellCount d * (r : ℝ) ^ (4 - (d : ℝ))) +
        A * (2 * shellCount d * (r : ℝ) ^ (4 - (d : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hFirst (by positivity))
        (mul_le_mul_of_nonneg_left hSecond (by positivity))
    _ = _ := by simp only [r, shellRadius, Nat.cast_add, Nat.cast_one, k, add_comm (1 : ℝ)]; ring

/-- The truncated convolution required by result 26, lines 2363–2370. -/
private theorem truncated_kernel_bound (mf : MeanField d R) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 2 * R + 2 ≤ ℓ → ∀ x : Site d,
      conv (K_ℓ ℓ) (conv (oneR R) (k 2)) x ≤ C * (ℓ : ℝ) ^ (2 : ℕ) * k 2 x := by
  have hd := mf.dim_gt_six
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  let M := (2 * (R : ℝ) + 1) ^ d * (1 + (R : ℝ)) ^ ((d : ℝ) - 2)
  let A : ℝ := (2 : ℝ) ^ ((d : ℝ) - 2)
  obtain ⟨K, hK, hConv⟩ := kernel_two_conv_finite (d := d) hd
  refine ⟨M * (81 * K + A * (16 * shellCount d)), by dsimp [M, A, shellCount]; positivity,
    fun ℓ hℓ x => ?_⟩
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hSum : (∑ z ∈ finiteBox (0 : Site d) (3 * ℓ), k 2 z * k 2 (x - z)) ≤
      (81 * K + A * (16 * shellCount d)) * (ℓ : ℝ) ^ (2 : ℕ) * k 2 x := by
    by_cases hNear : rad x ≤ 8 * ℓ
    · have hx : (rad x : ℝ) ≤ 8 * (ℓ : ℝ) := by exact_mod_cast hNear
      have hSquare : (1 + (rad x : ℝ)) ^ (2 : ℕ) ≤ 81 * (ℓ : ℝ) ^ (2 : ℕ) := by
        nlinarith only [sq_nonneg (1 + (rad x : ℝ)),
          pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (rad x : ℝ))
            (show 1 + (rad x : ℝ) ≤ 9 * (ℓ : ℝ) by linarith only [hx, hℓ']) 2]
      have hFactor : k 4 x = (1 + (rad x : ℝ)) ^ (2 : ℕ) * k 2 x := by
        unfold k
        rw [← Real.rpow_two, ← Real.rpow_add (by positivity : 0 < 1 + (rad x : ℝ))]
        congr 1
        ring
      calc
        _ ≤ K * k 4 x := hConv x _
        _ ≤ K * (81 * (ℓ : ℝ) ^ (2 : ℕ) * k 2 x) := by
          rw [hFactor]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSquare (kernel_two_pos _).le) hK.le
        _ = (81 * K) * (ℓ : ℝ) ^ (2 : ℕ) * k 2 x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (show 0 ≤ A * (16 * shellCount d) by dsimp [A, shellCount]; positivity))
          (sq_nonneg _)) (kernel_two_pos _).le
    · let B := finiteBox (0 : Site d) (3 * ℓ)
      have hRadius (z : Site d) (hz : z ∈ B) : rad z ≤ 3 * ℓ := by
        have h : rad (z - 0) ≤ 3 * ℓ := (mem_finiteBox _ _ _).mp hz
        simpa only [sub_zero] using h
      have hShift (z : Site d) (hz : z ∈ B) : k 2 (x - z) ≤ A * k 2 x := by
        have hx : 8 * (ℓ : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast (le_of_not_ge hNear)
        have hz' : (rad z : ℝ) ≤ 3 * (ℓ : ℝ) := by exact_mod_cast hRadius z hz
        have hTriangle := rad_triangle x z (0 : Site d)
        simp only [sub_zero] at hTriangle
        exact kernel_scale hd₂ (by positivity) (by norm_num) (by linarith only [hx, hz', hTriangle])
      have hMass : ∑ z ∈ B, k 2 z ≤ shellCount d * (4 * (ℓ : ℝ)) ^ (2 : ℕ) := by
        have hRow := WP2.lattice_kernel_row_mass (show 1 ≤ d by omega) 0 B (4 * ℓ) fun z hz => by
          have hNorm : (rad (0 - z) : ℝ) = rad z := by
            rw [zero_sub, WP2.ModelChecks.rad_eq_norm, norm_neg, ← WP2.ModelChecks.rad_eq_norm]
          rw [show rad (0 - z) = rad z by exact_mod_cast hNorm]
          have := hRadius z hz
          omega
        simpa only [shellCount, Nat.cast_mul, Nat.cast_ofNat, WP2.k, k,
          WP2.ModelChecks.rad_eq_norm, zero_sub, norm_neg] using hRow
      calc
        _ ≤ ∑ z ∈ B, k 2 z * (A * k 2 x) := Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (hShift z hz) (kernel_two_pos _).le
        _ = (∑ z ∈ B, k 2 z) * (A * k 2 x) := (Finset.sum_mul ..).symm
        _ ≤ (shellCount d * (4 * (ℓ : ℝ)) ^ (2 : ℕ)) * (A * k 2 x) :=
          mul_le_mul_of_nonneg_right hMass (mul_nonneg (by positivity) (kernel_two_pos _).le)
        _ = (A * (16 * shellCount d)) * (ℓ : ℝ) ^ (2 : ℕ) * k 2 x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
          (kernel_two_pos _).le
  rw [conv_eq_sum_of_support (K_ℓ ℓ) _ (box_indicator_support (r := 3 * ℓ) WP2.k)]
  calc
    _ ≤ ∑ z ∈ finiteBox (0 : Site d) (3 * ℓ), M * (k 2 z * k 2 (x - z)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [K_ℓ, Set.indicator_of_mem ((mem_finiteBox _ _ _).mp hz)]
      change conv (oneR R) (k 2) (x - z) * k 2 z ≤ _
      exact (mul_le_mul_of_nonneg_right (oneR_kernel_le hd₂ R (x - z)) (kernel_two_pos _).le).trans_eq
        (by dsimp only [M]; ring)
    _ = M * ∑ z ∈ finiteBox (0 : Site d) (3 * ℓ), k 2 z * k 2 (x - z) := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by ring)

/-- An upper mean-field bound rules out the fully open critical parameter. -/
private theorem spreadPc_lt_one_of_meanField (mf : MeanField d R) : (spreadPc d R : ℝ) < 1 := by
  obtain ⟨c, C, hc, hcC, hMF⟩ := mf.bounds
  by_contra! h
  have hpc : (spreadPc d R : ℝ) = 1 := le_antisymm (spreadPc d R).property.2 h
  let i : Fin d := ⟨0, by have := mf.dim_gt_six; omega⟩
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt C
  let z : Site d := Pi.single i (n : ℤ)
  have hz : n ≤ rad z := by
    have hCoord := (WP2.ModelChecks.rad_le_iff z (rad z)).mp le_rfl i
    simpa [z] using hCoord
  have hFull : t_c R z = 1 := by
    have hEvent : {ω : SpreadWgt d R | z ∈ spreadCluster ω (spreadPc d R : ℝ) 0} = univ := by
      apply eq_univ_of_forall
      intro ω
      change Relation.ReflTransGen (spreadOpened ω (spreadPc d R : ℝ)) 0 z
      refine Relation.ReflTransGen.mono (fun x y hxy => ⟨hxy, ?_⟩) _ _
        (spreadAdj_reachable mf.range_pos z)
      rw [hpc, spreadWeight_eq_label ω hxy]
      exact (ω _).property.2
    simp [t_c, hEvent, Measure.real]
  have hExp : (2 : ℝ) - d ≤ -1 := by
    have hd : (7 : ℝ) ≤ d := by exact_mod_cast mf.dim_gt_six
    linarith
  have hInv : WP2.k z ≤ (1 + (rad z : ℝ))⁻¹ := by
    rw [WP2.k, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) hExp
  have hTooSmall : C * (1 + (rad z : ℝ))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    have hz' : (n : ℝ) ≤ rad z := Nat.cast_le.mpr hz
    linarith only [hn, hz']
  exact hTooSmall.not_ge (hFull ▸ (hMF z).2 |>.trans
    (mul_le_mul_of_nonneg_left hInv (hc.le.trans hcC)))

/-- Choose the cutoffs of lines 1247–1256 after fixing the constants for absorption. -/
private theorem exists_point_cutoffs (mf : MeanField d R) (moment : paperPropExactMoment)
    {c_cube A : ℝ} (hc : 0 < c_cube) (hA : 0 < A) :
    ∃ armMax : ℝ, Nonempty (Cutoffs d R armMax c_cube A) := by
  let pc : ℝ := spreadPc d R
  have hpc : 0 < pc := spreadPc_pos mf
  have hpc' : pc < 1 := spreadPc_lt_one_of_meanField mf
  let bMax := min (pc / 3) ((1 - pc) / 4)
  have hb : explorationCutoffBounds d R bMax := by
    refine ⟨lt_min (by positivity) (by linarith only [hpc']), ?_, ?_⟩
    · have := min_le_left (pc / 3) ((1 - pc) / 4)
      change 3 * bMax / 2 < pc
      linarith only [this, hpc]
    · have := min_le_right (pc / 3) ((1 - pc) / 4)
      change pc + 2 * bMax < 1
      linarith only [this, hpc']
  obtain ⟨h₀, hh₀, hh₀Max, _⟩ := moment d R mf bMax hb
  let L : ℝ := 2 * (R : ℝ) + 2
  let bCube := c_cube / (4 * L ^ (2 : ℕ))
  let bAbsorb := (1 / 4 : ℝ) / A
  let bStar := min h₀ (min bCube bAbsorb)
  refine ⟨h₀, ⟨⟨bMax, h₀, bStar, hb, ⟨lt_min hh₀ (lt_min (by positivity) (by positivity)),
    min_le_left _ _, hh₀Max⟩, le_rfl, ?_, ?_⟩⟩⟩
  · have hs : bStar ≤ bCube := (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : 0 < 4 * L ^ (2 : ℕ))).mp hs
    change 4 * bStar * L ^ (2 : ℕ) ≤ c_cube
    simpa only [mul_left_comm bStar, ← mul_assoc] using this
  · have hs : bStar ≤ bAbsorb := (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hA).mp hs
    linarith only [this]

private theorem exists_dyadic_below {bStar t : ℝ} (ht : 0 < t) :
    ∃ n : ℕ, dyadicLevel bStar n < t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (bStar / t) (by norm_num : (1 : ℝ) < 2)
  exact ⟨n, (div_lt_iff₀ (by positivity)).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ ht).mp hn)⟩

/-- Taking the dyadic arrival bounds down to zero, lines 2338–2344. -/
private theorem arrival_zero_le {armMax c_cube A C : ℝ} (cut : Cutoffs d R armMax c_cube A)
    (hC : 0 ≤ C) (exploration : dyadicExplorationBounds d R c_cube C) (o : D) (z : Site d) :
    a_b R o 0 z ≤ a_b R o cut.b_star z + C * conv (oneR R) (F_D R o cut.b_star) z := by
  let E (b : ℝ) : Set (WeakExitWgt R D) := {ω | z ∈ D ∧ z ≠ o.val ∧ ∃ n u, u ∈ D ∧
    weakPrimEdge ω o n = some (u, z) ∧ (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u z}
  let level := dyadicLevel cut.b_star
  let μ := weakExitLaw R D
  let bound := a_b R o cut.b_star z + C * conv (oneR R) (F_D R o cut.b_star) z
  have hBound (n : ℕ) : μ.real (E (level n)) ≤ bound := dyadicArrival_le cut hC exploration o n z
  have hMono : Monotone (fun n => E (level n)) := by
    intro n m hnm ω hω
    obtain ⟨hz, hne, j, u, hu, hEdge, hHeavy⟩ := hω
    have hLevel : level m ≤ level n := by
      apply div_le_div_of_nonneg_left cut.ordered.1.le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hnm
    exact ⟨hz, hne, j, u, hu, hEdge, (add_le_add le_rfl hLevel).trans_lt hHeavy⟩
  have hUnion : E 0 = ⋃ n, E (level n) := by
    ext ω
    constructor
    · rintro ⟨hz, hne, j, u, hu, hEdge, hHeavy⟩
      have ht : 0 < spreadWeight (weakExitExtend ω) u z - (spreadPc d R : ℝ) := by
        simpa only [add_zero, sub_pos] using hHeavy
      obtain ⟨n, hn⟩ := exists_dyadic_below (bStar := cut.b_star) ht
      exact mem_iUnion.mpr ⟨n, hz, hne, j, u, hu, hEdge, by dsimp only [level, E]; linarith only [hn]⟩
    · intro hω
      obtain ⟨n, hz, hne, j, u, hu, hEdge, hHeavy⟩ := mem_iUnion.mp hω
      exact ⟨hz, hne, j, u, hu, hEdge, by
        have hn := dyadicLevel_positive cut.ordered.1 n
        change (spreadPc d R : ℝ) + level n < _ at hHeavy
        dsimp only [level] at hHeavy
        linarith only [hn, hHeavy]⟩
  change μ.real (E 0) ≤ bound
  rw [hUnion, Measure.real, hMono.measure_iUnion]
  exact ENNReal.toReal_le_of_le_ofReal (measureReal_nonneg.trans (hBound 0))
    (iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _)
      (measureReal_nonneg.trans (hBound n))).mpr (hBound n))

/-- At the fixed cutoff, a parent within range of the site must already have
reached the corresponding radius, lines 2345–2347 and 2437–2439. -/
private theorem fixed_level_tail (mf : MeanField d R) (moment : paperPropExactMoment)
    (radius : paperPropPrefixRadius) {armMax c_cube A : ℝ} (cut : Cutoffs d R armMax c_cube A) :
    ∃ M : ℝ, 0 < M ∧ ∀ (D : Finset (Site d)) (o : D) (z : Site d),
      (weakExitLaw R D).real
        {ω | max 0 ((rad (z - o.val) : ℝ) - R) ≤ (preContactRadius ω o cut.b_star : ℝ)} ≤
        M * k 2 (z - o.val) := by
  let H : ℝ := (d : ℝ) - 2
  have hH : 0 < H := by
    dsimp [H]
    exact sub_pos.mpr (by exact_mod_cast (show 2 < d by have := mf.dim_gt_six; omega))
  obtain ⟨C, hC, hTail⟩ := radius moment d R mf armMax c_cube A cut H hH
  let s := Real.sqrt cut.b_star
  have hs : 0 < s := Real.sqrt_pos.2 cut.ordered.1
  let B := 1 + R + s⁻¹
  have hB : 0 < B := by positivity
  have hBS : 1 ≤ B * s := (inv_le_iff_one_le_mul₀ hs).mp
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + (R : ℝ)))
  refine ⟨C * B ^ H, by positivity, fun D o z => ?_⟩
  let r := max 0 ((rad (z - o.val) : ℝ) - R)
  have hr : 0 ≤ r := le_max_left ..
  have hBase : (1 + (rad (z - o.val) : ℝ)) / B ≤ 1 + r * s := by
    apply (div_le_iff₀ hB).2
    have hBr := mul_le_mul_of_nonneg_right hBS hr
    have hB' : 1 + (R : ℝ) ≤ B := le_add_of_nonneg_right (inv_nonneg.mpr hs.le)
    have hz : (rad (z - o.val) : ℝ) - R ≤ r := le_max_right ..
    nlinarith only [hB', hz, hBr]
  calc
    _ ≤ C * (1 + r * s) ^ (-H) := (hTail D o cut.b_star r cut.ordered.1 le_rfl hr).1
    _ ≤ C * ((1 + (rad (z - o.val) : ℝ)) / B) ^ (-H) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hBase (by linarith)) hC.le
    _ = _ := by
      rw [Real.div_rpow (by positivity) hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le, neg_neg]
      have hExp : -H = (2 : ℝ) - d := by dsimp [H]; ring
      rw [hExp, k]
      ring

private theorem interior_visit_le {C A : ℝ} (hC : 0 < C) (hA : 0 < A) (mf : MeanField d R)
    (visits : ∀ (D : Finset (Site d)) (o : D) (y : Site d),
      weakVisitProb R o y ≤ C * conv (k 2) (rootMass o.val + a_b R o 0) y)
    (arrivals : ∀ (D : Finset (Site d)) (o : D) (y : Site d), a_b R o 0 y ≤ A * k 2 (y - o.val)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (D : Finset (Site d)) (o : D) (y : Site d),
      weakVisitProb R o y ≤ B * k 4 (y - o.val) := by
  obtain ⟨K, hK, hConv⟩ := kernel_two_conv_finite mf.dim_gt_six
  refine ⟨C * ((1 + A) * K), by positivity, fun D o y => (visits D o y).trans ?_⟩
  have hSupport (z : Site d) (hz : z ∉ D) : (rootMass o.val + a_b R o 0) z = 0 := by
    have hne : z ≠ o.val := fun he => hz (he.symm ▸ o.property)
    simp [rootMass, hne, arrival_off_domain o 0 hz]
  have hVisit : conv (k 2) (rootMass o.val + a_b R o 0) y ≤ (1 + A) * (K * k 4 (y - o.val)) := by
    rw [conv_eq_sum_at_source _ _ hSupport]
    have hShift := hConv (y - o.val) (D.image fun z => z - o.val)
    rw [Finset.sum_image (fun _ _ _ _ h => sub_left_injective h)] at hShift
    simp only [sub_sub_sub_cancel_right] at hShift
    calc
      _ ≤ ∑ z ∈ D, (1 + A) * (k 2 (z - o.val) * k 2 (y - z)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hRoot : rootMass o.val z ≤ k 2 (z - o.val) := by
          by_cases hz : z = o.val
          · simp [rootMass, hz, k, WP2.ModelChecks.rad_eq_norm]
          · simp [rootMass, hz, (kernel_two_pos (z - o.val)).le]
        calc
          _ ≤ (k 2 (z - o.val) + A * k 2 (z - o.val)) * k 2 (y - z) :=
            mul_le_mul_of_nonneg_right (add_le_add hRoot (arrivals D o z)) (kernel_two_pos _).le
          _ = _ := by ring
      _ = (1 + A) * ∑ z ∈ D, k 2 (z - o.val) * k 2 (y - z) := (Finset.mul_sum ..).symm
      _ ≤ (1 + A) * (K * k 4 (y - o.val)) := mul_le_mul_of_nonneg_left hShift (by positivity)
  exact (mul_le_mul_of_nonneg_left hVisit hC.le).trans_eq (by ring)

private def incidentEdge {u w : Site d} (hu : u ∈ D) (hAdj : spreadAdj R u w) :
    IncidentBond R D :=
  ⟨⟨s(u, w), hAdj⟩, ⟨u, Sym2.mem_mk_left _ _, hu⟩⟩

private theorem weakExitExtend_incident (ω : WeakExitWgt R D) (e : IncidentBond R D) :
    weakExitExtend ω e.val = ω e := by
  simp [weakExitExtend, e.property]

private theorem weakWeight_incident (ω : WeakExitWgt R D) {u w : Site d}
    (hu : u ∈ D) (hAdj : spreadAdj R u w) :
    spreadWeight (weakExitExtend ω) u w = (ω (incidentEdge hu hAdj) : ℝ) := by
  rw [spreadWeight_eq_label _ hAdj]
  exact congrArg Subtype.val (weakExitExtend_incident ω (incidentEdge hu hAdj))

private theorem weakWeight_update_of_ne (ω : WeakExitWgt R D) (e : IncidentBond R D)
    (v : unitInterval) {x y : Site d} (h : s(x, y) ≠ e.val.val) :
    spreadWeight (weakExitExtend (Function.update ω e v)) x y =
      spreadWeight (weakExitExtend ω) x y := by
  by_cases hAdj : spreadAdj R x y
  · simp only [spreadWeight, dite_eq_left hAdj, weakExitExtend]
    split
    · rw [Function.update_of_ne]
      exact fun he => h (congrArg (fun e : IncidentBond R D => e.val.val) he)
    · rfl
  · simp [spreadWeight, hAdj]

private theorem contactSet_update (ω : WeakExitWgt R D) (e : IncidentBond R D) (label : unitInterval)
    {b : ℝ} (hω : (spreadPc d R : ℝ) + b < (ω e : ℝ))
    (hv : (spreadPc d R : ℝ) + b < (label : ℝ)) :
    S_b (Function.update ω e label) b = S_b ω b := by
  let q : ℝ := (spreadPc d R : ℝ) + b
  have hOpen (x y : Site d) :
      spreadOpened (weakExitExtend (Function.update ω e label)) q x y ↔
        spreadOpened (weakExitExtend ω) q x y := by
    unfold spreadOpened
    refine and_congr_right fun hAdj => ?_
    by_cases he : s(x, y) = e.val.val
    · have hBond : (⟨s(x, y), hAdj⟩ : SpreadBond d R) = e.val := Subtype.ext he
      rw [spreadWeight_eq_label _ hAdj, spreadWeight_eq_label _ hAdj, hBond,
        weakExitExtend_incident, weakExitExtend_incident, Function.update_self]
      exact iff_of_false hv.not_ge hω.not_ge
    · rw [weakWeight_update_of_ne ω e label he]
  have hPath (x y : Site d) :
      Relation.ReflTransGen (fun u v => u ∈ D ∧
        spreadOpened (weakExitExtend (Function.update ω e label)) q u v) x y ↔
      Relation.ReflTransGen (fun u v => u ∈ D ∧ spreadOpened (weakExitExtend ω) q u v) x y :=
    ⟨Relation.ReflTransGen.mono (fun a c h => ⟨h.1, (hOpen a c).mp h.2⟩) x y,
      Relation.ReflTransGen.mono (fun a c h => ⟨h.1, (hOpen a c).mpr h.2⟩) x y⟩
  ext x
  change (x ∈ (D : Set (Site d))ᶜ ∨ x ∈ D ∧ ∃ y ∉ D, Relation.ReflTransGen
    (fun u v => u ∈ D ∧ spreadOpened (weakExitExtend (Function.update ω e label)) q u v) x y) ↔
    (x ∈ (D : Set (Site d))ᶜ ∨ x ∈ D ∧ ∃ y ∉ D, Relation.ReflTransGen
      (fun u v => u ∈ D ∧ spreadOpened (weakExitExtend ω) q u v) x y)
  simp only [hPath]

private theorem weakPrimNext_congr {ω ω' : WeakExitWgt R D} {seen : Finset (Site d)}
    (hLabels : ∀ x y, x ∈ seen → y ∉ seen → spreadAdj R x y →
      spreadWeight (weakExitExtend ω) x y = spreadWeight (weakExitExtend ω') x y) :
    weakPrimNext ω seen = weakPrimNext ω' seen := by
  let eligible (e : Site d × Site d) := seen ⊆ D ∧ e.1 ∈ seen ∧ e.2 ∉ seen ∧ spreadAdj R e.1 e.2
  let minimizers (η : WeakExitWgt R D) (e : Site d × Site d) :=
    eligible e ∧ ∀ f, eligible f →
      spreadWeight (weakExitExtend η) e.1 e.2 ≤ spreadWeight (weakExitExtend η) f.1 f.2
  have hMin : minimizers ω = minimizers ω' := by
    funext e
    apply propext
    change (eligible e ∧ _) ↔ (eligible e ∧ _)
    refine and_congr_right fun he => forall_congr' fun f => imp_congr_right fun hf => ?_
    rw [hLabels _ _ he.2.1 he.2.2.1 he.2.2.2, hLabels _ _ hf.2.1 hf.2.2.1 hf.2.2.2]
  change (if h : ∃ e, minimizers ω e then some h.choose else none) =
    (if h : ∃ e, minimizers ω' e then some h.choose else none)
  rw [hMin]

/-- Changing an exit bond above the contact level preserves the parent's
pre-contact visit. The Prim history through that visit cannot inspect the bond. -/
private theorem exitParent_stable {ω ω' : WeakExitWgt R D} (o : D) (b : ℝ)
    {u w : Site d} (hw : w ∉ D)
    (hWeights : ∀ x y, s(x, y) ≠ s(u, w) →
      spreadWeight (weakExitExtend ω) x y = spreadWeight (weakExitExtend ω') x y)
    (hTarget : S_b ω b = S_b ω' b) (hV : u ∈ V_b ω o b) : u ∈ V_b ω' o b := by
  obtain ⟨j, hj, hBefore⟩ := hV
  have hVisit : ∃ i, weakPrimAt ω o i = some u := ⟨j, hj⟩
  let n := Nat.find hVisit
  have hn : n ≤ j := Nat.find_min' hVisit hj
  have hSame (i : ℕ) : i ≤ n → weakPrimVisited ω o i = weakPrimVisited ω' o i ∧
      weakPrimAt ω o i = weakPrimAt ω' o i := by
    induction i with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ i ih =>
      intro hi
      have hi' : i < n := by omega
      have hSeen := (ih hi'.le).1
      have huSeen : u ∉ weakPrimVisited ω o i := by
        intro hu
        obtain ⟨t, ht, hAt⟩ := (mem_weakPrimVisited_iff ω o u i).mp hu
        exact Nat.find_min hVisit (ht.trans_lt hi') hAt
      have hwSeen : w ∉ weakPrimVisited ω o i := by
        intro hw'
        obtain ⟨t, ht, hAt⟩ := (mem_weakPrimVisited_iff ω o w i).mp hw'
        exact hBefore t (ht.trans (hi'.le.trans hn)) w hAt (Or.inl hw)
      have hNext : weakPrimEdge ω o i = weakPrimEdge ω' o i := by
        unfold weakPrimEdge
        rw [← hSeen]
        refine weakPrimNext_congr fun x y hx _ _ => hWeights x y ?_
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact huSeen hx
        · exact hwSeen hx
      refine ⟨?_, ?_⟩
      · change (match weakPrimEdge ω o i with
          | some e => insert e.2 (weakPrimVisited ω o i)
          | none => weakPrimVisited ω o i) = (match weakPrimEdge ω' o i with
          | some e => insert e.2 (weakPrimVisited ω' o i)
          | none => weakPrimVisited ω' o i)
        rw [← hSeen, ← hNext]
      · rw [weakPrimAt, weakPrimAt, hNext]
  refine ⟨n, (hSame n le_rfl).2.symm.trans (Nat.find_spec hVisit), fun i hi x hAt hS => ?_⟩
  exact hBefore i (hi.trans hn) x ((hSame i hi).2.trans hAt) (hTarget ▸ hS)

private theorem exitParent_update_iff (ω : WeakExitWgt R D) (o : D) {u w : Site d}
    (hu : u ∈ D) (hw : w ∉ D) (hAdj : spreadAdj R u w) (b : ℝ)
    (hb : (spreadPc d R : ℝ) + b < 1)
    (hω : (spreadPc d R : ℝ) + b < (ω (incidentEdge hu hAdj) : ℝ)) :
    u ∈ V_b (Function.update ω (incidentEdge hu hAdj) 1) o b ↔ u ∈ V_b ω o b := by
  have hTarget := contactSet_update ω (incidentEdge hu hAdj) 1 hω hb
  have hWeights (x y : Site d) (h : s(x, y) ≠ s(u, w)) :=
    weakWeight_update_of_ne ω (incidentEdge hu hAdj) 1 h
  exact ⟨exitParent_stable o b hw hWeights hTarget,
    exitParent_stable o b hw (fun x y h => (hWeights x y h).symm) hTarget.symm⟩

section

local instance propPointOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

private theorem measurable_mem_prefix (o : D) (b : ℝ) (z : Site d) :
    MeasurableSet {ω : WeakExitWgt R D | z ∈ V_b ω o b} := by
  have hTarget (x : Site d) : Measurable (fun ω : WeakExitWgt R D => x ∈ S_b ω b) :=
    measurable_const.or (measurable_const.and (.exists fun y => measurable_const.and
      (measurable_reflTransGen (fun u v => measurable_const.and (measurable_const.and
        ((measurable_weakWeight u v).le' measurable_const))) x y)))
  exact (Measurable.exists fun n => ((measurable_weakPrimAt o n).eq_const (some z)).and
    (.forall fun i => measurable_const.imp (.forall fun x =>
      ((measurable_weakPrimAt o i).eq_const (some x)).imp (hTarget x).not))).setOf

end

private def weakMarginal (e : IncidentBond R D) : Measure unitInterval :=
  if ∃ x ∈ e.val.val, x ∉ D then (volume : Measure unitInterval).map (Icc.convexComb (spreadPc d R) 1)
  else volume

private instance weakMarginal_probability (e : IncidentBond R D) :
    IsProbabilityMeasure (weakMarginal e) := by
  unfold weakMarginal
  split <;> infer_instance

private theorem weakExit_map_eval (e : IncidentBond R D) :
    (weakExitLaw R D).map (fun ω => ω e) = weakMarginal e :=
  Measure.infinitePi_map_eval weakMarginal e

/-- The pre-contact event with the exit bond set to one is independent of the
label at that bond, as used at lines 2425–2435. -/
private theorem reset_prefix_inter (o : D) (b : ℝ) (u : Site d) (e : IncidentBond R D)
    {B : Set unitInterval} (hB : MeasurableSet B) :
    let H := {ω : WeakExitWgt R D | u ∈ V_b (Function.update ω e 1) o b}
    (weakExitLaw R D).real (H ∩ (fun ω => ω e) ⁻¹' B) =
      (weakExitLaw R D).real H * (weakMarginal e).real B := by
  intro H
  let m (f : IncidentBond R D) := MeasurableSpace.comap (fun ω : WeakExitWgt R D => ω f) inferInstance
  let E : Set (IncidentBond R D) := {e}
  have hIndep : Indep (⨆ f ∈ Eᶜ, m f) (⨆ f ∈ E, m f) (weakExitLaw R D) := by
    change Indep _ _ (Measure.infinitePi weakMarginal)
    exact indep_iSup_of_disjoint (fun f => (measurable_pi_apply f).comap_le)
      (iIndepFun_infinitePi (P := weakMarginal) (X := fun _ v => v) (fun _ => measurable_id)).iIndep
      disjoint_compl_left
  have hReset : @Measurable _ _ (⨆ f ∈ Eᶜ, m f) MeasurableSpace.pi
      (fun ω : WeakExitWgt R D => Function.update ω e 1) := by
    let _ : MeasurableSpace (WeakExitWgt R D) := ⨆ f ∈ Eᶜ, m f
    apply measurable_pi_iff.mpr
    intro f
    by_cases hf : f = e
    · subst f
      simpa only [Function.update_self] using (measurable_const (a := (1 : unitInterval)))
    · simp only [Function.update_of_ne hf]
      exact Measurable.of_comap_le (le_iSup_of_le f (le_iSup_of_le (show f ∈ Eᶜ from hf) le_rfl))
  have hH : MeasurableSet[⨆ f ∈ Eᶜ, m f] H := hReset (measurable_mem_prefix o b u)
  have hEval : @Measurable _ _ (⨆ f ∈ E, m f) _ (fun ω : WeakExitWgt R D => ω e) :=
    Measurable.of_comap_le (le_iSup_of_le e (le_iSup_of_le (show e ∈ E from mem_singleton e) le_rfl))
  have hMarg : (weakExitLaw R D).real ((fun ω => ω e) ⁻¹' B) = (weakMarginal e).real B := by
    rw [Measure.real, Measure.real, ← Measure.map_apply (measurable_pi_apply e) hB, weakExit_map_eval]
  rw [← hMarg]
  exact (congrArg ENNReal.toReal ((Indep_iff ..).mp hIndep H _ hH (hEval hB))).trans ENNReal.toReal_mul

private theorem weakMarginal_exit (e : IncidentBond R D) (he : ∃ x ∈ e.val.val, x ∉ D) :
    weakMarginal e = (volume : Measure unitInterval).map (Icc.convexComb (spreadPc d R) 1) := by
  simp [weakMarginal, he]

private theorem exit_labels_above_pc (hpc : (spreadPc d R : ℝ) < 1) :
    ∀ᵐ ω ∂weakExitLaw R D, ∀ e : IncidentBond R D, (∃ x ∈ e.val.val, x ∉ D) →
      (spreadPc d R : ℝ) < (ω e : ℝ) := by
  apply ae_all_iff.mpr
  intro e
  by_cases he : ∃ x ∈ e.val.val, x ∉ D
  · simp only [he, true_implies]
    have hB : MeasurableSet {v : unitInterval | (spreadPc d R : ℝ) < (v : ℝ)} :=
      measurableSet_lt measurable_const continuous_subtype_val.measurable
    have hEval : Measurable (fun ω : WeakExitWgt R D => ω e) := measurable_pi_apply e
    have hAffine : Measurable (Icc.convexComb (spreadPc d R) 1) :=
      measurable_affine_label measurable_const measurable_id
    apply (ae_map_iff hEval.aemeasurable hB).mp
    rw [weakExit_map_eval, weakMarginal_exit e he, ae_map_iff hAffine.aemeasurable hB]
    have hNonzero : ∀ᵐ v ∂(volume : Measure unitInterval), v ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hNonzero] with v hv
    have hv' : 0 < (v : ℝ) := lt_of_le_of_ne v.property.1 (fun h => hv (Subtype.ext h.symm))
    have hGap := mul_pos hv' (sub_pos.mpr hpc)
    change (spreadPc d R : ℝ) < (1 - (v : ℝ)) * (spreadPc d R : ℝ) + (v : ℝ) * 1
    linarith only [hGap]
  · exact ae_of_all _ fun _ hx => (he hx).elim

/-- The exit-bin estimate of lines 2425–2436. The cutoff keeps the upper
tail of the exit label's marginal at least one half. -/
private theorem exit_bin_le (o : D) {u w : Site d} (hu : u ∈ D) (hw : w ∉ D)
    (hAdj : spreadAdj R u w) {b : ℝ} (hb : 0 < b) (hTop : (spreadPc d R : ℝ) + 2 * b < 1) :
    (weakExitLaw R D).real {ω | u ∈ V_b ω o b ∧
      (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u w ∧
      spreadWeight (weakExitExtend ω) u w ≤ (spreadPc d R : ℝ) + 2 * b} ≤
      (2 / (1 - (spreadPc d R : ℝ))) * (b * f_b R o b u) := by
  let e := incidentEdge hu hAdj
  let μ := weakExitLaw R D
  let pc : ℝ := spreadPc d R
  let H := {ω : WeakExitWgt R D | u ∈ V_b (Function.update ω e 1) o b}
  let B := {v : unitInterval | pc + b < (v : ℝ) ∧ (v : ℝ) ≤ pc + 2 * b}
  let T := {v : unitInterval | pc + b < (v : ℝ)}
  have hDen : 0 < 1 - pc := by linarith only [hTop, hb]
  have hq : pc + b < 1 := by linarith only [hTop, hb]
  have he : ∃ x ∈ e.val.val, x ∉ D := ⟨w, Sym2.mem_mk_right _ _, hw⟩
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_subtype_val.measurable
  have hB : MeasurableSet B := hT.inter
    (measurableSet_le continuous_subtype_val.measurable measurable_const)
  have ha : b / (1 - pc) ≤ 1 / 2 := (div_le_iff₀ hDen).mpr (by linarith only [hTop])
  let a : unitInterval := ⟨b / (1 - pc), div_nonneg hb.le hDen.le, ha.trans (by norm_num)⟩
  let upper : unitInterval := ⟨2 * b / (1 - pc), by positivity,
    (div_le_iff₀ hDen).mpr (by linarith only [hTop])⟩
  have hPull (v : unitInterval) :
      pc + b < (Icc.convexComb (spreadPc d R) 1 v : ℝ) ↔ a < v := by
    change pc + b < (1 - (v : ℝ)) * pc + (v : ℝ) * 1 ↔ b / (1 - pc) < (v : ℝ)
    rw [div_lt_iff₀ hDen]
    constructor <;> intro h <;> linarith only [h]
  have hPullUpper (v : unitInterval) :
      (Icc.convexComb (spreadPc d R) 1 v : ℝ) ≤ pc + 2 * b ↔ v ≤ upper := by
    change (1 - (v : ℝ)) * pc + (v : ℝ) * 1 ≤ pc + 2 * b ↔ (v : ℝ) ≤ 2 * b / (1 - pc)
    rw [le_div_iff₀ hDen]
    constructor <;> intro h <;> linarith only [h]
  have hPreB : (Icc.convexComb (spreadPc d R) 1) ⁻¹' B = Ioc a upper := by
    ext v
    exact and_congr (hPull v) (hPullUpper v)
  have hPreT : (Icc.convexComb (spreadPc d R) 1) ⁻¹' T = Ioi a := by
    ext v
    exact hPull v
  have hAffine : Measurable (Icc.convexComb (spreadPc d R) 1) :=
    measurable_affine_label measurable_const measurable_id
  have hMassB : (weakMarginal e).real B = b / (1 - pc) := by
    rw [weakMarginal_exit e he, Measure.real, Measure.map_apply hAffine hB, hPreB, unitInterval.volume_Ioc]
    have hWidth : (upper : ℝ) - (a : ℝ) = b / (1 - pc) := by
      change 2 * b / (1 - pc) - b / (1 - pc) = b / (1 - pc)
      rw [← sub_div]
      congr 1
      ring
    rw [hWidth, ENNReal.toReal_ofReal (div_nonneg hb.le hDen.le)]
  have hMassT : (1 / 2 : ℝ) ≤ (weakMarginal e).real T := by
    rw [weakMarginal_exit e he, Measure.real, Measure.map_apply hAffine hT, hPreT, unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr a.property.2)]
    change 1 / 2 ≤ 1 - b / (1 - pc)
    linarith only [ha]
  have hSubsetT : H ∩ (fun ω => ω e) ⁻¹' T ⊆ {ω | u ∈ V_b ω o b} := by
    rintro ω ⟨hH, hω⟩
    exact (exitParent_update_iff ω o hu hw hAdj b hq hω).mp hH
  have hEstimate : μ.real H ≤ 2 * f_b R o b u := by
    have hInter := measureReal_mono (μ := μ) hSubsetT
    change μ.real (H ∩ (fun ω => ω e) ⁻¹' T) ≤ f_b R o b u at hInter
    rw [reset_prefix_inter o b u e hT] at hInter
    have hHalf := mul_le_mul_of_nonneg_left hMassT (measureReal_nonneg (μ := μ) (s := H))
    linarith only [hInter, hHalf]
  have hSubsetB : {ω | u ∈ V_b ω o b ∧ pc + b < spreadWeight (weakExitExtend ω) u w ∧
      spreadWeight (weakExitExtend ω) u w ≤ pc + 2 * b} ⊆ H ∩ (fun ω => ω e) ⁻¹' B := by
    rintro ω ⟨hV, hlo, hhi⟩
    rw [weakWeight_incident ω hu hAdj] at hlo hhi
    exact ⟨(exitParent_update_iff ω o hu hw hAdj b hq hlo).mpr hV, hlo, hhi⟩
  calc
    _ ≤ μ.real (H ∩ (fun ω => ω e) ⁻¹' B) := measureReal_mono hSubsetB
    _ = μ.real H * (b / (1 - pc)) := by rw [reset_prefix_inter o b u e hB, hMassB]
    _ ≤ (2 * f_b R o b u) * (b / (1 - pc)) :=
      mul_le_mul_of_nonneg_right hEstimate (div_nonneg hb.le hDen.le)
    _ = _ := by ring

private theorem exists_dyadic_bin {bStar t : ℝ} (ht : 0 < t) (hTop : t ≤ bStar) :
    ∃ n : ℕ, dyadicLevel bStar (n + 1) < t ∧ t ≤ 2 * dyadicLevel bStar (n + 1) := by
  have hEx := exists_dyadic_below (bStar := bStar) ht
  have hPos : Nat.find hEx ≠ 0 := by
    intro h
    have hLower := Nat.find_spec hEx
    rw [h] at hLower
    exact hTop.not_gt (by simpa only [dyadicLevel, pow_zero, div_one] using hLower)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  refine ⟨n, ?_, ?_⟩
  · simpa only [hn, Nat.succ_eq_add_one] using Nat.find_spec hEx
  · rw [dyadicLevel_double]
    exact le_of_not_gt (Nat.find_min hEx (by omega : n < Nat.find hEx))

/-- Sum the exit bins over levels and over the possible parents (lines 2437–2447). -/
private theorem first_exit_le (mf : MeanField d R) {armMax c_cube A M C : ℝ}
    (cut : Cutoffs d R armMax c_cube A) (hM : 0 < M) (hC : 0 < C)
    (tail : ∀ (D : Finset (Site d)) (o : D) (z : Site d),
      (weakExitLaw R D).real
        {ω | max 0 ((rad (z - o.val) : ℝ) - R) ≤ (preContactRadius ω o cut.b_star : ℝ)} ≤
        M * k 2 (z - o.val))
    (density : ∀ (D : Finset (Site d)) (o : D) (z : Site d), F_D R o cut.b_star z ≤ C * k 2 (z - o.val)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (D : Finset (Site d)) (o : D) (w : Site d), w ∉ D →
      (weakExitLaw R D).real {ω | ∃ n, weakPrimAt ω o n = some w} ≤ B * k 2 (w - o.val) := by
  let pc : ℝ := spreadPc d R
  have hpc : pc < 1 := by have := cut.b_max_bounds; linarith only [this.1, this.2.2]
  let K := 2 / (1 - pc)
  have hK : 0 < K := div_pos (by norm_num) (sub_pos.mpr hpc)
  let N := (2 * (R : ℝ) + 1) ^ d
  let S := (1 + (R : ℝ)) ^ ((d : ℝ) - 2)
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega)
  refine ⟨M + N * (K * C * S), by positivity, fun D o w hw => ?_⟩
  let μ := weakExitLaw R D
  let parents := (finiteBox w R).filter fun u => u ∈ D ∧ spreadAdj R u w
  let b (n : ℕ) := dyadicLevel cut.b_star (n + 1)
  let E (u : Site d) (n : ℕ) : Set (WeakExitWgt R D) := {ω | u ∈ V_b ω o (b n) ∧
    pc + b n < spreadWeight (weakExitExtend ω) u w ∧ spreadWeight (weakExitExtend ω) u w ≤ pc + 2 * b n}
  let H : Set (WeakExitWgt R D) :=
    {ω | max 0 ((rad (w - o.val) : ℝ) - R) ≤ (preContactRadius ω o cut.b_star : ℝ)}
  have hCover : {ω : WeakExitWgt R D | ∃ n, weakPrimAt ω o n = some w} ≤ᵐ[μ]
      H ∪ ⋃ u ∈ parents, ⋃ n, E u n := by
    filter_upwards [exit_labels_above_pc (D := D) hpc] with ω hω hVisit
    obtain ⟨n, hn⟩ := hVisit
    cases n with
    | zero => exact (hw ((Option.some.inj hn) ▸ o.property)).elim
    | succ n =>
      cases he : weakPrimEdge ω o n with
      | none => simp [weakPrimAt, he] at hn
      | some pair =>
        obtain ⟨u, z⟩ := pair
        have hz : z = w := by simpa only [weakPrimAt, he, Option.map_some, Option.some.injEq] using hn
        subst z
        have hEdge := (weakPrimEdge_minimizes he).1
        have hu := hEdge.1 hEdge.2.1
        have hAdj := hEdge.2.2.2
        have hRange := rad_le_of_spreadAdj hAdj
        let label := spreadWeight (weakExitExtend ω) u w
        have hLabel : pc < label := by
          change pc < spreadWeight (weakExitExtend ω) u w
          rw [weakWeight_incident ω hu hAdj]
          exact hω (incidentEdge hu hAdj) ⟨w, Sym2.mem_mk_right _ _, hw⟩
        by_cases hHigh : pc + cut.b_star < label
        · have hPrefix := parent_mem_preContact he hHigh
          have hSup : rad (u - o.val) ≤ preContactRadius ω o cut.b_star :=
            Finset.le_sup (f := fun z => rad (z - o.val)) (Finset.mem_filter.mpr ⟨hu, hPrefix⟩)
          have hSup' : (rad (u - o.val) : ℝ) ≤ preContactRadius ω o cut.b_star := by exact_mod_cast hSup
          have hRange' : (rad (w - u) : ℝ) ≤ R := by
            rw [WP2.ModelChecks.rad_eq_norm, norm_sub_rev, ← WP2.ModelChecks.rad_eq_norm]
            exact_mod_cast hRange
          have hTail : ω ∈ H := by
            change max 0 ((rad (w - o.val) : ℝ) - R) ≤ (preContactRadius ω o cut.b_star : ℝ)
            exact max_le (Nat.cast_nonneg _) (by linarith only [rad_triangle w u o.val, hSup', hRange'])
          exact Or.inl hTail
        · have hUpper : label - pc ≤ cut.b_star := by linarith only [le_of_not_gt hHigh]
          obtain ⟨j, hj, hj'⟩ := exists_dyadic_bin (sub_pos.mpr hLabel) hUpper
          have hjLo : pc + b j < label := by dsimp only [b]; linarith only [hj]
          have hjHi : label ≤ pc + 2 * b j := by dsimp only [b]; linarith only [hj']
          have hParent : u ∈ parents := Finset.mem_filter.mpr ⟨(mem_finiteBox _ _ _).mpr hRange, hu, hAdj⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨u, hParent, mem_iUnion.mpr
            ⟨j, parent_mem_preContact he hjLo, hjLo, hjHi⟩⟩)
  have hBins (u : Site d) (hu : u ∈ parents) :
      μ.real (⋃ n, E u n) ≤ K * F_D R o cut.b_star u := by
    have huD := (Finset.mem_filter.mp hu).2.1
    have hAdj := (Finset.mem_filter.mp hu).2.2
    let majorant (n : ℕ) := K * (b n * f_b R o (b n) u)
    have hNonneg (n : ℕ) : 0 ≤ majorant n :=
      mul_nonneg hK.le (mul_nonneg (dyadicLevel_positive cut.ordered.1 (n + 1)).le measureReal_nonneg)
    have hSummable : Summable majorant := (weightedPrefix_summable o cut.ordered.1 u).mul_left K
    have hEach (n : ℕ) : μ (E u n) ≤ ENNReal.ofReal (majorant n) := by
      have hb := dyadicLevel_positive cut.ordered.1 (n + 1)
      have hMax : b n ≤ cut.b_max := (dyadicLevel_le cut.ordered.1.le _).trans
        (cut.ordered.2.1.trans cut.ordered.2.2)
      have hTop : pc + 2 * b n < 1 := by linarith only [cut.b_max_bounds.2.2, hMax]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (hNonneg n)).mpr
        (exit_bin_le o huD hw hAdj hb hTop)
    have hMeasure : μ (⋃ n, E u n) ≤ ENNReal.ofReal (∑' n, majorant n) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hNonneg hSummable]
      exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hEach)
    have hReal := ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hNonneg) hMeasure
    simpa only [Measure.real, majorant, tsum_mul_left, F_D, b, dyadicLevel] using hReal
  have hParents : μ.real (⋃ u ∈ parents, ⋃ n, E u n) ≤ N * (K * C * S) * k 2 (w - o.val) := by
    calc
      _ ≤ ∑ u ∈ parents, μ.real (⋃ n, E u n) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _u ∈ parents, (K * C * S) * k 2 (w - o.val) := by
        refine Finset.sum_le_sum fun u hu => (hBins u hu).trans ?_
        have huBox := (mem_finiteBox _ _ _).mp (Finset.mem_filter.mp hu).1
        have huRange : rad (w - u) ≤ R := by
          have h : (rad (u - w) : ℝ) ≤ R := Nat.cast_le.mpr huBox
          rw [WP2.ModelChecks.rad_eq_norm, norm_sub_rev, ← WP2.ModelChecks.rad_eq_norm] at h
          exact_mod_cast h
        have hShift := kernel_near hd₂ w u o.val huRange
        calc
          _ ≤ K * (C * k 2 (u - o.val)) := mul_le_mul_of_nonneg_left (density D o u) hK.le
          _ ≤ K * (C * (S * k 2 (w - o.val))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hShift hC.le) hK.le
          _ = _ := by ring
      _ ≤ _ := by
        have hCard : (parents.card : ℝ) ≤ N := by
          have h : parents.card ≤ (finiteBox w R).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          rw [card_finiteBox] at h
          change (parents.card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ d
          exact_mod_cast h
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          _ ≤ N * ((K * C * S) * k 2 (w - o.val)) :=
            mul_le_mul_of_nonneg_right hCard (mul_nonneg (show 0 ≤ K * C * S by positivity)
              (kernel_two_pos _).le)
          _ = _ := by ring
  calc
    _ ≤ μ.real (H ∪ ⋃ u ∈ parents, ⋃ n, E u n) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hCover)
    _ ≤ μ.real H + μ.real (⋃ u ∈ parents, ⋃ n, E u n) := measureReal_union_le _ _
    _ ≤ M * k 2 (w - o.val) + N * (K * C * S) * k 2 (w - o.val) := add_le_add (tail D o w) hParents
    _ = _ := by ring

/-- Proposition 4 with the cube estimate of result 8. Results 9 and 26 both
need the witness from manuscript lines 511–517, used in lines 1323–1325. -/
theorem propPoint_of_inputs :
    paperPropExactMoment → paperLemExploration → paperPropPrefixRadius → paperLemDyadicDensity →
    paperLemLocal → paperPropPoint := by
  intro moment exploration radius density cube d R mf
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega)
  obtain ⟨c_cube, hc, hCube⟩ := cube d R mf
  obtain ⟨C, hC, hExpl⟩ := exploration d R mf c_cube hc hCube
  obtain ⟨T, hT, hTrunc⟩ := truncated_kernel_bound mf
  let A := C ^ (2 : ℕ) * T * (2 * (R : ℝ) + 2) ^ (2 : ℕ)
  obtain ⟨armMax, ⟨cut⟩⟩ := exists_point_cutoffs mf moment hc (show 0 < A by positivity)
  have hDyadic : dyadicExplorationBounds d R c_cube C := by
    intro armMax coef cut D o b hb hMax
    exact (hExpl armMax coef cut D o b hb hMax).2
  obtain ⟨F, hF, hDensity⟩ := density radius d R mf c_cube hc hCube C hC hDyadic T hT hTrunc armMax cut
  obtain ⟨M, hM, hTail⟩ := fixed_level_tail mf moment radius cut
  let N := (2 * (R : ℝ) + 1) ^ d * (1 + (R : ℝ)) ^ ((d : ℝ) - 2)
  have hArrivals (D : Finset (Site d)) (o : D) (z : Site d) :
      a_b R o 0 z ≤ (M + C * (F * N)) * k 2 (z - o.val) := by
    have hConv := conv_shifted_majorant oneR_support (oneR_nonneg R) (hDensity D o) z
    calc
      _ ≤ a_b R o cut.b_star z + C * conv (oneR R) (F_D R o cut.b_star) z :=
        arrival_zero_le cut hC.le hDyadic o z
      _ ≤ M * k 2 (z - o.val) + C * (F * (N * k 2 (z - o.val))) :=
        add_le_add ((arrival_le_radius_tail o cut.b_star z).trans (hTail D o z))
          (mul_le_mul_of_nonneg_left (hConv.trans
            (mul_le_mul_of_nonneg_left (oneR_kernel_le hd₂ R (z - o.val)) hF.le)) hC.le)
      _ = _ := by ring
  have hVisits (D : Finset (Site d)) (o : D) (z : Site d) :
      weakVisitProb R o z ≤ C * conv (k 2) (rootMass o.val + a_b R o 0) z :=
    (hExpl armMax A cut D o cut.b_star cut.ordered.1 (cut.ordered.2.1.trans cut.ordered.2.2)).1 z
  obtain ⟨I, hI, hInterior⟩ := interior_visit_le hC (by positivity) mf hVisits hArrivals
  obtain ⟨E, hE, hExit⟩ := first_exit_le mf cut hM hF hTail hDensity
  refine ⟨I + E, by positivity, fun D o => ⟨fun y _ => ?_, fun w hw => ?_⟩⟩
  · exact (hInterior D o y).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le)
      (Real.rpow_nonneg (by positivity) _))
  · exact (hExit D o w hw).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hI.le)
      (kernel_two_pos _).le)

end MSF.Highdim
