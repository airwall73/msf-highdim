import MSF.Highdim.StatementsB
import MSF.Highdim.Vocabulary

/-! Result 26. The bin bounds telescope, and the two estimates of result 25
control the fixed-level arrivals and the varying-radius face averages. -/

namespace MSF.Highdim

open Filter MeasureTheory
open WP2 (Site rad box)
open WP2.FaceMass (finiteBox mem_finiteBox card_finiteBox)
open scoped BigOperators Topology

open private dyadicExplorationBounds preContactRadius V_b_subset_domain
  weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private rootMass from MSF.Highdim.StatementsA
open private kernel_three_halves_rows from MSF.Highdim.Vocabulary

private noncomputable def dyadicLevel (bStar : ℝ) (n : ℕ) : ℝ := bStar / 2 ^ n

private theorem dyadicLevel_double (bStar : ℝ) (n : ℕ) :
    2 * dyadicLevel bStar (n + 1) = dyadicLevel bStar n := by
  simp only [dyadicLevel, pow_succ, ← div_div]
  ring

private theorem dyadicLevel_positive {bStar : ℝ} (hbStar : 0 < bStar) (n : ℕ) :
    0 < dyadicLevel bStar n := div_pos hbStar (by positivity)

private theorem dyadicLevel_le {bStar : ℝ} (hbStar : 0 ≤ bStar) (n : ℕ) :
    dyadicLevel bStar n ≤ bStar := div_le_self hbStar (one_le_pow₀ (by norm_num))

private theorem dyadicWeights_hasSum (bStar : ℝ) :
    HasSum (fun n : ℕ => dyadicLevel bStar (n + 1)) bStar := by
  convert hasSum_geometric_two.mul_left (bStar / 2) using 1
  · funext n
    simp only [dyadicLevel, pow_succ, div_pow, one_pow]
    ring
  · ring

private theorem weightedPrefix_summable {d R : ℕ} {D : Finset (Site d)} (o : D)
    {bStar : ℝ} (hbStar : 0 < bStar) (x : Site d) :
    Summable (fun n : ℕ => dyadicLevel bStar (n + 1) * f_b R o (dyadicLevel bStar (n + 1)) x) := by
  let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
  exact (dyadicWeights_hasSum bStar).summable.of_nonneg_of_le
    (fun n => mul_nonneg (dyadicLevel_positive hbStar (n + 1)).le measureReal_nonneg)
    (fun n => mul_le_of_le_one_right (dyadicLevel_positive hbStar (n + 1)).le measureReal_le_one)

private theorem prefix_off_domain {d R : ℕ} {D : Finset (Site d)} (o : D)
    (b : ℝ) {z : Site d} (hz : z ∉ D) : f_b R o b z = 0 := by
  have hEmpty : {ω : WeakExitWgt R D | z ∈ V_b ω o b} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω h => hz (V_b_subset_domain ω o b h)
  simp [f_b, hEmpty]

private theorem arrival_off_domain {d R : ℕ} {D : Finset (Site d)} (o : D)
    (b : ℝ) {z : Site d} (hz : z ∉ D) : a_b R o b z = 0 := by
  simp [a_b, hz]

private theorem density_le_cutoff {d R : ℕ} {D : Finset (Site d)} (o : D)
    {bStar : ℝ} (hbStar : 0 < bStar) (x : Site d) : F_D R o bStar x ≤ bStar := by
  let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
  calc
    _ ≤ ∑' n, dyadicLevel bStar (n + 1) := (weightedPrefix_summable (R := R) o hbStar x).tsum_le_tsum
      (fun n => mul_le_of_le_one_right (dyadicLevel_positive hbStar (n + 1)).le measureReal_le_one)
      (dyadicWeights_hasSum bStar).summable
    _ = bStar := (dyadicWeights_hasSum bStar).tsum_eq

private theorem conv_eq_sum_of_support {d : ℕ} {S : Finset (Site d)} (kernel g : Site d → ℝ)
    (hSupport : ∀ z ∉ S, kernel z = 0) (x : Site d) :
    conv kernel g x = ∑ z ∈ S, g (x - z) * kernel z :=
  tsum_eq_sum (fun z hz => by rw [hSupport z hz, mul_zero])

private theorem conv_tsum_at_source {d : ℕ} (kernel g : Site d → ℝ) (x : Site d) :
    conv kernel g x = ∑' z, g z * kernel (x - z) := by
  unfold conv WP2.latticeConv
  simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
    ((Equiv.subLeft x).tsum_eq (fun z => g (x - z) * kernel z)).symm

private theorem conv_eq_sum_at_source {d : ℕ} {S : Finset (Site d)}
    (kernel g : Site d → ℝ) (hSupport : ∀ z ∉ S, g z = 0) (x : Site d) :
    conv kernel g x = ∑ z ∈ S, g z * kernel (x - z) := by
  rw [conv_tsum_at_source]
  exact tsum_eq_sum (fun z hz => by rw [hSupport z hz, zero_mul])

private theorem rad_triangle {d : ℕ} (x y z : Site d) :
    (rad (x - z) : ℝ) ≤ (rad (x - y) : ℝ) + rad (y - z) := by
  simpa only [WP2.ModelChecks.rad_eq_norm, dist_eq_norm] using dist_triangle x y z

private theorem rad_le_of_spreadAdj {d R : ℕ} {x y : Site d} (h : spreadAdj R x y) :
    rad (x - y) ≤ R := by
  rw [WP2.ModelChecks.rad_le_iff]
  intro i
  have hCoord := Finset.single_le_sum (f := fun j : Fin d => (x j - y j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hCoord.trans h.2

private theorem oneR_nonneg {d : ℕ} (R : ℕ) (z : Site d) : 0 ≤ oneR R z := by
  unfold oneR
  split <;> norm_num

private theorem oneR_support {d R : ℕ} (z : Site d) (hz : z ∉ finiteBox 0 R) :
    oneR R z = 0 := by
  have h : ¬ spreadAdj R 0 z := by
    intro hAdj
    exact hz ((mem_finiteBox _ _ _).mpr (rad_le_of_spreadAdj (SimpleGraph.Adj.symm
      (G := spreadGraph d R) hAdj)))
  simp [oneR, h]

/-- The bin bound telescopes from the fixed level to every dyadic level (lines 1809–1823). -/
private theorem dyadicArrival_le {d R : ℕ} {armMax c_cube absorbCoeff C : ℝ}
    (cut : Cutoffs d R armMax c_cube absorbCoeff) (hC : 0 ≤ C)
    (exploration : dyadicExplorationBounds d R c_cube C) {D : Finset (Site d)}
    (o : D) (n : ℕ) (y : Site d) :
    a_b R o (dyadicLevel cut.b_star n) y ≤
      a_b R o cut.b_star y + C * conv (oneR R) (F_D R o cut.b_star) y := by
  classical
  let level := dyadicLevel cut.b_star
  let term (m : ℕ) := level (m + 1) * conv (oneR R) (f_b R o (level (m + 1))) y
  have hPartial : (∑ m ∈ Finset.range n, term m) ≤ conv (oneR R) (F_D R o cut.b_star) y := by
    simp only [term, conv_eq_sum_of_support _ _ oneR_support, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (oneR_nonneg R z)
    exact (weightedPrefix_summable (R := R) o cut.ordered.1 (y - z)).sum_le_tsum _
      (fun m _ => mul_nonneg (dyadicLevel_positive cut.ordered.1 (m + 1)).le measureReal_nonneg)
  have hTelescoped : a_b R o (level n) y - a_b R o cut.b_star y ≤ C * ∑ m ∈ Finset.range n, term m := by
    calc
      _ = ∑ m ∈ Finset.range n, (a_b R o (level (m + 1)) y - a_b R o (level m) y) := by
        rw [Finset.sum_range_sub (fun m => a_b R o (level m) y)]
        simp [level, dyadicLevel]
      _ ≤ ∑ m ∈ Finset.range n, C * term m := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hb := dyadicLevel_positive cut.ordered.1 (m + 1)
        have hMax := (dyadicLevel_le cut.ordered.1.le (m + 1)).trans
          (cut.ordered.2.1.trans cut.ordered.2.2)
        simpa only [term, level, dyadicLevel_double, mul_assoc] using
          (exploration armMax absorbCoeff cut D o _ hb hMax).1 y
      _ = _ := (Finset.mul_sum ..).symm
  exact sub_le_iff_le_add'.mp (hTelescoped.trans (mul_le_mul_of_nonneg_left hPartial hC))

private theorem box_indicator_support {d r : ℕ} (g : Site d → ℝ) (z : Site d)
    (hz : z ∉ finiteBox 0 r) : (box 0 r).indicator g z = 0 :=
  Set.indicator_of_notMem (fun h => hz ((mem_finiteBox _ _ _).mpr h)) _

private theorem K_nonneg {d : ℕ} (ℓ : ℕ) (z : Site d) : 0 ≤ K_ℓ ℓ z := by
  unfold K_ℓ
  exact Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _) _

private theorem phi_nonneg {d : ℕ} (ℓ : ℕ) (z : Site d) : 0 ≤ φ_ℓ ℓ z :=
  Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _) _

private theorem mem_weakPrimVisited_iff {d R : ℕ} {D : Finset (Site d)}
    (ω : WeakExitWgt R D) (o : D) (z : Site d) (n : ℕ) :
    z ∈ weakPrimVisited ω o n ↔ ∃ i ≤ n, weakPrimAt ω o i = some z := by
  classical
  induction n with
  | zero => simp [weakPrimVisited, weakPrimAt, eq_comm]
  | succ n ih =>
    have hIndices : (∃ i ≤ n + 1, weakPrimAt ω o i = some z) ↔
        weakPrimAt ω o (n + 1) = some z ∨ ∃ i ≤ n, weakPrimAt ω o i = some z := by
      constructor
      · rintro ⟨i, hi, he⟩
        by_cases hle : i ≤ n
        · exact Or.inr ⟨i, hle, he⟩
        · obtain rfl : i = n + 1 := by omega
          exact Or.inl he
      · rintro (he | ⟨i, hi, he⟩)
        · exact ⟨n + 1, le_rfl, he⟩
        · exact ⟨i, by omega, he⟩
    rw [hIndices]
    change z ∈ (match weakPrimEdge ω o n with
      | some e => insert e.2 (weakPrimVisited ω o n)
      | none => weakPrimVisited ω o n) ↔ _
    cases hEdge : weakPrimEdge ω o n <;> simp [hEdge, weakPrimAt, ih, eq_comm]

private theorem weakPrimEdge_minimizes {d R : ℕ} {D : Finset (Site d)}
    {ω : WeakExitWgt R D} {o : D} {n : ℕ} {e : Site d × Site d}
    (hEdge : weakPrimEdge ω o n = some e) :
    let seen := weakPrimVisited ω o n
    (seen ⊆ D ∧ e.1 ∈ seen ∧ e.2 ∉ seen ∧ spreadAdj R e.1 e.2) ∧
      ∀ u v, u ∈ seen → v ∉ seen → spreadAdj R u v →
        spreadWeight (weakExitExtend ω) e.1 e.2 ≤ spreadWeight (weakExitExtend ω) u v := by
  dsimp (config := { zetaHave := true }) only [weakPrimEdge, weakPrimNext] at hEdge
  split at hEdge
  next hExists =>
    have he : hExists.choose = e := Option.some.inj hEdge
    have h := hExists.choose_spec
    rw [he] at h
    exact ⟨h.1, fun u v hu hv hAdj => h.2 (u, v) ⟨h.1.1, hu, hv, hAdj⟩⟩
  next => contradiction

/-- An edge above the contact level has its parent strictly before first contact. -/
private theorem parent_mem_preContact {d R : ℕ} {D : Finset (Site d)}
    {ω : WeakExitWgt R D} {o : D} {b : ℝ} {n : ℕ} {u z : Site d}
    (hEdge : weakPrimEdge ω o n = some (u, z))
    (hHeavy : (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u z) :
    u ∈ V_b ω o b := by
  classical
  let seen := weakPrimVisited ω o n
  have hMin := weakPrimEdge_minimizes hEdge
  have hDisjoint (x : Site d) (hx : x ∈ seen) : x ∉ S_b ω b := by
    rintro (hOutside | ⟨_, y, hy, hPath⟩)
    · exact hOutside (hMin.1.1 hx)
    have hy' : y ∉ seen := fun h => hy (hMin.1.1 h)
    have hCross : ∃ v w, v ∈ seen ∧ w ∉ seen ∧
        spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + b) v w := by
      revert hx
      refine hPath.head_induction_on (fun h => (hy' h).elim) ?_
      intro v w hStep _ ih hv
      by_cases hw : w ∈ seen
      · exact ih hw
      · exact ⟨v, w, hv, hw, hStep.2⟩
    obtain ⟨v, w, hv, hw, hOpen⟩ := hCross
    exact hHeavy.not_ge ((hMin.2 v w hv hw hOpen.1).trans hOpen.2)
  obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o u n).mp hMin.1.2.1
  exact ⟨i, hAt, fun j hj x hx => hDisjoint x
    ((mem_weakPrimVisited_iff ω o x n).mpr ⟨j, hj.trans hi, hx⟩)⟩

private theorem arrival_le_radius_tail {d R : ℕ} {D : Finset (Site d)} (o : D)
    (b : ℝ) (z : Site d) : a_b R o b z ≤ (weakExitLaw R D).real
      {ω | max 0 ((rad (z - o.val) : ℝ) - R) ≤ (preContactRadius ω o b : ℝ)} := by
  classical
  let : IsProbabilityMeasure (weakExitLaw R D) := weakExitLaw_isProbabilityMeasure D
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨_, _, n, u, hu, hEdge, hHeavy⟩
  have hPrefix := parent_mem_preContact hEdge hHeavy
  have hSup : rad (u - o.val) ≤ preContactRadius ω o b :=
    Finset.le_sup (f := fun v => rad (v - o.val)) (Finset.mem_filter.mpr ⟨hu, hPrefix⟩)
  have hStep := rad_le_of_spreadAdj (SimpleGraph.Adj.symm (G := spreadGraph d R)
    (weakPrimEdge_minimizes hEdge).1.2.2.2)
  have hStep' : (rad (z - u) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hStep
  have hSup' : (rad (u - o.val) : ℝ) ≤ (preContactRadius ω o b : ℝ) := by exact_mod_cast hSup
  change max 0 ((rad (z - o.val) : ℝ) - R) ≤ (preContactRadius ω o b : ℝ)
  exact max_le (by positivity) (by linarith only [rad_triangle z u o.val, hStep', hSup'])

private theorem kernel_two_pos {d : ℕ} (z : Site d) : 0 < k 2 z :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem kernel_product_le {d : ℕ} (hd : (2 : ℝ) ≤ d) (x z o : Site d) :
    k 2 (x - z) * k 2 (z - o) ≤ k 2 (x - o) := by
  have hBase : 1 + (rad (x - o) : ℝ) ≤
      (1 + (rad (x - z) : ℝ)) * (1 + (rad (z - o) : ℝ)) := by
    nlinarith only [rad_triangle x z o,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (rad (x - z))) (Nat.cast_nonneg (rad (z - o)))]
  simpa only [k, Real.mul_rpow (by positivity : 0 ≤ 1 + (rad (x - z) : ℝ))
    (by positivity : 0 ≤ 1 + (rad (z - o) : ℝ))] using
    (Real.rpow_le_rpow_of_nonpos (by positivity) hBase (sub_nonpos.mpr hd))

/-- The fixed-level convolution in lines 1824–1829, from the radius probability. -/
private theorem fixedLevelArrival_convolution_le {d R : ℕ} (mf : MeanField d R)
    {armMax c_cube absorbCoeff : ℝ} (cut : Cutoffs d R armMax c_cube absorbCoeff)
    (moment : paperPropExactMoment) (radius : paperPropPrefixRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset (Site d)) (o : D) (x : Site d),
      conv (k 2) (a_b R o cut.b_star) x ≤ C * k 2 (x - o.val) := by
  classical
  have hd : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by have := mf.dim_gt_six; omega)
  let e : ℝ := 2 - d
  let H : ℝ := -(e + e * (3 / 2))
  have hH : 0 < H := by dsimp [H, e]; linarith
  obtain ⟨C_H, hC_H, hTail⟩ := radius moment d R mf armMax c_cube absorbCoeff cut H hH
  obtain ⟨J, hJ, hRows⟩ := kernel_three_halves_rows mf.dim_gt_six
  let s := Real.sqrt cut.b_star
  have hs : 0 < s := Real.sqrt_pos.2 cut.ordered.1
  let B : ℝ := 1 + R + s⁻¹
  have hB : 0 < B := by positivity
  have hBS : 1 ≤ B * s := (inv_le_iff_one_le_mul₀ hs).mp
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + (R : ℝ)))
  let M := C_H * B ^ H
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M * J, mul_pos hM hJ, fun D o x => ?_⟩
  have hPoint (z : Site d) : a_b R o cut.b_star z ≤
      M * (k 2 (z - o.val) * WP2.k (o.val - z) ^ (3 / 2 : ℝ)) := by
    let r : ℝ := max 0 ((rad (z - o.val) : ℝ) - R)
    have hr : 0 ≤ r := le_max_left _ _
    have hBase : (1 + (rad (z - o.val) : ℝ)) / B ≤ 1 + r * s := by
      apply (div_le_iff₀ hB).2
      have hz := le_max_right 0 ((rad (z - o.val) : ℝ) - R)
      have hBr := mul_le_mul_of_nonneg_right hBS hr
      have hB' : 1 + (R : ℝ) ≤ B := le_add_of_nonneg_right (inv_nonneg.mpr hs.le)
      dsimp only [r] at hBr ⊢
      nlinarith only [hB', hz, hBr]
    have hSym : WP2.k (o.val - z) = k 2 (z - o.val) := by
      simp only [WP2.k, k, WP2.ModelChecks.rad_eq_norm, norm_sub_rev o.val z]
    calc
      _ ≤ C_H * (1 + r * s) ^ (-H) := (arrival_le_radius_tail o _ z).trans
        (hTail D o cut.b_star r cut.ordered.1 le_rfl hr).1
      _ ≤ C_H * ((1 + (rad (z - o.val) : ℝ)) / B) ^ (-H) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hBase (neg_nonpos.mpr hH.le)) hC_H.le
      _ = _ := by
        rw [hSym, Real.div_rpow (by positivity) hB.le, div_eq_mul_inv,
          ← Real.rpow_neg hB.le, neg_neg,
          Real.rpow_add (by positivity), Real.rpow_mul (by positivity)]
        change C_H * ((k 2 (z - o.val) * k 2 (z - o.val) ^ (3 / 2 : ℝ)) * B ^ H) = _
        dsimp only [M]
        ring
  rw [conv_eq_sum_at_source (k 2) _ (fun z hz => arrival_off_domain o _ hz)]
  calc
    _ ≤ ∑ z ∈ D, (M * k 2 (x - o.val)) * WP2.k (o.val - z) ^ (3 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro z _
      calc
        _ ≤ (M * (k 2 (z - o.val) * WP2.k (o.val - z) ^ (3 / 2 : ℝ))) * k 2 (x - z) :=
          mul_le_mul_of_nonneg_right (hPoint z) (kernel_two_pos _).le
        _ = (M * WP2.k (o.val - z) ^ (3 / 2 : ℝ)) * (k 2 (x - z) * k 2 (z - o.val)) := by ring
        _ ≤ (M * WP2.k (o.val - z) ^ (3 / 2 : ℝ)) * k 2 (x - o.val) :=
          mul_le_mul_of_nonneg_left (kernel_product_le hd.le x z o.val)
            (mul_nonneg hM.le (Real.rpow_nonneg (kernel_two_pos _).le _))
        _ = _ := by ring
    _ = (M * k 2 (x - o.val)) * ∑ z ∈ D, WP2.k (o.val - z) ^ (3 / 2 : ℝ) :=
      (Finset.mul_sum ..).symm
    _ ≤ (M * k 2 (x - o.val)) * J :=
      mul_le_mul_of_nonneg_left (hRows D o.val) (mul_nonneg hM.le (kernel_two_pos _).le)
    _ = _ := by ring

private theorem truncatedSource_le {d R : ℕ} {D : Finset (Site d)} (o : D)
    (bStar C : ℝ) (x : Site d) (ℓ : ℕ)
    (hArrival : conv (k 2) (a_b R o bStar) x ≤ C * k 2 (x - o.val)) :
    conv (K_ℓ ℓ) (rootMass o.val + a_b R o bStar) x ≤ (1 + C) * k 2 (x - o.val) := by
  classical
  have hSupport (z : Site d) (hz : z ∉ D) : (rootMass o.val + a_b R o bStar) z = 0 := by
    have hne : z ≠ o.val := fun h => hz (h.symm ▸ o.property)
    simp [rootMass, hne, arrival_off_domain o bStar hz]
  rw [conv_eq_sum_at_source _ _ hSupport]
  calc
    _ ≤ ∑ z ∈ D, (rootMass o.val + a_b R o bStar) z * k 2 (x - z) := by
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ?_
      · unfold K_ℓ
        by_cases hz : x - z ∈ box 0 (3 * ℓ)
        · rw [Set.indicator_of_mem hz]
          exact le_rfl
        · rw [Set.indicator_of_notMem hz]
          exact (kernel_two_pos _).le
      · exact add_nonneg (by unfold rootMass; split <;> norm_num) measureReal_nonneg
    _ = k 2 (x - o.val) + conv (k 2) (a_b R o bStar) x := by
      rw [conv_eq_sum_at_source (k 2) _ (fun z hz => arrival_off_domain o _ hz)]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, rootMass, ite_mul, one_mul, zero_mul]
      simp [o.property]
    _ ≤ _ := by linarith only [hArrival]

/-- Restrict the face average to the tail subset. Radius zero gives the total mass. -/
private theorem face_le_prefix_tail {d R : ℕ} {D : Finset (Site d)} (o : D)
    (b r : ℝ) (x : Site d) (ℓ : ℕ)
    (hFar : ∀ z : Site d, rad (x - z) ≤ 3 * ℓ → r ≤ (rad (z - o.val) : ℝ)) :
    conv (φ_ℓ ℓ) (f_b R o b) x ≤ (ℓ : ℝ) ^ (-(d : ℝ)) *
      ∑' z : {z : Site d // r ≤ (rad (z - o.val) : ℝ)}, f_b R o b z.val := by
  classical
  let T := {z : Site d | r ≤ (rad (z - o.val) : ℝ)}
  let g (z : Site d) := f_b R o b z * φ_ℓ ℓ (x - z)
  have hg : Summable g := summable_of_ne_finset_zero (s := D) (fun z hz => by
    simp [g, prefix_off_domain o b hz])
  have hf : Summable (f_b R o b) := summable_of_ne_finset_zero (s := D)
    (fun z hz => prefix_off_domain o b hz)
  have hSupport : Function.support g ⊆ T := by
    intro z hz
    by_contra hOut
    have hzBox : x - z ∉ box 0 (3 * ℓ) := by
      intro h
      apply hOut
      apply hFar
      simpa only [sub_zero] using (show rad ((x - z) - 0) ≤ 3 * ℓ from h)
    exact hz (by simp [g, φ_ℓ, hzBox])
  rw [conv_tsum_at_source, ← tsum_subtype_eq_of_support_subset hSupport]
  let scale : ℝ := (ℓ : ℝ) ^ (-(d : ℝ))
  change (∑' z : T, g z.val) ≤ scale * ∑' z : T, f_b R o b z.val
  rw [← tsum_mul_left]
  refine (hg.comp_injective Subtype.val_injective).tsum_le_tsum (fun z => ?_)
    ((hf.comp_injective Subtype.val_injective).mul_left scale)
  rw [mul_comm scale]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  unfold φ_ℓ
  by_cases hz : x - z.val ∈ box 0 (3 * ℓ)
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz]
    exact Real.rpow_nonneg (by positivity) _

private theorem conv_shifted_majorant {d : ℕ} {S : Finset (Site d)}
    {kernel g f : Site d → ℝ} (hSupport : ∀ z ∉ S, kernel z = 0) (hKernel : ∀ z, 0 ≤ kernel z)
    {A : ℝ} {o : Site d} (hMajor : ∀ y, f y ≤ A * g (y - o)) (x : Site d) :
    conv kernel f x ≤ A * conv kernel g (x - o) := by
  rw [conv_eq_sum_of_support _ _ hSupport, conv_eq_sum_of_support _ _ hSupport, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc, sub_right_comm x o z]
  exact mul_le_mul_of_nonneg_right (hMajor (x - z)) (hKernel z)

/-- The bin and truncated-kernel bounds absorb the arrival feedback for an
admissible sequence of radii with a small weighted square sum. -/
private theorem dyadicDensity_arrival_absorption {d R : ℕ} {armMax c_cube C C_trunc : ℝ}
    (cut : Cutoffs d R armMax c_cube (C ^ (2 : ℕ) * C_trunc * (2 * (R : ℝ) + 2) ^ (2 : ℕ)))
    (hC : 0 ≤ C) (exploration : dyadicExplorationBounds d R c_cube C)
    (truncated : ∀ ℓ : ℕ, 2 * R + 2 ≤ ℓ → ∀ x : Site d,
      conv (K_ℓ ℓ) (conv (oneR R) (k 2)) x ≤ C_trunc * (ℓ : ℝ) ^ (2 : ℕ) * k 2 x)
    {D : Finset (Site d)} (o : D) {A S : ℝ} (hA : 0 ≤ A)
    (hEnvelope : ∀ y, F_D R o cut.b_star y ≤ A * k 2 (y - o.val)) (x : Site d) :
    let b (n : ℕ) := dyadicLevel cut.b_star (n + 1)
    ∀ ℓ : ℕ → ℕ,
      (∀ n, 2 * R + 2 ≤ ℓ n) →
      (∀ n, (ℓ n : ℝ) ≤ Real.sqrt (c_cube / b n) / 2) →
      (∀ n, conv (K_ℓ (ℓ n)) (rootMass o.val + a_b R o cut.b_star) x ≤ S * k 2 (x - o.val)) →
      Summable (fun n => b n * (ℓ n : ℝ) ^ (2 : ℕ)) →
      C ^ (2 : ℕ) * C_trunc * (∑' n, b n * (ℓ n : ℝ) ^ (2 : ℕ)) ≤ 1 / 2 →
      Summable (fun n => b n * conv (φ_ℓ (ℓ n)) (f_b R o (b n)) x) →
      F_D R o cut.b_star x ≤ (C * cut.b_star * S + A / 2) * k 2 (x - o.val) +
        C * ∑' n, b n * conv (φ_ℓ (ℓ n)) (f_b R o (b n)) x := by
  intro b ℓ hℓ hAdmissible hSource hWeights hSmall hFaces
  let source := rootMass o.val + a_b R o cut.b_star
  let kernel := k 2 (x - o.val)
  have hArrivals (n : ℕ) : conv (K_ℓ (ℓ n)) (rootMass o.val + a_b R o (b n)) x ≤
      conv (K_ℓ (ℓ n)) source x + C * conv (K_ℓ (ℓ n)) (conv (oneR R) (F_D R o cut.b_star)) x := by
    have hK := box_indicator_support (r := 3 * ℓ n) (WP2.k : Site d → ℝ)
    simp only [conv_eq_sum_of_support (K_ℓ (ℓ n)) _ hK, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (K_nonneg (ℓ n) z)
    change rootMass o.val (x - z) + a_b R o (b n) (x - z) ≤
      (rootMass o.val (x - z) + a_b R o cut.b_star (x - z)) +
        C * conv (oneR R) (F_D R o cut.b_star) (x - z)
    rw [add_assoc]
    exact add_le_add le_rfl (dyadicArrival_le cut hC exploration o (n + 1) (x - z))
  have hFeedback (n : ℕ) : conv (K_ℓ (ℓ n)) (conv (oneR R) (F_D R o cut.b_star)) x ≤
      A * (C_trunc * (ℓ n : ℝ) ^ (2 : ℕ) * kernel) := by
    have hK := box_indicator_support (r := 3 * ℓ n) (WP2.k : Site d → ℝ)
    exact (conv_shifted_majorant hK (K_nonneg (ℓ n))
      (conv_shifted_majorant oneR_support (oneR_nonneg R) hEnvelope) x).trans
      (mul_le_mul_of_nonneg_left (truncated (ℓ n) (hℓ n) (x - o.val)) hA)
  let feedback := C ^ (2 : ℕ) * C_trunc * (A * kernel)
  let face (n : ℕ) := b n * conv (φ_ℓ (ℓ n)) (f_b R o (b n)) x
  have hLevel (n : ℕ) : b n * f_b R o (b n) x ≤
      (b n * (C * S * kernel) + (b n * (ℓ n : ℝ) ^ (2 : ℕ)) * feedback) + C * face n := by
    have hb : 0 < b n := dyadicLevel_positive cut.ordered.1 (n + 1)
    have hbMax := (dyadicLevel_le cut.ordered.1.le (n + 1)).trans
      (cut.ordered.2.1.trans cut.ordered.2.2)
    have hFace := (exploration armMax _ cut D o (b n) hb hbMax).2 (ℓ n) (hℓ n) (hAdmissible n) x
    have hRate := mul_le_mul_of_nonneg_left ((hArrivals n).trans
      (add_le_add (hSource n) (mul_le_mul_of_nonneg_left (hFeedback n) hC))) hC
    calc
      _ ≤ b n * (C * (S * kernel + C * (A * (C_trunc * (ℓ n : ℝ) ^ (2 : ℕ) * kernel))) +
          C * conv (φ_ℓ (ℓ n)) (f_b R o (b n)) x) :=
        mul_le_mul_of_nonneg_left (hFace.trans (add_le_add hRate le_rfl)) hb.le
      _ = _ := by dsimp only [feedback, face]; ring
  have hSum := (((dyadicWeights_hasSum cut.b_star).mul_right (C * S * kernel)).add
    (hWeights.hasSum.mul_right feedback)).add (hFaces.hasSum.mul_left C)
  have hTotal := (weightedPrefix_summable (R := R) o cut.ordered.1 x).tsum_le_tsum hLevel hSum.summable
  rw [hSum.tsum_eq] at hTotal
  refine hTotal.trans (add_le_add ?_ le_rfl)
  have hKernel : 0 ≤ kernel := (kernel_two_pos _).le
  calc
    _ = cut.b_star * (C * S * kernel) +
        (C ^ (2 : ℕ) * C_trunc * (∑' n, b n * (ℓ n : ℝ) ^ (2 : ℕ))) * (A * kernel) := by
      dsimp only [feedback]; ring
    _ ≤ cut.b_star * (C * S * kernel) + 1 / 2 * (A * kernel) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hSmall (mul_nonneg hA hKernel))
    _ = _ := by ring

private theorem shifted_series {g : ℕ → ℝ} (hg : Summable g) (hg₀ : ∀ n, 0 ≤ g n) :
    ∃ J : ℝ, 0 < J ∧ ∀ m : ℕ,
      Summable (fun n : ℕ => g ((n : ℤ) - m).natAbs) ∧
      (∑' n : ℕ, g ((n : ℤ) - m).natAbs) ≤ J := by
  have hInt : Summable (fun j : ℤ => g j.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hg, by simpa using hg⟩
  let J := ∑' j : ℤ, g j.natAbs
  have hJ : 0 ≤ J := tsum_nonneg (fun j => hg₀ j.natAbs)
  refine ⟨J + 1, by linarith, fun m => ?_⟩
  let shift (n : ℕ) : ℤ := (n : ℤ) - m
  have hInj : Function.Injective shift := by
    intro i j h
    dsimp [shift] at h
    omega
  have hSum := hInt.comp_injective hInj
  exact ⟨hSum, (hSum.tsum_le_tsum_of_inj shift hInj (fun j _ => hg₀ j.natAbs)
    (fun _ => le_rfl) hInt).trans (le_add_of_nonneg_right zero_le_one)⟩

private theorem dyadicScale_add {bStar : ℝ} (hStar : 0 < bStar) (n j : ℕ) :
    Real.sqrt (dyadicLevel bStar (n + j + 1)) =
      Real.sqrt (dyadicLevel bStar (n + 1)) * (Real.sqrt 2)⁻¹ ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : dyadicLevel bStar (n + (j + 1) + 1) = dyadicLevel bStar (n + j + 1) / 2 := by
      rw [show n + (j + 1) + 1 = (n + j + 1) + 1 by omega]
      linarith only [dyadicLevel_double bStar (n + j + 1)]
    rw [h, Real.sqrt_div (dyadicLevel_positive hStar _).le, ih, pow_succ, div_eq_mul_inv, mul_assoc]

private theorem exists_dyadicCenter {bStar t : ℝ} (hbStar : 0 < bStar) (ht : 0 < t)
    (hLarge : 1 < bStar * t ^ (2 : ℕ)) :
    ∃ m : ℕ, Real.sqrt (dyadicLevel bStar (m + 1)) * t ≤ 1 ∧
      1 / 2 ≤ Real.sqrt (dyadicLevel bStar (m + 1)) * t := by
  classical
  let b (n : ℕ) := dyadicLevel bStar (n + 1)
  have hZero := ((dyadicWeights_hasSum bStar).summable.mul_right (t ^ (2 : ℕ))).tendsto_atTop_zero
  have hExists : ∃ n, b n * t ^ (2 : ℕ) ≤ 1 :=
    (hZero.eventually_lt_const zero_lt_one).exists.imp fun _ h => h.le
  let m := Nat.find hExists
  have hm : b m * t ^ (2 : ℕ) ≤ 1 := Nat.find_spec hExists
  have hPrev : 1 < dyadicLevel bStar m * t ^ (2 : ℕ) := by
    cases hIndex : m with
    | zero => simpa [hIndex, dyadicLevel] using hLarge
    | succ j =>
      have hj : j < m := by omega
      exact lt_of_not_ge (Nat.find_min hExists hj)
  have hSq : (Real.sqrt (b m) * t) ^ (2 : ℕ) = b m * t ^ (2 : ℕ) := by
    rw [mul_pow, Real.sq_sqrt (dyadicLevel_positive hbStar _).le]
  refine ⟨m, le_of_sq_le_sq (by rw [hSq, one_pow]; exact hm) zero_le_one, ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ht.le)
  rw [hSq]
  rw [← dyadicLevel_double bStar m] at hPrev
  exact (by nlinarith only [hPrev] : (1 / 2 : ℝ) ^ (2 : ℕ) ≤ b m * t ^ (2 : ℕ))

private theorem dyadicRadius_bounds {L : ℕ} (hL : 1 ≤ L) {α s η : ℝ} (hα : 0 < α)
    (hs : 0 < s) (hη : 0 < η) :
    let ℓ := max L ⌊α / (s * η)⌋₊
    L ≤ ℓ ∧ s * (ℓ : ℝ) ≤ max (s * L) (α / η) ∧
      (ℓ : ℝ)⁻¹ ≤ (2 / α) * (s * η) := by
  intro ℓ
  have hMin : L ≤ ℓ := le_max_left _ _
  refine ⟨hMin, ?_, ?_⟩
  · change s * (↑(max L ⌊α / (s * η)⌋₊) : ℝ) ≤ max (s * L) (α / η)
    rw [Nat.cast_max, mul_max_of_nonneg _ _ hs.le]
    apply max_le_max le_rfl
    calc
      _ ≤ s * (α / (s * η)) := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hs.le
      _ = α / η := by field_simp
  · have hℓOne : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hL.trans hMin
    have hFloor : (⌊α / (s * η)⌋₊ : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (le_max_right L ⌊α / (s * η)⌋₊)
    have hUpper : α / (s * η) ≤ 2 * (ℓ : ℝ) := by
      linarith only [Nat.lt_floor_add_one (α / (s * η)), hFloor, hℓOne]
    have hα' := (div_le_iff₀ (mul_pos hs hη)).mp hUpper
    apply (inv_le_iff_one_le_mul₀ (zero_lt_one.trans_le hℓOne)).mpr
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact (le_div_iff₀ hα).mpr (by linarith only [hα'])

private theorem weightedFace_le {d R : ℕ} {D : Finset (Site d)} (o : D) (x : Site d)
    (hd : 2 ≤ d) {b α η V : ℝ} {ℓ : ℕ} (hb : 0 < b) (hV : 0 ≤ V)
    (hRadius : (ℓ : ℝ)⁻¹ ≤ (2 / α) * (Real.sqrt b * η))
    (hMass : conv (φ_ℓ ℓ) (f_b R o b) x ≤ (ℓ : ℝ) ^ (-(d : ℝ)) * (b ^ (-2 : ℤ) * V)) :
    b * conv (φ_ℓ ℓ) (f_b R o b) x ≤ (2 / α) ^ d * (Real.sqrt b ^ (d - 2) * η ^ d) * V := by
  let s := Real.sqrt b
  have hs : 0 < s := Real.sqrt_pos.2 hb
  have hSq : s ^ (2 : ℕ) = b := Real.sq_sqrt hb.le
  have hP : s ^ d = s ^ (d - 2) * s ^ (2 : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hd]
  have hCancel : b * s ^ d * b ^ (-2 : ℤ) = s ^ (d - 2) := by
    rw [← hSq, hP, zpow_neg]
    field_simp [hs.ne']
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow] at hMass
  calc
    _ ≤ b * (((ℓ : ℝ)⁻¹) ^ d * (b ^ (-2 : ℤ) * V)) := mul_le_mul_of_nonneg_left hMass hb.le
    _ ≤ b * (((2 / α) * (s * η)) ^ d * (b ^ (-2 : ℤ) * V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hRadius _) (mul_nonneg (zpow_nonneg hb.le _) hV)) hb.le
    _ = (2 / α) ^ d * ((b * s ^ d * b ^ (-2 : ℤ)) * η ^ d) * V := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by rw [hCancel]

private theorem kernel_two_eq_inv_pow {d : ℕ} (hd : 2 ≤ d) (z : Site d) :
    k 2 z = ((1 + (rad z : ℝ))⁻¹) ^ (d - 2) := by
  have hExponent : (2 : ℝ) - d = -((d - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hd]; ring
  rw [k, hExponent, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

set_option maxHeartbeats 1200000 in
/-- At large distances the manuscript's radii give both the small weighted
square sum and the decay of the weighted face averages (lines 1832–1889). -/
private theorem dyadicRadii_and_faces {d R : ℕ} (mf : MeanField d R)
    {armMax c_cube C C_trunc : ℝ} (hc : 0 < c_cube) (hC : 0 < C) (hTrunc : 0 < C_trunc)
    (cut : Cutoffs d R armMax c_cube (C ^ (2 : ℕ) * C_trunc * (2 * (R : ℝ) + 2) ^ (2 : ℕ)))
    (moment : paperPropExactMoment) (radius : paperPropPrefixRadius) :
    let b (n : ℕ) := dyadicLevel cut.b_star (n + 1)
    ∃ T B : ℝ, 1 ≤ T ∧ 0 < B ∧
      ∀ (D : Finset (Site d)) (o : D) (x : Site d), T < 1 + (rad (x - o.val) : ℝ) →
      ∃ ℓ : ℕ → ℕ,
        (∀ n, 2 * R + 2 ≤ ℓ n) ∧
        (∀ n, (ℓ n : ℝ) ≤ Real.sqrt (c_cube / b n) / 2) ∧
        Summable (fun n => b n * (ℓ n : ℝ) ^ (2 : ℕ)) ∧
        C ^ (2 : ℕ) * C_trunc * (∑' n, b n * (ℓ n : ℝ) ^ (2 : ℕ)) ≤ 1 / 2 ∧
        Summable (fun n => b n * conv (φ_ℓ (ℓ n)) (f_b R o (b n)) x) ∧
        (∑' n, b n * conv (φ_ℓ (ℓ n)) (f_b R o (b n)) x) ≤ B * k 2 (x - o.val) := by
  classical
  intro b
  let L : ℕ := 2 * R + 2
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hLCast : (L : ℝ) = 2 * (R : ℝ) + 2 := by simp [L]
  let T : ℝ := max (12 * (L : ℝ)) (Real.sqrt cut.b_star)⁻¹
  have hLReal : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hT : 1 ≤ T := (by linarith only [hLReal] : (1 : ℝ) ≤ 12 * (L : ℝ)).trans (le_max_left _ _)
  let E := C ^ (2 : ℕ) * C_trunc
  have hE : 0 < E := by dsimp [E]; positivity
  let slack : ℝ := 1 / 2 - E * (cut.b_star * (L : ℝ) ^ (2 : ℕ))
  have hSlack : 0 < slack := sub_pos.mpr (by
    calc
      E * (cut.b_star * (L : ℝ) ^ (2 : ℕ)) =
          (C ^ (2 : ℕ) * C_trunc * (2 * (R : ℝ) + 2) ^ (2 : ℕ)) * cut.b_star := by
        rw [hLCast]
        dsimp only [E]
        ring
      _ < _ := cut.absorption_small)
  let g₂ (n : ℕ) : ℝ := 1 / (1 + (n : ℝ)) ^ (2 : ℕ)
  have hg₂ : Summable g₂ := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h.congr fun n => ?_
    rw [abs_of_nonneg (by positivity), Real.rpow_two]
    simp only [g₂, add_comm (1 : ℝ)]
  obtain ⟨J₂, hJ₂, hShift₂⟩ := shifted_series hg₂ (fun n => by dsimp [g₂]; positivity)
  let α := min (1 / 24 : ℝ) (min (Real.sqrt c_cube / 2) (Real.sqrt (slack / (E * J₂))))
  have hα : 0 < α := by dsimp [α]; positivity
  have hαSmall : α ≤ 1 / 24 := min_le_left _ _
  have hαCube : 4 * α ^ (2 : ℕ) ≤ c_cube := by
    have h := mul_le_mul_of_nonneg_left ((min_le_right (1 / 24 : ℝ) _).trans
      (min_le_left (Real.sqrt c_cube / 2) (Real.sqrt (slack / (E * J₂))))) (by norm_num : (0 : ℝ) ≤ 2)
    have h' : 2 * α ≤ Real.sqrt c_cube := by linarith only [h]
    have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * α) h' 2
    rw [Real.sq_sqrt hc.le] at hSq
    nlinarith only [hSq]
  have hAbsorb : E * (cut.b_star * (L : ℝ) ^ (2 : ℕ) + α ^ (2 : ℕ) * J₂) ≤ 1 / 2 := by
    have hα' : α ≤ Real.sqrt (slack / (E * J₂)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h := pow_le_pow_left₀ hα.le hα' 2
    rw [Real.sq_sqrt (by positivity)] at h
    have hδ := (le_div_iff₀ (mul_pos hE hJ₂)).mp h
    dsimp only [slack] at hδ
    nlinarith only [hδ]
  have hd : 2 ≤ d := by have := mf.dim_gt_six; omega
  let p := d - 2
  have hp : 0 < p := by dsimp [p]; have := mf.dim_gt_six; omega
  let H : ℝ := ((2 * p : ℕ) : ℝ)
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨C_H, hC_H, hTail⟩ := radius moment d R mf armMax c_cube _ cut H hH
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have hqLt : q < 1 := inv_lt_one_of_one_lt₀ (by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2))
  let qP := q ^ p
  have hqP : 0 < qP := pow_pos hq _
  let g (n : ℕ) : ℝ := (1 + (n : ℝ)) ^ d * qP ^ n
  have hg₀ (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hg : Summable g := by
    have hNorm : ‖qP‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hqP]
      exact pow_lt_one₀ hq.le hqLt hp.ne'
    have hGeom : Summable (fun n : ℕ => (n : ℝ) ^ d * qP ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one d hNorm
    have h := (summable_nat_add_iff 1).mpr hGeom
    refine (h.mul_right qP⁻¹).congr fun n => ?_
    simp [g, Nat.cast_add, pow_succ, mul_assoc, hqP.ne', add_comm]
  obtain ⟨J, hJ, hShift⟩ := shifted_series hg hg₀
  let M := (2 / α) ^ d * C_H
  have hM : 0 < M := by dsimp [M]; positivity
  let B₀ := M * (8 : ℝ) ^ (2 * p)
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hMB : M ≤ B₀ := le_mul_of_one_le_right hM.le (one_le_pow₀ (by norm_num))
  refine ⟨T, B₀ * J, hT, mul_pos hB₀ hJ, fun D o x hLarge => ?_⟩
  let ρ := 1 + (rad (x - o.val) : ℝ)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρL : 12 * (L : ℝ) ≤ ρ := (le_max_left _ _).trans (le_of_lt hLarge)
  have hρ₂ : 2 ≤ ρ := by linarith only [hρL, hLReal]
  have hρStar : 1 < cut.b_star * ρ ^ (2 : ℕ) := by
    have hInv : (Real.sqrt cut.b_star)⁻¹ < ρ := (le_max_right _ _).trans_lt hLarge
    have hOne := (inv_lt_iff_one_lt_mul₀ (Real.sqrt_pos.2 cut.ordered.1)).mp hInv
    have hSq := pow_lt_pow_left₀ hOne (by norm_num : (0 : ℝ) ≤ 1) (by decide : (2 : ℕ) ≠ 0)
    simpa only [one_pow, mul_pow, Real.sq_sqrt cut.ordered.1.le, mul_comm] using hSq
  let s (n : ℕ) := Real.sqrt (b n)
  have hb (n : ℕ) : 0 < b n := dyadicLevel_positive cut.ordered.1 (n + 1)
  have hbStar (n : ℕ) : b n ≤ cut.b_star := dyadicLevel_le cut.ordered.1.le (n + 1)
  have hs (n : ℕ) : 0 < s n := Real.sqrt_pos.2 (hb n)
  have hsSq (n : ℕ) : s n ^ (2 : ℕ) = b n := Real.sq_sqrt (hb n).le
  obtain ⟨m, hmUpper, hmLower⟩ := exists_dyadicCenter cut.ordered.1 hρ hρStar
  change s m * ρ ≤ 1 at hmUpper
  change 1 / 2 ≤ s m * ρ at hmLower
  let dist (n : ℕ) := ((n : ℤ) - m).natAbs
  let η (n : ℕ) : ℝ := 1 + (dist n : ℝ)
  have hη (n : ℕ) : 1 ≤ η n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hη₀ (n : ℕ) : 0 < η n := zero_lt_one.trans_le (hη n)
  let ℓ (n : ℕ) := max L ⌊α / (s n * η n)⌋₊
  have hRadius (n : ℕ) := dyadicRadius_bounds hL hα (hs n) (hη₀ n)
  have hSquare (n : ℕ) : b n * (ℓ n : ℝ) ^ (2 : ℕ) ≤
      max (b n * (L : ℝ) ^ (2 : ℕ)) ((α / η n) ^ (2 : ℕ)) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ s n * (ℓ n : ℝ)) (hRadius n).2.1 2
    rw [mul_pow, hsSq] at h
    rcases max_choice (s n * (L : ℝ)) (α / η n) with hMax | hMax
    · rw [hMax, mul_pow, hsSq] at h
      exact h.trans (le_max_left _ _)
    · rw [hMax] at h
      exact h.trans (le_max_right _ _)
  have hAdmissible (n : ℕ) : (ℓ n : ℝ) ≤ Real.sqrt (c_cube / b n) / 2 := by
    have hMinimum : b n * (L : ℝ) ^ (2 : ℕ) ≤ c_cube / 4 := by
      have h := mul_le_mul_of_nonneg_right (hbStar n) (sq_nonneg (L : ℝ))
      have hCube : 4 * cut.b_star * (L : ℝ) ^ (2 : ℕ) ≤ c_cube := by
        simpa only [hLCast] using cut.cube_admissible
      linarith only [h, hCube]
    have hFloor : (α / η n) ^ (2 : ℕ) ≤ c_cube / 4 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ α / η n) (div_le_self hα.le (hη n)) 2
      linarith only [h, hαCube]
    have h := (hSquare n).trans (max_le hMinimum hFloor)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (hb n)).mpr
    nlinarith only [h]
  have hRadiusTerm (n : ℕ) : b n * (ℓ n : ℝ) ^ (2 : ℕ) ≤
      b n * (L : ℝ) ^ (2 : ℕ) + α ^ (2 : ℕ) * g₂ (dist n) := by
    have h : (α / η n) ^ (2 : ℕ) = α ^ (2 : ℕ) * g₂ (dist n) := by
      rw [div_pow, div_eq_mul_one_div]
    rw [← h]
    exact (hSquare n).trans (max_le (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_left (mul_nonneg (hb n).le (sq_nonneg _))))
  obtain ⟨hSum₂, hBound₂⟩ := hShift₂ m
  have hMajorant := ((dyadicWeights_hasSum cut.b_star).mul_right ((L : ℝ) ^ (2 : ℕ))).add
    (hSum₂.hasSum.mul_left (α ^ (2 : ℕ)))
  have hWeights := hMajorant.summable.of_nonneg_of_le
    (fun n => mul_nonneg (hb n).le (sq_nonneg (ℓ n : ℝ))) hRadiusTerm
  have hFeedback : E * (∑' n, b n * (ℓ n : ℝ) ^ (2 : ℕ)) ≤ 1 / 2 := by
    have h := hWeights.tsum_le_tsum hRadiusTerm hMajorant.summable
    rw [hMajorant.tsum_eq] at h
    exact (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hBound₂ (sq_nonneg α)))) hE.le).trans hAbsorb
  let face (n : ℕ) := b n * conv (φ_ℓ (ℓ n)) (f_b R o (b n)) x
  have hFaceUsingTail (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
      (hFar : ∀ z : Site d, rad (x - z) ≤ 3 * ℓ n → r ≤ (rad (z - o.val) : ℝ)) :
      face n ≤ M * (s n ^ p * η n ^ d) * (1 + r * s n) ^ (-H) := by
    have hMass := (face_le_prefix_tail o (b n) r x (ℓ n) hFar).trans
      (mul_le_mul_of_nonneg_left (hTail D o (b n) r (hb n) (hbStar n) hr).2
        (Real.rpow_nonneg (by positivity) _))
    have h := weightedFace_le o x hd (hb n) (V := C_H * (1 + r * s n) ^ (-H))
      (by positivity) (hRadius n).2.2 hMass
    exact h.trans_eq (by dsimp only [M, p, s]; ring)
  have hFaceTerm (n : ℕ) : face n ≤ (B₀ * s m ^ p) * g (dist n) := by
    by_cases hIndex : m ≤ n
    · have hDist : m + dist n = n := by dsimp [dist]; omega
      have hRatio : s n = s m * q ^ dist n := by
        simpa only [hDist] using dyadicScale_add cut.ordered.1 m (dist n)
      calc
        _ ≤ M * (s n ^ p * η n ^ d) := by
          simpa only [zero_mul, add_zero, Real.one_rpow, mul_one] using
            hFaceUsingTail n 0 le_rfl (fun z _ => Nat.cast_nonneg (rad (z - o.val)))
        _ = (M * s m ^ p) * g (dist n) := by
          rw [hRatio, mul_pow, pow_right_comm q (dist n) p]
          dsimp only [g, qP, η]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hMB (pow_nonneg (hs m).le _)) (hg₀ _)
    · have hDist : n + dist n = m := by dsimp [dist]; omega
      have hRatio : s m = s n * q ^ dist n := by
        simpa only [hDist] using dyadicScale_add cut.ordered.1 n (dist n)
      have hMono : s m ≤ s n := by
        rw [hRatio]
        exact mul_le_of_le_one_right (hs n).le (pow_le_one₀ hq.le hqLt.le)
      have hHalf : 1 / 2 ≤ s n * ρ := hmLower.trans (mul_le_mul_of_nonneg_right hMono hρ.le)
      have hSmallRadius : (ℓ n : ℝ) ≤ ρ / 12 := by
        apply (mul_le_mul_iff_right₀ (hs n)).mp
        refine (hRadius n).2.1.trans (max_le ?_ ?_)
        · exact mul_le_mul_of_nonneg_left (by linarith only [hρL]) (hs n).le
        · have h := div_le_self hα.le (hη n)
          nlinarith only [h, hHalf, hαSmall]
      have hFar (z : Site d) (hz : rad (x - z) ≤ 3 * ℓ n) : ρ / 4 ≤ (rad (z - o.val) : ℝ) := by
        have hz' : (rad (x - z) : ℝ) ≤ 3 * (ℓ n : ℝ) := by exact_mod_cast hz
        have hρEq : ρ = 1 + (rad (x - o.val) : ℝ) := rfl
        linarith only [hz', hSmallRadius, rad_triangle x z o.val, hρEq, hρ₂]
      have hInv : (1 + ρ / 4 * s n)⁻¹ ≤ 8 * (s m / s n) := by
        apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
        calc
          _ ≤ 2 * (s m * ρ) := by linarith only [hmLower]
          _ = 8 * ((s m / s n) * s n) * (ρ / 4) := by
            rw [div_mul_cancel₀ _ (hs n).ne']
            ring
          _ = (8 * (s m / s n)) * (ρ / 4 * s n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      have hTailPower : (1 + ρ / 4 * s n) ^ (-H) ≤ (8 * (s m / s n)) ^ (2 * p) := by
        rw [Real.rpow_neg (by positivity), show H = ((2 * p : ℕ) : ℝ) from rfl,
          Real.rpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hInv _
      have hQuotient : s m / s n = q ^ dist n := by rw [hRatio, mul_comm, mul_div_cancel_right₀ _ (hs n).ne']
      have hPowRatio : (s m / s n) ^ p = qP ^ dist n := by
        rw [hQuotient, pow_right_comm q (dist n) p]
      have hsMPow : s m ^ p = s n ^ p * qP ^ dist n := by
        rw [hRatio, mul_pow, pow_right_comm q (dist n) p]
      calc
        _ ≤ M * (s n ^ p * η n ^ d) * (1 + ρ / 4 * s n) ^ (-H) :=
          hFaceUsingTail n (ρ / 4) (by positivity) hFar
        _ ≤ M * (s n ^ p * η n ^ d) * (8 * (s m / s n)) ^ (2 * p) :=
          mul_le_mul_of_nonneg_left hTailPower (by positivity)
        _ = M * (s n ^ p * η n ^ d) *
            ((8 : ℝ) ^ (2 * p) * ((s m / s n) ^ p * (s m / s n) ^ p)) := by
          rw [mul_pow, show (s m / s n) ^ (2 * p) = _ by rw [two_mul, pow_add]]
        _ = _ := by rw [hPowRatio, hsMPow]; dsimp only [B₀, g, η]; ring
  obtain ⟨hSum, hBound⟩ := hShift m
  have hFaceMajorant := hSum.hasSum.mul_left (B₀ * s m ^ p)
  have hFaceSummable : Summable face := hFaceMajorant.summable.of_nonneg_of_le
    (fun n => mul_nonneg (hb n).le (tsum_nonneg fun z => mul_nonneg measureReal_nonneg (phi_nonneg _ _)))
    hFaceTerm
  have hScale : s m ^ p ≤ k 2 (x - o.val) := by
    rw [kernel_two_eq_inv_pow hd]
    have h : s m ≤ ρ⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hρ).mpr hmUpper
    exact pow_le_pow_left₀ (hs m).le h _
  refine ⟨ℓ, fun n => (hRadius n).1, hAdmissible, hWeights, hFeedback, hFaceSummable, ?_⟩
  calc
    _ ≤ (B₀ * s m ^ p) * ∑' n, g (dist n) :=
      (hFaceSummable.tsum_le_tsum hFaceTerm hFaceMajorant.summable).trans_eq hFaceMajorant.tsum_eq
    _ ≤ (B₀ * s m ^ p) * J := mul_le_mul_of_nonneg_left hBound (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm B₀]
      exact mul_le_mul_of_nonneg_left hScale (mul_nonneg hB₀.le hJ.le)

/-- Applying the face kernel to the proposed pointwise envelope grows it by at
least a factor of four at distance at least `ℓ`. The envelope alone cannot give
a small factor for the face term. -/
private theorem faceKernel_lower_of_far {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 0 < ℓ)
    (x : Site d) (hx : ℓ ≤ rad x) : 4 * k 2 x ≤ conv (φ_ℓ ℓ) (k 2) x := by
  let exponent : ℝ := 2 - (d : ℝ)
  let scale : ℝ := (ℓ : ℝ) ^ (-(d : ℝ))
  have hScale : 0 ≤ scale := Real.rpow_nonneg (by positivity) _
  have hSub : finiteBox (0 : Site d) ℓ ⊆ finiteBox 0 (3 * ℓ) := by
    intro z hz
    have hzRad : rad (z - 0) ≤ ℓ := (mem_finiteBox _ _ _).mp hz
    apply (mem_finiteBox _ _ _).mpr
    change rad (z - 0) ≤ 3 * ℓ
    exact hzRad.trans (by omega)
  have hLower (z : Site d) (hz : z ∈ finiteBox 0 ℓ) :
      (2 : ℝ) ^ exponent * k 2 x ≤ k 2 (x - z) := by
    have hzRad : rad z ≤ ℓ := by
      have hRadius : rad (z - 0) ≤ ℓ := (mem_finiteBox _ _ _).mp hz
      simpa only [sub_zero] using hRadius
    have hTriangle := norm_sub_le x z
    simp only [← WP2.ModelChecks.rad_eq_norm] at hTriangle
    have hBase : 1 + (rad (x - z) : ℝ) ≤ 2 * (1 + (rad x : ℝ)) := by
      have hzNear : (rad z : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast hzRad.trans hx
      linarith only [hTriangle, hzNear]
    have hExponent : exponent ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hd)
    calc
      _ = (2 * (1 + (rad x : ℝ))) ^ exponent := by
        symm
        apply Real.mul_rpow <;> positivity
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hBase hExponent
  have hCancel : (2 * (ℓ : ℝ)) ^ d * ((2 : ℝ) ^ exponent * scale) = 4 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast]
    dsimp only [exponent, scale]
    calc
      _ = ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (2 - (d : ℝ))) *
          ((ℓ : ℝ) ^ (d : ℝ) * (ℓ : ℝ) ^ (-(d : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add (Nat.cast_pos.mpr hℓ),
          show (d : ℝ) + (2 - (d : ℝ)) = 2 by ring, add_neg_cancel]
        norm_num [Real.rpow_two]
  have hSize : (2 * (ℓ : ℝ)) ^ d ≤ ((finiteBox (0 : Site d) ℓ).card : ℝ) := by
    have hSide : 2 * (ℓ : ℝ) ≤ ((2 * ℓ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    rw [card_finiteBox, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hSide _
  rw [conv_eq_sum_of_support (φ_ℓ ℓ) (k 2) (box_indicator_support (r := 3 * ℓ) (fun _ => scale))]
  calc
    4 * k 2 x = (2 * (ℓ : ℝ)) ^ d * ((2 : ℝ) ^ exponent * k 2 x * scale) := by
      rw [← hCancel]
      ring
    _ ≤ ((finiteBox (0 : Site d) ℓ).card : ℝ) * ((2 : ℝ) ^ exponent * k 2 x * scale) :=
      mul_le_mul_of_nonneg_right hSize (mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (by positivity) _)) hScale)
    _ = ∑ _z ∈ finiteBox (0 : Site d) ℓ, (2 : ℝ) ^ exponent * k 2 x * scale := by
      simp [nsmul_eq_mul]
    _ ≤ ∑ z ∈ finiteBox (0 : Site d) ℓ, k 2 (x - z) * φ_ℓ ℓ z := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [φ_ℓ, Set.indicator_of_mem ((mem_finiteBox _ _ _).mp (hSub hz))]
      exact mul_le_mul_of_nonneg_right (hLower z hz) hScale
    _ ≤ ∑ z ∈ finiteBox (0 : Site d) (3 * ℓ), k 2 (x - z) * φ_ℓ ℓ z :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun z _ _ =>
        mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Set.indicator_nonneg (fun _ _ => hScale) z)

/-- The weighted dyadic density bound of result 26. -/
theorem dyadicDensity_of_exploration_and_radius :
    paperLemExploration → paperPropExactMoment → paperLemDyadicDensity := by
  classical
  intro _ moment radius d R mf c_cube hc _ C hC exploration C_trunc hTrunc truncated armMax cut
  obtain ⟨S, hS, hSource⟩ := fixedLevelArrival_convolution_le mf cut moment radius
  obtain ⟨T, B, hT, hB, hRadii⟩ := dyadicRadii_and_faces mf hc hC hTrunc cut moment radius
  have hStar := cut.ordered.1
  have hTPos := zero_lt_one.trans_le hT
  have hd : 2 ≤ d := by have := mf.dim_gt_six; omega
  let near := cut.b_star * T ^ (d - 2)
  have hNear : 0 < near := by dsimp [near]; positivity
  let bound := near + C * cut.b_star * (1 + S) + C * B
  have hSourceConst : 0 ≤ C * cut.b_star * (1 + S) := by positivity
  have hFaceConst : 0 ≤ C * B := by positivity
  have hBound : 0 < bound := by dsimp [bound]; linarith only [hNear, hSourceConst, hFaceConst]
  refine ⟨2 * bound, by positivity, fun D o => ?_⟩
  have hD : D.Nonempty := ⟨o.val, o.property⟩
  let ratio (x : Site d) := F_D R o cut.b_star x / k 2 (x - o.val)
  let A := D.sup' hD ratio
  have hA : 0 ≤ A := (div_nonneg (tsum_nonneg fun n =>
    mul_nonneg (dyadicLevel_positive hStar (n + 1)).le measureReal_nonneg)
    (kernel_two_pos (o.val - o.val)).le).trans (Finset.le_sup' ratio o.property)
  have hEnvelope (x : Site d) : F_D R o cut.b_star x ≤ A * k 2 (x - o.val) := by
    by_cases hx : x ∈ D
    · exact (div_le_iff₀ (kernel_two_pos _)).mp (Finset.le_sup' ratio hx)
    · simp only [F_D, prefix_off_domain o _ hx, mul_zero, tsum_zero]
      exact mul_nonneg hA (kernel_two_pos _).le
  have hImproved (x : Site d) : F_D R o cut.b_star x ≤ (bound + A / 2) * k 2 (x - o.val) := by
    by_cases hx : T < 1 + (rad (x - o.val) : ℝ)
    · obtain ⟨ℓ, hℓ, hAdmissible, hWeights, hSmall, hFaces, hFaceBound⟩ := hRadii D o x hx
      have h := dyadicDensity_arrival_absorption cut hC.le exploration truncated o hA hEnvelope x
        ℓ hℓ hAdmissible (fun n => truncatedSource_le o _ S x (ℓ n) (hSource D o x))
        hWeights hSmall hFaces
      refine (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFaceBound hC.le))).trans ?_
      calc
        _ = (C * cut.b_star * (1 + S) + C * B + A / 2) * k 2 (x - o.val) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [bound]; linarith only [hNear]) (kernel_two_pos _).le
    · have hNearKernel : T⁻¹ ^ (d - 2) ≤ k 2 (x - o.val) := by
        rw [kernel_two_eq_inv_pow hd]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hTPos.le) (inv_anti₀ (by positivity) (le_of_not_gt hx)) _
      calc
        _ ≤ cut.b_star := density_le_cutoff o hStar x
        _ = near * T⁻¹ ^ (d - 2) := by
          dsimp only [near]
          rw [inv_pow, mul_assoc cut.b_star, mul_inv_cancel₀ (pow_ne_zero _ hTPos.ne'), mul_one]
        _ ≤ near * k 2 (x - o.val) := mul_le_mul_of_nonneg_left hNearKernel hNear.le
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by dsimp [bound]; linarith only [hA, hSourceConst, hFaceConst]) (kernel_two_pos _).le
  have hAUpper : A ≤ bound + A / 2 := Finset.sup'_le hD ratio fun x _ =>
    (div_le_iff₀ (kernel_two_pos _)).2 (hImproved x)
  exact fun x => (hEnvelope x).trans (mul_le_mul_of_nonneg_right (by linarith only [hAUpper])
    (kernel_two_pos _).le)

end MSF.Highdim
