import MSF10.InvasionArm
import MSF10.InvasionCover

/-! Weighted density in the invasion prefix and the resulting entrance moments. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set OneSided
open WP2 (Site)
open WP2.FaceMass (finiteBox mem_finiteBox card_finiteBox)
open scoped Classical ENNReal

open private measurable_restrictedIntrinsicBall from MSF10.InvasionIntrinsic
open private measurable_invasion_cluster measurable_intrinsicBall invasion_prefix_minimizer invasion_cutoff_small
  from MSF10.Invasion
open private prefix_eq_visited wp2_adj_iff source_pc_pos from MSF10.FiniteSource
open private tau_nonneg from MSF10.Subcritical
open private rad_triangle rad_le_of_spreadAdj from MSF.Highdim.ProofDyadicDensity
open private words consWord representative from MSF.Highdim.ProofTargetDensity

local notation "μ" => WP2.law dd
local instance : IsProbabilityMeasure μ := by unfold WP2.law; infer_instance

private theorem prefix_subset_box (ω : WP2.Wgt dd) (n : ℕ) :
    prefixSites ω n ⊆ finiteBox 0 n := by
  have hVisited (j : ℕ) : WP2.visited ω univ 0 j ⊆ WP2.box 0 j := by
    induction j with
    | zero => simp [WP2.visited, WP2.box, WP2.rad]
    | succ j ih =>
      let e := WP2.primEdge ω univ 0 j
      obtain ⟨hu, _, hAdj, _⟩ := invasion_prefix_minimizer ω j
      intro z hz
      change z ∈ insert e.2 (WP2.visited ω univ 0 j) at hz
      change WP2.rad (z - 0) ≤ j + 1
      rcases mem_insert_iff.mp hz with rfl | hz
      · have h₁ : WP2.rad (e.2 - e.1) ≤ 1 :=
          rad_le_of_spreadAdj ((wp2_adj_iff _ _).mp (Or.symm hAdj))
        have h₂ : WP2.rad (e.1 - 0) ≤ j := ih hu
        have h₃ : WP2.rad (e.2 - 0) ≤ WP2.rad (e.2 - e.1) + WP2.rad (e.1 - 0) := by
          exact_mod_cast rad_triangle e.2 e.1 0
        exact h₃.trans (by omega)
      · exact (ih hz).trans (Nat.le_succ j)
  cases n with
  | zero => simp [prefixSites]
  | succ n =>
    intro x hx
    have hx' : x ∈ (prefixSites ω (n + 1) : Set (Site dd)) := hx
    rw [prefix_eq_visited] at hx'
    exact (mem_finiteBox ..).mpr ((hVisited n hx').trans (Nat.le_succ n))

private theorem measurable_infiniteClusterSites (p : ℝ) (o : Site dd) :
    MeasurableSet {ω | o ∈ infiniteClusterSites ω p} := by
  have hEq : {ω | o ∈ infiniteClusterSites ω p} =
      ⋂ F : Finset (Site dd), ⋃ x : Site dd, {ω | x ∉ F ∧ x ∈ WP2.cluster ω p univ o} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro h F
      obtain ⟨x, hx, hxF⟩ := Set.not_subset.mp (fun hSub => h (F.finite_toSet.subset hSub))
      exact ⟨x, hxF, hx⟩
    · intro h hFin
      obtain ⟨x, hxF, hx⟩ := h hFin.toFinset
      exact hxF (hFin.mem_toFinset.mpr hx)
  rw [hEq]
  exact MeasurableSet.iInter fun F => MeasurableSet.iUnion fun x =>
    (MeasurableSet.const _).inter (measurable_invasion_cluster p o x)

private def boxInfiniteSites (B : Finset (Site dd)) (p : ℝ) (ω : WP2.Wgt dd) : Finset (Site dd) :=
  B.filter (· ∈ infiniteClusterSites ω p)

private theorem measurable_representatives (B : Finset (Site dd)) (p : ℝ) (r : ℕ) (os : List (Site dd)) :
    MeasurableSet {ω | representative (fun x y => y ∈ restrictedIntrinsicBall univ ω p r x)
      (boxInfiniteSites B p ω) os} := by
  have hMem (x : Site dd) : MeasurableSet {ω | x ∈ boxInfiniteSites B p ω} := by
    simp only [boxInfiniteSites, Finset.mem_filter]
    exact (MeasurableSet.const _).inter (measurable_infiniteClusterSites p x)
  induction os with
  | nil => simp [representative]
  | cons o os ih =>
    have hFar : MeasurableSet {ω | ∀ b ∈ os, b ∉ restrictedIntrinsicBall univ ω p r o} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
        (measurable_restrictedIntrinsicBall univ p r o b).compl
    have hEq : {ω | representative (fun x y => y ∈ restrictedIntrinsicBall univ ω p r x)
        (boxInfiniteSites B p ω) (o :: os)} =
        ({ω | o ∈ boxInfiniteSites B p ω} ∩
          {ω | ∀ b ∈ os, b ∉ restrictedIntrinsicBall univ ω p r o}) ∩
          {ω | representative (fun x y => y ∈ restrictedIntrinsicBall univ ω p r x)
            (boxInfiniteSites B p ω) os} := by
      ext ω
      simp only [representative, List.forall_mem_cons, List.pairwise_cons, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hEq]
    exact ((hMem _).inter hFar).inter ih

private theorem mem_words_length {B : Finset (Site dd)} {j : ℕ} {os : List (Site dd)}
    (h : os ∈ words B j) : os.length = j := by
  induction j generalizing os with
  | zero => simpa [words] using h
  | succ j ih =>
    obtain ⟨⟨o, os⟩, hPair, rfl⟩ := Finset.mem_map.mp h
    exact congrArg Nat.succ (ih (Finset.mem_product.mp hPair).2)

private def truncatedWeight (v : ℝ) (B : Finset (Site dd)) (y z : Site dd) : ℝ :=
  if z ∈ B ∧ v < tau pc (y - z) then tau pc (y - z) else 0

private theorem truncatedWeight_bounds (v : ℝ) (B : Finset (Site dd)) (y z : Site dd) :
    0 ≤ truncatedWeight v B y z ∧ truncatedWeight v B y z ≤ tau pc (y - z) := by
  unfold truncatedWeight
  split <;> simp [tau_nonneg]

/-- At a positive cutoff only finitely many offsets can contribute. -/
private theorem finite_cutoff {q v : ℝ} (hq : CriticalSummability q) (hv : 0 < v) :
    {z : Site dd | v < tau pc z}.Finite := by
  have hq₀ := zero_lt_one.trans hq.1
  have hTail : ∀ᶠ z : Site dd in cofinite, tau pc z ^ q < v ^ q :=
    hq.2.2.tendsto_cofinite_zero.eventually_lt_const (Real.rpow_pos_of_pos hv q)
  have hCompl : {z : Site dd | ¬ tau pc z ^ q < v ^ q}.Finite := hTail
  exact hCompl.subset fun z hz => not_lt_of_ge (Real.rpow_le_rpow hv.le (le_of_lt hz) hq₀.le)

private theorem cutoff_card_mul {q v : ℝ} (hq : CriticalSummability q) (hv : 0 < v) :
    (((finite_cutoff hq hv).toFinset.card : ℕ) : ℝ) * v ^ q ≤ ∑' z, tau pc z ^ q := by
  let F := (finite_cutoff hq hv).toFinset
  calc
    _ = ∑ _z ∈ F, v ^ q := by simp [F, nsmul_eq_mul]
    _ ≤ ∑ z ∈ F, tau pc z ^ q := by
      refine Finset.sum_le_sum fun z hz => Real.rpow_le_rpow hv.le ?_ (by linarith only [hq.1])
      exact le_of_lt (show v < tau pc z from (finite_cutoff hq hv).mem_toFinset.mp hz)
    _ ≤ _ := hq.2.2.sum_le_tsum F (fun z _ => Real.rpow_nonneg (tau_nonneg pc z) _)

private theorem occupation_tail {p C : ℝ} {w : Site dd → ℝ} {R : ℕ} {o : Site dd} {j : ℕ}
    (hC : 0 < C) (hj : 0 < j)
    (hm : (∫⁻ ω, occupation w (intrinsicBall ω p R o) ^ j ∂μ) ≤
      ENNReal.ofReal (C ^ j * j.factorial)) :
    WP2.prob {ω | ENNReal.ofReal (Real.exp 1 * (C * j)) < occupation w (intrinsicBall ω p R o)} ≤
      Real.exp (-(j : ℝ)) := by
  let f (ω : WP2.Wgt dd) := occupation w (intrinsicBall ω p R o)
  let a := Real.exp 1 * (C * j)
  have ha : 0 < a := mul_pos (Real.exp_pos _) (mul_pos hC (Nat.cast_pos.mpr hj))
  have hf : Measurable f := by
    unfold f occupation
    exact Measurable.tsum fun x => measurable_const.indicator (measurable_intrinsicBall p o x R)
  have hF : MeasurableSet {ω | ENNReal.ofReal a < f ω} := measurableSet_lt measurable_const hf
  have hMarkov : ENNReal.ofReal a ^ j * μ {ω | ENNReal.ofReal a < f ω} ≤
      ENNReal.ofReal (C ^ j * j.factorial) := calc
    _ = ∫⁻ ω, {ω | ENNReal.ofReal a < f ω}.indicator (fun _ => ENNReal.ofReal a ^ j) ω ∂μ := by
      rw [lintegral_indicator_const hF]
    _ ≤ ∫⁻ ω, f ω ^ j ∂μ := by
      apply lintegral_mono
      intro ω
      by_cases h : ENNReal.ofReal a < f ω
      · rw [indicator_of_mem (show ω ∈ {ω | ENNReal.ofReal a < f ω} from h)]
        exact pow_le_pow_left' h.le _
      · rw [indicator_of_notMem (show ω ∉ {ω | ENNReal.ofReal a < f ω} from h)]
        exact zero_le
    _ ≤ _ := hm
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (by positivity)] at hReal
  change a ^ j * WP2.prob {ω | ENNReal.ofReal a < f ω} ≤ C ^ j * j.factorial at hReal
  calc
    _ ≤ (C ^ j * j.factorial) / a ^ j := (le_div_iff₀ (pow_pos ha _)).mpr (by rwa [mul_comm])
    _ ≤ (C * j) ^ j / a ^ j := by
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha.le _)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast j.factorial_le_pow) (pow_nonneg hC.le _)
    _ = _ := by
      rw [← div_pow, show (C * j) / a = (Real.exp 1)⁻¹ by
        dsimp only [a]; field_simp [Real.exp_pos _, hC.ne', (Nat.cast_pos.mpr hj : (0 : ℝ) < j).ne'],
        ← Real.exp_neg, ← Real.exp_nat_mul]
      simp

private theorem sum_weight_le_occupation {U : Finset (Site dd)} {V : Set (Site dd)} {w : Site dd → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hUV : (U : Set (Site dd)) ⊆ V) :
    ENNReal.ofReal (∑ x ∈ U, w x) ≤ occupation w V := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), occupation]
  calc
    _ = ∑ x ∈ U, if x ∈ V then ENNReal.ofReal (w x) else 0 := by
      exact Finset.sum_congr rfl fun x hx => (ite_eq_left (hUV hx)).symm
    _ ≤ _ := ENNReal.sum_le_tsum _

private theorem weight_density_at_centre {h v C A : ℝ} (hh : 0 < h) (hC : 0 < C) (hA : 0 < A)
    (B : Finset (Site dd)) (y : Site dd) {j : ℕ} (hj : 0 < j)
    (hSep : ∀ os : List (Site dd),
      μ {ω | (∀ o ∈ os, (WP2.cluster ω (pc + h) univ o).Infinite) ∧
        os.Pairwise (fun a b => b ∉ restrictedIntrinsicBall univ ω (pc + h) (2 * ⌊h⁻¹⌋₊ + 2) a)} ≤
          ENNReal.ofReal (A * h) ^ os.length)
    (hOcc : ∀ o : Site dd,
      (∫⁻ ω, occupation (truncatedWeight v B y) (intrinsicBall ω (pc + h) (2 * ⌊h⁻¹⌋₊ + 2) o) ^ j ∂μ) ≤
        ENNReal.ofReal (C ^ j * j.factorial)) :
    WP2.prob {ω | (j : ℝ) * (Real.exp 1 * (C * j)) + Real.exp 1 * (A * h * ∑ z ∈ B, truncatedWeight v B y z) <
      ∑ z ∈ boxInfiniteSites B (pc + h) ω, truncatedWeight v B y z} ≤
      ((B.card : ℝ) + 1) * Real.exp (-(j : ℝ)) := by
  let w := truncatedWeight v B y
  let S := boxInfiniteSites B (pc + h)
  let R := 2 * ⌊h⁻¹⌋₊ + 2
  let M := Real.exp 1 * (C * j)
  let bad (o : Site dd) := {ω | ENNReal.ofReal M < occupation w (intrinsicBall ω (pc + h) R o)}
  let G := (⋃ o ∈ B, bad o)ᶜ
  let E := {ω | (j : ℝ) * M + Real.exp 1 * (A * h * ∑ z ∈ B, w z) < ∑ z ∈ S ω, w z}
  have hw (z : Site dd) : 0 ≤ w z := (truncatedWeight_bounds v B y z).1
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hb : 0 < A * h := mul_pos hA hh
  have hS (ω : WP2.Wgt dd) : S ω ⊆ B := Finset.filter_subset _ _
  have hGood : (μ).real {ω | ω ∈ G ∧ ω ∈ E} ≤ Real.exp (-(j : ℝ)) := by
    by_cases hTotal : 0 < ∑ z ∈ B, w z
    · exact invasion_weighted_representative_tail μ B w hw S
        (fun ω o x => x ∈ restrictedIntrinsicBall univ ω (pc + h) R o) G hM hb hTotal
        (fun ω _ => hS ω) (fun ω hω o ho => by
          have hω' : occupation w (intrinsicBall ω (pc + h) R o) ≤ ENNReal.ofReal M :=
            le_of_not_gt (fun h => hω (mem_iUnion₂.mpr ⟨o, hS ω ho, h⟩))
          refine (ENNReal.ofReal_le_ofReal_iff hM).mp ((sum_weight_le_occupation hw ?_).trans hω')
          exact fun x hx => (Finset.mem_filter.mp hx).2)
        j (fun os _ => measurable_representatives B (pc + h) R os) (fun os hos => by
          have hsub : {ω | representative (fun x y => y ∈ restrictedIntrinsicBall univ ω (pc + h) R x)
              (S ω) os} ⊆ {ω | (∀ o ∈ os, (WP2.cluster ω (pc + h) univ o).Infinite) ∧
                os.Pairwise (fun a b => b ∉ restrictedIntrinsicBall univ ω (pc + h) R a)} :=
            fun _ h => ⟨fun o ho => (Finset.mem_filter.mp (h.1 o ho)).2, h.2⟩
          have hLe := (measure_mono hsub).trans (hSep os)
          rw [mem_words_length hos, ← ENNReal.ofReal_pow hb.le] at hLe
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq
            (ENNReal.toReal_ofReal (pow_nonneg hb.le _)))
    · have hEmpty : {ω | ω ∈ G ∧ ω ∈ E} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (hS ω) (fun z _ _ => hw z)
        exact (not_lt_of_ge (show ∑ z ∈ S ω, w z ≤ (j : ℝ) * M + Real.exp 1 * (A * h * ∑ z ∈ B, w z) from
          (hsum.trans (le_of_not_gt hTotal)).trans (add_nonneg
            (mul_nonneg (Nat.cast_nonneg _) hM)
            (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hb.le (Finset.sum_nonneg fun z _ => hw z)))))) hω.2
      rw [hEmpty, measureReal_empty]
      exact Real.exp_nonneg _
  have hBad : (μ).real (⋃ o ∈ B, bad o) ≤ (B.card : ℝ) * Real.exp (-(j : ℝ)) := calc
    _ ≤ ∑ o ∈ B, (μ).real (bad o) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _o ∈ B, Real.exp (-(j : ℝ)) :=
      Finset.sum_le_sum fun o _ => occupation_tail hC hj (hOcc o)
    _ = _ := by simp [nsmul_eq_mul]
  have hSub : E ⊆ (⋃ o ∈ B, bad o) ∪ {ω | ω ∈ G ∧ ω ∈ E} := by
    intro ω hω
    by_cases h : ω ∈ ⋃ o ∈ B, bad o
    · exact Or.inl h
    · exact Or.inr ⟨h, hω⟩
  change (μ).real E ≤ _
  refine (measureReal_mono hSub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [add_mul, one_mul]
  exact add_le_add hBad hGood

set_option maxHeartbeats 600000 in
/-- [PROVED] The weighted occupation of the infinite-cluster sites of an invasion
prefix, truncated as in Dec6, has a uniform logarithmic-squared bound outside a
set of polynomially small probability of any order. -/
theorem invasion_prefix_density (arm : HutchcroftIntrinsicArmInput) {q : ℝ}
    (hq : CriticalSummability q) : InvasionPrefixDensity q := by
  obtain ⟨A, hA, hSep⟩ := invasion_separated_representatives_linear arm hq
  intro h₀ hh₀ hpc H hH
  have hh₁ : h₀ ≤ 1 := by linarith only [hpc, source_pc_pos]
  obtain ⟨C, hC, hOcc⟩ := invasion_occupation_of_critical hh₁ hpc (invasion_critical_occupation hq)
  let T := ∑' z, tau pc z ^ q
  have hT : 0 ≤ T := tsum_nonneg fun z => Real.rpow_nonneg (tau_nonneg pc z) _
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let K := H + 22 + L⁻¹
  have hK : 0 < K := by dsimp only [K]; positivity
  let D := Real.exp 1 * (C * K ^ 2 + A * T / L ^ 2)
  let cB : ℝ := 3 ^ dd
  let P := (1 + T / h₀) * cB * (cB + 1)
  have hcB : 0 < cB := by dsimp only [cB]; positivity
  have hPos : 0 < D := by dsimp only [D]; positivity
  refine ⟨P, D, by dsimp only [P]; positivity, hPos, fun n hn => ?_⟩
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  let h := h₀ * (n : ℝ) ^ (-1 / 3 : ℝ)
  have hh : h ∈ Ioc 0 h₀ := ⟨by dsimp only [h]; positivity,
    mul_le_of_le_one_right hh₀.le (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num))⟩
  let B := finiteBox (0 : Site dd) n
  let v := (h / n) ^ (1 / q)
  have hv : 0 < v := Real.rpow_pos_of_pos (div_pos hh.1 hn₀) _
  have hvq : v ^ q = h / n := by
    dsimp only [v]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith only [hq.1]), Real.rpow_one]
  have hWeight (y : Site dd) : h * ∑ z ∈ B, truncatedWeight v B y z ≤ T := by
    have hSum : (∑ z ∈ B, truncatedWeight v B y z) ≤ v ^ (1 - q) * T := by
      refine le_trans (Finset.sum_congr rfl fun z hz => ?_).le (invasion_truncated_weight_mass hq hv B y)
      simp only [truncatedWeight, hz, true_and]
    calc
      _ ≤ h * (v ^ (1 - q) * T) := mul_le_mul_of_nonneg_left hSum hh.1.le
      _ = ((n : ℝ) * v) * T := by
        have hScale : h = (n : ℝ) * v ^ q := by rw [hvq, mul_div_cancel₀ _ hn₀.ne']
        rw [hScale, mul_assoc (n : ℝ), ← mul_assoc (v ^ q), ← Real.rpow_add hv,
          show q + (1 - q) = 1 by ring, Real.rpow_one, mul_assoc]
      _ ≤ T := mul_le_of_le_one_left hT (invasion_cutoff_small hq hh₀ hh₁ hn)
  let Lₙ := Real.log (2 * n)
  have hLog : L ≤ Lₙ := Real.log_le_log (by norm_num) (by linarith only [hn₁])
  have hLog₀ := hL.trans_le hLog
  let j := ⌈(H + 22) * Lₙ⌉₊
  have hJ : (H + 22) * Lₙ ≤ (j : ℝ) := Nat.le_ceil _
  have hj : 0 < j := Nat.cast_pos.mp ((mul_pos (by positivity) hLog₀).trans_le hJ)
  have hJ' : (j : ℝ) ≤ K * Lₙ := by
    refine (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hLog₀.le)).le.trans ?_
    have hOne : 1 ≤ L⁻¹ * Lₙ := by rwa [inv_mul_eq_div, le_div_iff₀ hL, one_mul]
    dsimp only [K]
    linarith only [hOne]
  have hThreshold (y : Site dd) :
      (j : ℝ) * (Real.exp 1 * (C * j)) + Real.exp 1 * (A * h * ∑ z ∈ B, truncatedWeight v B y z) ≤
        D * Lₙ ^ 2 := by
    have hjSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j) hJ' 2
    have hLogSq := pow_le_pow_left₀ hL.le hLog 2
    have hRatio : 1 ≤ Lₙ ^ 2 / L ^ 2 := (one_le_div (pow_pos hL _)).mpr hLogSq
    calc
      _ = Real.exp 1 * (C * (j : ℝ) ^ 2 + A * (h * ∑ z ∈ B, truncatedWeight v B y z)) := by ring
      _ ≤ Real.exp 1 * (C * (K * Lₙ) ^ 2 + A * T) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hjSq hC.le)
          (mul_le_mul_of_nonneg_left (hWeight y) hA.le)) (Real.exp_nonneg _)
      _ ≤ Real.exp 1 * (C * (K * Lₙ) ^ 2 + (A * T) * (Lₙ ^ 2 / L ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (le_mul_of_one_le_right (mul_nonneg hA.le hT) hRatio)) (Real.exp_nonneg _)
      _ = _ := by dsimp only [D]; ring
  let F := (finite_cutoff hq hv).toFinset
  let centres := (B ×ˢ F).image (fun z : Site dd × Site dd => z.1 + z.2)
  have hCentre (y : Site dd) (hy : y ∉ centres) (z : Site dd) : truncatedWeight v B y z = 0 := by
    unfold truncatedWeight
    refine ite_eq_right (fun ⟨hz, hCut⟩ => hy ?_)
    exact Finset.mem_image.mpr ⟨(z, y - z),
      Finset.mem_product.mpr ⟨hz, (finite_cutoff hq hv).mem_toFinset.mpr hCut⟩, by
        change z + (y - z) = y
        rw [add_comm, sub_add_cancel]⟩
  have hB : (B.card : ℝ) ≤ cB * (n : ℝ) ^ dd := by
    rw [show (B.card : ℝ) = (2 * (n : ℝ) + 1) ^ dd by
      dsimp only [B]; rw [card_finiteBox]; push_cast; rfl]
    rw [← mul_pow]
    gcongr
    linarith only [hn₁]
  have hF : (F.card : ℝ) ≤ (T / h₀) * (n : ℝ) ^ 2 := by
    have hCard := cutoff_card_mul hq hv
    change (F.card : ℝ) * v ^ q ≤ T at hCard
    have hLevel : v ^ q = h₀ * (n : ℝ) ^ (-4 / 3 : ℝ) := by
      rw [hvq, show h = h₀ * (n : ℝ) ^ (-1 / 3 : ℝ) from rfl, mul_div_assoc]
      have hEq := Real.rpow_sub hn₀ (-1 / 3) 1
      rw [Real.rpow_one, show (-1 / 3 : ℝ) - 1 = -4 / 3 by norm_num] at hEq
      rw [hEq]
    rw [hLevel] at hCard
    have hIntermediate : (F.card : ℝ) ≤ (T / h₀) * (n : ℝ) ^ (4 / 3 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hh₀]
      have h'' := mul_le_mul_of_nonneg_right hCard (Real.rpow_nonneg hn₀.le (4 / 3 : ℝ))
      rw [mul_assoc (F.card : ℝ), mul_assoc h₀, ← Real.rpow_add hn₀,
        show (-4 / 3 : ℝ) + 4 / 3 = 0 by norm_num, Real.rpow_zero, mul_one] at h''
      exact h''
    exact hIntermediate.trans (mul_le_mul_of_nonneg_left
      (by rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hn₁; norm_num)
      (div_nonneg hT hh₀.le))
  have hCount : (centres.card : ℝ) * ((B.card : ℝ) + 1) ≤ P * (n : ℝ) ^ (22 : ℕ) := by
    have hCentres : (centres.card : ℝ) ≤ (B.card : ℝ) * F.card := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_product B F) :
        centres.card ≤ B.card * F.card)
    have hB' : (B.card : ℝ) + 1 ≤ (cB + 1) * (n : ℝ) ^ dd := by
      rw [add_mul, one_mul]
      exact add_le_add hB (one_le_pow₀ hn₁)
    have hc : T / h₀ ≤ 1 + T / h₀ := le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ ((cB * (n : ℝ) ^ dd) * ((1 + T / h₀) * (n : ℝ) ^ 2)) * ((cB + 1) * (n : ℝ) ^ dd) := by
        refine mul_le_mul ?_ hB' (by positivity) (by positivity)
        exact hCentres.trans (mul_le_mul hB
          (hF.trans (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity) (by positivity))
      _ = _ := by dsimp only [P, dd]; ring
  let E (y : Site dd) := {ω | D * Lₙ ^ 2 < ∑ z ∈ boxInfiniteSites B (pc + h) ω, truncatedWeight v B y z}
  have hTail (y : Site dd) : (μ).real (E y) ≤ ((B.card : ℝ) + 1) * Real.exp (-(j : ℝ)) := by
    have hCover : E y ⊆ {ω | (j : ℝ) * (Real.exp 1 * (C * j)) +
        Real.exp 1 * (A * h * ∑ z ∈ B, truncatedWeight v B y z) <
        ∑ z ∈ boxInfiniteSites B (pc + h) ω, truncatedWeight v B y z} :=
      fun ω hω => (hThreshold y).trans_lt hω
    refine (measureReal_mono hCover (measure_ne_top μ _)).trans ?_
    exact weight_density_at_centre hh.1 hC hA B y hj (hSep hh.1 (hh.2.trans hh₁)
      ((show pc + h ≤ pc + h₀ by gcongr; exact hh.2).trans hpc)) (fun o => (hOcc o y (truncatedWeight v B y) j
        (truncatedWeight_bounds v B y)).2 h hh)
  have hSub : {ω | ∃ y, D * Lₙ ^ 2 < truncatedPrefixPotential q h n ω y} ⊆ ⋃ y ∈ centres, E y := by
    rintro ω ⟨y, hy⟩
    let U := (prefixSites ω n).filter (· ∈ infiniteClusterSites ω (pc + h))
    have hUB : U ⊆ boxInfiniteSites B (pc + h) ω := by
      intro z hz
      obtain ⟨hzP, hzI⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨prefix_subset_box ω n hzP, hzI⟩
    have hPot : truncatedPrefixPotential q h n ω y ≤
        ∑ z ∈ boxInfiniteSites B (pc + h) ω, truncatedWeight v B y z := by
      calc
        _ = ∑ z ∈ U, truncatedWeight v B y z := by
          refine Finset.sum_congr rfl fun z hz => ?_
          simp only [truncatedWeight, and_iff_right ((Finset.mem_filter.mp (hUB hz)).1)]
          rfl
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUB fun z _ _ => (truncatedWeight_bounds v B y z).1
    have hyE : ω ∈ E y := hy.trans_le hPot
    have hyC : y ∈ centres := by
      by_contra hc
      have : D * Lₙ ^ 2 < 0 := by simpa only [E, hCentre y hc, Finset.sum_const_zero, mem_ofPred_eq] using hyE
      exact this.not_ge (mul_nonneg hPos.le (sq_nonneg _))
    exact mem_iUnion₂.mpr ⟨y, hyC, hyE⟩
  have hExp : Real.exp (-(j : ℝ)) ≤ (n : ℝ) ^ (-H - 22) := by
    rw [Real.rpow_def_of_pos hn₀]
    apply Real.exp_le_exp.mpr
    have hLogn : Real.log (n : ℝ) ≤ Lₙ := Real.log_le_log hn₀ (by linarith only [hn₁])
    have hMul := mul_le_mul_of_nonneg_left hLogn (show 0 ≤ H + 22 by positivity)
    nlinarith only [hJ, hMul]
  calc
    _ ≤ (μ).real (⋃ y ∈ centres, E y) := measureReal_mono hSub (measure_ne_top μ _)
    _ ≤ ∑ y ∈ centres, (μ).real (E y) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ centres, ((B.card : ℝ) + 1) * Real.exp (-(j : ℝ)) := Finset.sum_le_sum fun y _ => hTail y
    _ = ((centres.card : ℝ) * ((B.card : ℝ) + 1)) * Real.exp (-(j : ℝ)) := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ (P * (n : ℝ) ^ (22 : ℕ)) * (n : ℝ) ^ (-H - 22) :=
      mul_le_mul hCount hExp (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hn₀]; norm_num

/-- [PROVED] The invasion prefix has capacity at least a constant times
its length divided by the squared logarithm, with polynomial error of arbitrary order. -/
theorem invasion_capacity_tail (arm : HutchcroftIntrinsicArmInput) {q : ℝ}
    (hq : CriticalSummability q) : InvasionCapacityTail :=
  invasion_capacity_tail_of_density hq (invasion_prefix_density arm hq)

/-- [PROVED] Every exponent above two is admissible for the entrance moments. -/
theorem invasion_improved_moments (arm : HutchcroftIntrinsicArmInput) {q t : ℝ}
    (hq : CriticalSummability q) (ht : 2 < t) : AdmissibleMomentExponent t :=
  invasion_moments_of_capacity hq (invasion_capacity_tail arm hq) ht

end MSF10
