import MSF10.InvasionEntranceLabels

/-! Summing the conditional entrance bounds over sites and label intervals. -/

noncomputable section

namespace MSF10

open Filter Function MeasureTheory Set OneSided
open WP2 (Site)
open MSF.Highdim (SpreadWgt spreadLaw)
open scoped Classical ENNReal

open private nearestLabels nearestLabels_preserving ordinarySites_nearest prefix_eq_visited
  step_eq_add from MSF10.FiniteSource
open private measurable_infiniteClusterSites from MSF10.InvasionDensity
open private criticalEntrance entrance_succ_iff mem_visited_iff from MSF10.InvasionEntrance
open private preContactVisit_subset from MSF10.InvasionEntranceLabels
open private invasion_prefix_minimizer from MSF10.Invasion
open private ordinaryPrimNext ordinaryPrimSites from MSF.Highdim.StatementsB
open private measurable_ordinaryPrimSites ordinaryPrimSites_mono spreadLaw_ae_injective
  spreadLaw_probability from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability
local notation "μW" => WP2.law dd
local instance : IsProbabilityMeasure μW := by unfold WP2.law; infer_instance

private theorem nearestLaw_eq (A : Set (WP2.Wgt dd)) :
    μW A = spreadLaw dd 1 (nearestLabels ⁻¹' A) := by
  rw [← nearestLabels_preserving.map_eq, nearestLabels.measurableEmbedding.map_apply]

private def freshSites (ω : SpreadWgt dd 1) : ℕ → Finset (Site dd)
  | 0 => {0}
  | n + 1 => ordinaryPrimSites ω {0} (n + 1) \ ordinaryPrimSites ω {0} n

private theorem freshSites_subsingleton (ω : SpreadWgt dd 1) (n : ℕ) :
    (freshSites ω n : Set (Site dd)).Subsingleton := by
  cases n with
  | zero => simp [freshSites]
  | succ n =>
    intro u hu z hz
    change u ∈ freshSites ω (n + 1) at hu
    change z ∈ freshSites ω (n + 1) at hz
    simp only [freshSites, ordinaryPrimSites, Finset.mem_sdiff] at hu hz
    cases he : ordinaryPrimNext ω (ordinaryPrimSites ω {0} n) with
    | none => exact (hu.2 (by simpa only [he] using hu.1)).elim
    | some e =>
      have hu' := (Finset.mem_insert.mp (by simpa only [he] using hu.1)).resolve_right hu.2
      have hz' := (Finset.mem_insert.mp (by simpa only [he] using hz.1)).resolve_right hz.2
      exact hu'.trans hz'.symm

private def missesInfinite (p : ℝ) (n : ℕ) : Set (SpreadWgt dd 1) :=
  {ω | ∀ x ∈ ordinaryPrimSites ω {0} n, x ∉ infiniteClusterSites (nearestLabels ω) p}

private theorem measurable_missesInfinite (p : ℝ) (n : ℕ) :
    MeasurableSet (missesInfinite p n) :=
  (Measurable.forall fun x => (measurable_finset_iff.mp (measurable_ordinaryPrimSites 0 n) x).imp
    ((measurable_infiniteClusterSites p x).compl.mem.comp nearestLabels.measurable)).setOf

private theorem missesInfinite_ae (h : ℝ) (n : ℕ) :
    missesInfinite (pc + h) n =ᵐ[spreadLaw dd 1] nearestLabels ⁻¹' entranceTail h (n + 1) := by
  filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hω
  apply propext
  have hSites : (ordinaryPrimSites ω {0} n : Set (Site dd)) =
      WP2.visited (nearestLabels ω) univ 0 n := by
    rw [ordinarySites_nearest ω hω n, prefix_eq_visited]
  have hMem (x : Site dd) : x ∈ ordinaryPrimSites ω {0} n ↔
      x ∈ WP2.visited (nearestLabels ω) univ 0 n := Set.ext_iff.mp hSites x
  constructor
  · intro hm j hj
    exact hm _ ((hMem _).mpr (mem_visited_iff.mpr ⟨j, Nat.le_of_lt_succ hj, rfl⟩))
  · intro hm x hx
    obtain ⟨j, hj, hjAt⟩ := mem_visited_iff.mp ((hMem x).mp hx)
    exact hjAt ▸ hm j (Nat.lt_succ_of_le hj)

/-- [PROVED] The sum of the probabilities of pre-contact visits is bounded by the
first entrance moment. At every search step at most one new site can contribute. -/
theorem invasion_preContact_mass (h : ℝ) :
    (∑' u : Site dd, μW (preContactVisit (pc + h) u)) ≤ entranceMoment h 1 := by
  let law := spreadLaw dd 1
  let A (n : ℕ) (u : Site dd) := {ω : SpreadWgt dd 1 | u ∈ freshSites ω n} ∩ missesInfinite (pc + h) n
  have hMeas (n : ℕ) (u : Site dd) : MeasurableSet (A n u) := by
    refine MeasurableSet.inter ?_ (measurable_missesInfinite _ _)
    cases n with
    | zero => exact MeasurableSet.const _
    | succ n =>
      simp only [freshSites, Finset.mem_sdiff]
      exact (measurable_finset_iff.mp (measurable_ordinaryPrimSites 0 (n + 1)) u).setOf.inter
        (measurable_finset_iff.mp (measurable_ordinaryPrimSites 0 n) u).setOf.compl
  have hSub (u : Site dd) : nearestLabels ⁻¹' preContactVisit (pc + h) u ≤ᵐ[law] ⋃ n, A n u := by
    filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hω hVisit
    obtain ⟨n, hu, hMiss⟩ := hVisit
    have hSites : (ordinaryPrimSites ω {0} n : Set (Site dd)) =
        WP2.visited (nearestLabels ω) univ 0 n := by
      rw [ordinarySites_nearest ω hω n, prefix_eq_visited]
    have hMem (x : Site dd) : x ∈ ordinaryPrimSites ω {0} n ↔
        x ∈ WP2.visited (nearestLabels ω) univ 0 n := Set.ext_iff.mp hSites x
    have hu' : u ∈ ordinaryPrimSites ω {0} n := (hMem u).mpr hu
    have hEx : ∃ k, u ∈ ordinaryPrimSites ω {0} k := ⟨n, hu'⟩
    let m := Nat.find hEx
    have hm : m ≤ n := Nat.find_min' hEx hu'
    have hm' : u ∈ ordinaryPrimSites ω {0} m := Nat.find_spec hEx
    refine mem_iUnion.mpr ⟨m, ?_, fun x hx => hMiss x ((hMem x).mp (ordinaryPrimSites_mono ω {0} hm hx))⟩
    change u ∈ freshSites ω m
    cases hEq : m with
    | zero =>
      rw [hEq] at hm'
      exact hm'
    | succ k =>
      rw [hEq] at hm'
      exact Finset.mem_sdiff.mpr ⟨hm', Nat.find_min hEx (by omega)⟩
  have hAt (n : ℕ) : (∑' u, law (A n u)) ≤ μW (entranceTail h (n + 1)) := by
    have hd : Pairwise (Disjoint on A n) :=
      fun _ _ hne => disjoint_left.mpr fun ω hu hv => hne (freshSites_subsingleton ω n hu.1 hv.1)
    rw [← measure_iUnion hd (hMeas n), nearestLaw_eq]
    refine (measure_mono (show (⋃ u, A n u) ⊆ missesInfinite (pc + h) n from ?_)).trans_eq
      (measure_congr (missesInfinite_ae h n))
    intro ω hω
    obtain ⟨_, _, hMiss⟩ := mem_iUnion.mp hω
    exact hMiss
  calc
    _ = ∑' u : Site dd, law (nearestLabels ⁻¹' preContactVisit (pc + h) u) := tsum_congr fun u => nearestLaw_eq _
    _ ≤ ∑' u, ∑' n, law (A n u) := ENNReal.tsum_le_tsum fun u =>
      (measure_mono_ae (hSub u)).trans (measure_iUnion_le _)
    _ = ∑' n, ∑' u, law (A n u) := ENNReal.tsum_comm
    _ ≤ ∑' n, μW (entranceTail h (n + 1)) := ENNReal.tsum_le_tsum hAt
    _ = _ := by
      simp [entranceMoment]

private def neighbour (u : Site dd) (i : Fin dd × Bool) : Site dd :=
  if i.2 then u + basisSite i.1 else u - basisSite i.1

private theorem step_eq_basis (u : Site dd) (i : Fin dd) : WP2.step u i = u + basisSite i := by
  rw [step_eq_add]
  rfl

private theorem adj_neighbour (u : Site dd) (i : Fin dd × Bool) : WP2.adj u (neighbour u i) := by
  unfold neighbour
  split
  · exact Or.inl ⟨i.1, step_eq_basis u i.1⟩
  · exact Or.inr ⟨i.1, by rw [step_eq_basis, sub_add_cancel]⟩

private theorem exists_neighbour {u z : Site dd} (ha : WP2.adj u z) : ∃ i, neighbour u i = z := by
  obtain ⟨i, h⟩ | ⟨i, h⟩ := ha
  · exact ⟨(i, true), (step_eq_basis u i).symm.trans h⟩
  · refine ⟨(i, false), ?_⟩
    rw [step_eq_basis, ← eq_sub_iff_add_eq] at h
    exact h.symm

private theorem mem_neighbourhood_of_adj {S : Finset (Site dd)} {u z : Site dd}
    (hz : z ∈ S) (h : WP2.adj u z) : u ∈ neighbourhood S := by
  obtain ⟨⟨i, b⟩, hi⟩ := exists_neighbour (Or.symm h)
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
  cases b <;> simp [neighbour] at hi <;> simp [← hi]

private def bondInterval (p r : ℝ) (u z : Site dd) : Set (WP2.Wgt dd) :=
  {ω | (∃ n, WP2.primEdge ω univ 0 n = (u, z)) ∧ p < WP2.weight ω u z ∧ WP2.weight ω u z ≤ r}

private def headInterval (p r : ℝ) (z : Site dd) : Set (WP2.Wgt dd) :=
  ⋃ u : Site dd, bondInterval p r u z

private theorem headInterval_sum {p r : ℝ} (hp : 0 ≤ p) (hpr : p < r) (hr : r ≤ 1) (S : Finset (Site dd)) :
    (∑ z ∈ S, μW (headInterval p r z)) ≤
      ENNReal.ofReal (20 * ((r - p) / (1 - p))) * ∑ u ∈ neighbourhood S, μW (preContactVisit p u) := by
  let K := ((r - p) / (1 - p))
  have hK : 0 ≤ K := div_nonneg (sub_nonneg.mpr hpr.le) (sub_nonneg.mpr (hpr.le.trans hr))
  let Q := neighbourhood S ×ˢ (Finset.univ : Finset (Fin dd × Bool))
  let w (a : Site dd × (Fin dd × Bool)) := neighbour a.1 a.2
  let E (z : Site dd) (a : Site dd × (Fin dd × Bool)) :=
    if z = w a then bondInterval p r a.1 (w a) else ∅
  have hCover (z : Site dd) (hz : z ∈ S) : headInterval p r z ⊆ ⋃ a ∈ Q, E z a := by
    intro ω hω
    obtain ⟨u, ⟨n, he⟩, hLow, hHigh⟩ := mem_iUnion.mp hω
    have hAdj' := (invasion_prefix_minimizer ω n).2.2.1
    rw [he] at hAdj'
    have hAdj : WP2.adj u z := hAdj'
    obtain ⟨i, hi⟩ := exists_neighbour hAdj
    refine mem_iUnion₂.mpr ⟨(u, i), Finset.mem_product.mpr ⟨mem_neighbourhood_of_adj hz hAdj,
      Finset.mem_univ _⟩, ?_⟩
    have hEq : w (u, i) = z := hi
    simpa only [E, hEq, eq_self, ite_true] using
      (show ω ∈ bondInterval p r u z from ⟨⟨n, he⟩, hLow, hHigh⟩)
  have hTerm (a : Site dd × (Fin dd × Bool)) : (∑ z ∈ S, μW (E z a)) ≤
      ENNReal.ofReal K * μW (preContactVisit p a.1) := by
    have hMeasure (z : Site dd) : μW (E z a) =
        if z = w a then μW (bondInterval p r a.1 (w a)) else 0 := by
      unfold E
      split <;> simp
    simp only [hMeasure, Finset.sum_ite_eq']
    split
    · have hReal := invasion_selected_label_interval hp hpr hr (adj_neighbour a.1 a.2)
      have h := ENNReal.ofReal_le_ofReal hReal
      change ENNReal.ofReal ((μW).real (bondInterval p r a.1 (w a))) ≤
        ENNReal.ofReal (K * (μW).real (preContactVisit p a.1)) at h
      rwa [ENNReal.ofReal_mul hK, measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μW _), ENNReal.ofReal_toReal (measure_ne_top μW _)] at h
    · exact zero_le
  calc
    _ ≤ ∑ z ∈ S, ∑ a ∈ Q, μW (E z a) := Finset.sum_le_sum fun z hz =>
      (measure_mono (hCover z hz)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ a ∈ Q, ∑ z ∈ S, μW (E z a) := Finset.sum_comm
    _ ≤ ∑ a ∈ Q, ENNReal.ofReal K * μW (preContactVisit p a.1) := Finset.sum_le_sum fun a _ => hTerm a
    _ = _ := by
      rw [Finset.sum_product, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20)]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, dd]
      norm_num
      rw [mul_assoc, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem dyadic_band {a h : ℝ} (hh : 0 < h) (ha : h < a) :
    ∃ k : ℕ, (2 : ℝ) ^ k * h < a ∧ a ≤ 2 * ((2 : ℝ) ^ k * h) := by
  have hEx : ∃ n : ℕ, a ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / h) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, (div_le_iff₀ hh).mp hn.le⟩
  have hPos : 0 < Nat.find hEx := Nat.pos_of_ne_zero fun hZero => by
    have h := Nat.find_spec hEx
    rw [hZero, pow_zero, one_mul] at h
    exact ha.not_ge h
  let k := Nat.find hEx - 1
  have hEq : k + 1 = Nat.find hEx := by dsimp only [k]; omega
  refine ⟨k, lt_of_not_ge (Nat.find_min hEx (by omega)), ?_⟩
  have hU := Nat.find_spec hEx
  rw [← hEq, pow_succ'] at hU
  simpa only [mul_assoc] using hU

private theorem weight_le_one (ω : WP2.Wgt dd) (u z : Site dd) : WP2.weight ω u z ≤ 1 := by
  unfold WP2.weight
  split_ifs
  · exact (ω _).property.2
  · exact (ω _).property.2
  · norm_num

set_option maxHeartbeats 600000 in
/-- [PROVED] The entrance mass on a finite set is bounded by the heavy-label
contribution of order h to the power 1 - t, plus a light-label term proportional
to h times the invasion mass on its nearest-neighbour enlargement. -/
theorem invasion_entrance_mass {t : ℝ} (ht : 2 ≤ t) (hMom : AdmissibleMomentExponent t) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ S : Finset (Site dd), S.Nonempty →
      (∑ z ∈ S, entranceProbability z) ≤ C * h ^ (1 - t) + C * h * ∑ z ∈ neighbourhood S, WP2.g dd z := by
  obtain ⟨h₀, hh₀, hpc, hMom⟩ := hMom
  obtain ⟨B, hB, hMom⟩ := hMom 1 le_rfl
  have hpc₀ : 0 ≤ pc := (MSF.Highdim.spreadPc dd 1).property.1
  have hpc₁ : 0 < 1 - pc := by linarith only [hh₀, hpc]
  let d := min h₀ ((1 - pc) / 4)
  have hd : 0 < d := lt_min hh₀ (by positivity)
  have hd₀ := min_le_left h₀ ((1 - pc) / 4)
  have hd₁ := min_le_right h₀ ((1 - pc) / 4)
  have hdTop : pc + 2 * d < 1 := by linarith only [hd₁, hpc₁]
  have hdSmall : d ≤ 1 := by linarith only [hd₁, hpc₀]
  let L := 20 / (1 - pc)
  let A := 20 * (2 / (1 - pc)) * B
  let U := 20 * (B * d ^ (-t))
  let ρ := (2 : ℝ) ^ (1 - t)
  have hρ₀ : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [ht])
  have hL : 0 < L := div_pos (by norm_num) hpc₁
  have hA : 0 < A := by dsimp only [A]; positivity
  have hU : 0 < U := by dsimp only [U]; positivity
  let C := 1 + U + A / (1 - ρ) + L
  have hGeom₀ : 0 < A / (1 - ρ) := div_pos hA (sub_pos.mpr hρ₁)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, d, hC, hd, fun h hh S _ => ?_⟩
  have hH₁ : h ≤ 1 := hh.2.trans hdSmall
  have hPower : 1 ≤ h ^ (1 - t) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh.1 hH₁ (by linarith only [ht])
  have hMoment (v : ℝ) (hv : 0 < v) (hv₁ : v ≤ d) :
      (∑' u : Site dd, μW (preContactVisit (pc + v) u)) ≤ ENNReal.ofReal (B * v ^ (-t)) := by
    refine (invasion_preContact_mass v).trans ?_
    have h := hMom v ⟨hv, hv₁.trans hd₀⟩
    simpa only [Nat.cast_one, neg_one_mul] using h
  let M := ∑ z ∈ neighbourhood S, WP2.g dd z
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hLight :
      (∑ z ∈ S, μW (headInterval pc (pc + h) z)) ≤ ENNReal.ofReal (L * h * M) := by
    have hBound := headInterval_sum hpc₀ (by linarith only [hh.1] : pc < pc + h)
      (by linarith only [hh.2, hdTop, hd] : pc + h ≤ 1) S
    have hcoef : 20 * ((pc + h - pc) / (1 - pc)) = L * h := by dsimp only [L]; ring
    rw [hcoef] at hBound
    refine hBound.trans ((mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ =>
      measure_mono (preContactVisit_subset pc u))).trans_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hL.le hh.1.le), ENNReal.ofReal_sum_of_nonneg
      (fun z _ => show 0 ≤ WP2.g dd z from measureReal_nonneg)]
    congr 1
    exact Finset.sum_congr rfl fun u _ => (ENNReal.ofReal_toReal (measure_ne_top μW _)).symm
  have hHigh : (∑ z ∈ S, μW (headInterval (pc + d) 1 z)) ≤ ENNReal.ofReal U := by
    have hp : pc + d < 1 := by linarith only [hd, hdTop]
    have hm := headInterval_sum (add_nonneg hpc₀ hd.le) hp le_rfl S
    rw [div_self (sub_ne_zero.mpr hp.ne'), mul_one] at hm
    refine hm.trans ((mul_le_mul' le_rfl
      ((ENNReal.sum_le_tsum _).trans (hMoment d hd le_rfl))).trans_eq ?_)
    dsimp only [U]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20)]
  let v (k : ℕ) := (2 : ℝ) ^ k * h
  let band (k : ℕ) (z : Site dd) : Set (WP2.Wgt dd) :=
    if v k ≤ d then headInterval (pc + v k) (pc + 2 * v k) z else ∅
  have hBand (k : ℕ) : (∑ z ∈ S, μW (band k z)) ≤ ENNReal.ofReal (A * v k ^ (1 - t)) := by
    have hv : 0 < v k := mul_pos (pow_pos (by norm_num) _) hh.1
    by_cases hvd : v k ≤ d
    · have hTop : pc + 2 * v k ≤ 1 := by linarith only [hvd, hdTop]
      have hpr : pc + v k < pc + 2 * v k := by linarith only [hv]
      have hm := headInterval_sum (add_nonneg hpc₀ hv.le) hpr hTop S
      have hDen : (1 - pc) / 2 ≤ 1 - (pc + v k) := by linarith only [hvd, hdTop, hpc₁, hd₁]
      have hcoef : 20 * ((pc + 2 * v k - (pc + v k)) / (1 - (pc + v k))) ≤
          20 * (2 / (1 - pc)) * v k := by
        rw [show pc + 2 * v k - (pc + v k) = v k by ring]
        calc
          _ ≤ 20 * (v k / ((1 - pc) / 2)) := by
            gcongr
          _ = _ := by rw [div_div_eq_mul_div]; ring
      have hUp := mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef)
        ((ENNReal.sum_le_tsum (neighbourhood S)).trans (hMoment (v k) hv hvd))
      simp only [band, hvd, ite_true]
      refine hm.trans (hUp.trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (1 - t : ℝ) = 1 + -t by ring, Real.rpow_add hv, Real.rpow_one]
      dsimp only [A]
      ring
    · simp [band, hvd]
  have hSeries : (∑' k : ℕ, ENNReal.ofReal (A * v k ^ (1 - t))) =
      ENNReal.ofReal (A / (1 - ρ) * h ^ (1 - t)) := by
    have hTerm (k : ℕ) : A * v k ^ (1 - t) = (A * h ^ (1 - t)) * ρ ^ k := by
      have hPow : ((2 : ℝ) ^ k) ^ (1 - t) = ((2 : ℝ) ^ (1 - t)) ^ k := calc
        _ = (2 : ℝ) ^ ((k : ℝ) * (1 - t)) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        _ = _ := by rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      dsimp only [v, ρ]
      rw [Real.mul_rpow (by positivity) hh.1.le, hPow]
      ring
    simp_rw [hTerm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hρ₀ hρ₁]
    congr 1
    ring
  have hDyadic : (∑ z ∈ S, μW (⋃ k, band k z)) ≤ ENNReal.ofReal (A / (1 - ρ) * h ^ (1 - t)) := calc
    _ ≤ ∑ z ∈ S, ∑' k, μW (band k z) := Finset.sum_le_sum fun _ _ => measure_iUnion_le _
    _ = ∑' k, ∑ z ∈ S, μW (band k z) := (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ ≤ _ := (ENNReal.tsum_le_tsum hBand).trans_eq hSeries
  let R (z : Site dd) : Set (WP2.Wgt dd) := if z = 0 then univ else ∅
  have hRoot : (∑ z ∈ S, μW (R z)) ≤ 1 := by
    have hR (z : Site dd) : μW (R z) = if z = 0 then 1 else 0 := by
      dsimp only [R]; split <;> simp
    simp only [hR, Finset.sum_ite_eq']
    split <;> simp
  have hCover (z : Site dd) : criticalEntrance z ⊆
      ((R z ∪ headInterval (pc + d) 1 z) ∪ (⋃ k, band k z)) ∪ headInterval pc (pc + h) z := by
    rintro ω ⟨n, hn, hFirst⟩
    cases n with
    | zero => exact Or.inl (Or.inl (Or.inl (by simp [R, show z = 0 from hn.symm])))
    | succ n =>
      let e := WP2.primEdge ω univ 0 n
      have hEnd : e.2 = z := hn
      have hLabel := (entrance_succ_iff ω n).mp (hEnd.symm ▸ hFirst)
      have he : WP2.primEdge ω univ 0 n = (e.1, z) := Prod.ext rfl hEnd
      let w := WP2.weight ω e.1 z
      have hw : pc < w := by
        change pc < WP2.weight ω e.1 z
        rwa [← hEnd]
      have hMake {p r : ℝ} (ha : p < w) (hb : w ≤ r) : ω ∈ headInterval p r z :=
        mem_iUnion.mpr ⟨e.1, ⟨n, he⟩, ha, hb⟩
      by_cases hSmall : w ≤ pc + h
      · exact Or.inr (hMake hw hSmall)
      by_cases hHeavy : pc + d < w
      · exact Or.inl (Or.inl (Or.inr (hMake hHeavy (weight_le_one ω _ _))))
      obtain ⟨k, hk, hk'⟩ := dyadic_band hh.1 (show h < w - pc by linarith only [lt_of_not_ge hSmall])
      have hkd : v k ≤ d := by dsimp only [v]; linarith only [hk, le_of_not_gt hHeavy]
      refine Or.inl (Or.inr (mem_iUnion.mpr ⟨k, ?_⟩))
      change ω ∈ (if v k ≤ d then headInterval (pc + v k) (pc + 2 * v k) z else ∅)
      rw [ite_eq_left hkd]
      exact hMake (by dsimp only [v]; linarith only [hk]) (by dsimp only [v]; linarith only [hk'])
  have hSum :
      (∑ z ∈ S, μW (criticalEntrance z)) ≤
        ((1 + ENNReal.ofReal U) + ENNReal.ofReal (A / (1 - ρ) * h ^ (1 - t))) +
          ENNReal.ofReal (L * h * M) := calc
    _ ≤ ∑ z ∈ S, (((μW (R z) + μW (headInterval (pc + d) 1 z)) + μW (⋃ k, band k z)) +
          μW (headInterval pc (pc + h) z)) := Finset.sum_le_sum fun z _ =>
      (measure_mono (hCover z)).trans ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add hRoot hHigh) hDyadic) hLight
  have hReal : (∑ z ∈ S, entranceProbability z) ≤
      ((1 + U) + A / (1 - ρ) * h ^ (1 - t)) + L * h * M := by
    have h₁ : (1 + ENNReal.ofReal U) ≠ ⊤ := by finiteness
    have h₂ : (1 + ENNReal.ofReal U + ENNReal.ofReal (A / (1 - ρ) * h ^ (1 - t))) ≠ ⊤ := by finiteness
    have h := ENNReal.toReal_mono (by finiteness) hSum
    rw [ENNReal.toReal_sum (fun z _ => measure_ne_top μW _), ENNReal.toReal_add h₂ ENNReal.ofReal_ne_top,
      ENNReal.toReal_add h₁ ENNReal.ofReal_ne_top, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hU.le, ENNReal.toReal_ofReal (mul_nonneg hGeom₀.le (Real.rpow_nonneg hh.1.le _)),
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hL.le hh.1.le) hM), ENNReal.toReal_one] at h
    exact h
  refine hReal.trans (add_le_add ?_ ?_)
  · have h' := le_mul_of_one_le_right (add_nonneg zero_le_one hU.le) hPower
    have h'' := mul_le_mul_of_nonneg_right (show 1 + U + A / (1 - ρ) ≤ C from
      le_add_of_nonneg_right hL.le) (Real.rpow_nonneg hh.1.le (1 - t))
    linarith only [h', h'']
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hU, hGeom₀])
      hh.1.le) hM

end MSF10
