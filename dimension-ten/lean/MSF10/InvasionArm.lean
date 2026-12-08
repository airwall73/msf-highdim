import MSF10.InvasionRepresentatives

/-! The literature input for intrinsic arms and its consequences for Claim 18. -/

noncomputable section

namespace MSF10

open MeasureTheory Set OneSided
open WP2 (Site)
open scoped Classical ENNReal

open private ball_finite walk_prefix_mem_ball arm_of_infinite_cluster from MSF10.InvasionRepresentatives

/-- [PROPOSITION] Hutchcroft, arXiv:2002.02916v2, Lemma 2.1, at criticality on the
nearest-neighbour lattice `Z^10`. Assume the full lattice has a finite critical triangle
diagram. The induced graph on `D` uses independent bonds at the critical parameter `pc`
of the full lattice. For `o ∈ D` and `1 ≤ m`, the intrinsic sphere of radius `m` is
nonempty with probability at most `K / m`, with a single `K` for all finite `D`, `o`, and `m`.
See also Kozma–Nachmias, arXiv:0806.1442v3, Theorem 1.2(ii). -/
structure HutchcroftIntrinsicArmInput : Prop where
  critical_arm :
    Summable (fun xy : Site dd × Site dd => tau pc xy.1 * tau pc (xy.2 - xy.1) * tau pc xy.2) →
    ∃ K : ℝ, 0 < K ∧ ∀ (D : Finset (Site dd)) (o : Site dd), o ∈ D → ∀ m : ℕ, 1 ≤ m →
      WP2.law dd (restrictedIntrinsicArm (D : Set (Site dd)) pc m o) ≤ ENNReal.ofReal (K / m)

private theorem intrinsicBall_subset_domain {D : Set (Site dd)} {ω : WP2.Wgt dd} {p : ℝ}
    {r : ℕ} {o : Site dd} : restrictedIntrinsicBall D ω p r o ⊆ D := by
  rintro x ⟨w, _, _, hEnd, hD, _⟩
  exact hEnd ▸ hD w.len le_rfl

private theorem restrictedIntrinsicArm_finiteDomain (D : Set (Site dd)) (m : ℕ) (o : Site dd)
    (ho : o ∈ D) : ∃ F : Finset (Site dd), o ∈ F ∧
      restrictedIntrinsicArm (F : Set (Site dd)) pc m o = restrictedIntrinsicArm D pc m o := by
  let zeroLabels : WP2.Wgt dd := fun _ => 0
  let B := restrictedIntrinsicBall D zeroLabels 1 m o
  let hFin := ball_finite D zeroLabels 1 m o
  have hB : o ∈ B := ⟨⟨0, fun _ => o⟩, Nat.zero_le _, rfl, rfl, fun _ _ => ho, by simp⟩
  refine ⟨hFin.toFinset, hFin.mem_toFinset.mpr hB, ?_⟩
  rw [hFin.coe_toFinset]
  have hEq (ω : WP2.Wgt dd) (r : ℕ) (hr : r ≤ m) :
      restrictedIntrinsicBall B ω pc r o = restrictedIntrinsicBall D ω pc r o := by
    ext x
    constructor
    · rintro ⟨w, hw, hs, hf, hSites, hEdges⟩
      exact ⟨w, hw, hs, hf, fun i hi => intrinsicBall_subset_domain (hSites i hi), hEdges⟩
    · rintro ⟨w, hw, hs, hf, hSites, hEdges⟩
      refine ⟨w, hw, hs, hf, fun i hi => ?_, hEdges⟩
      apply walk_prefix_mem_ball w (hw.trans hr) hs ?_ hi
      refine ⟨hSites, fun j hj => ?_⟩
      have ha := (hEdges j hj).1
      exact ⟨ha, ha, by simp [WP2.weight, zeroLabels]⟩
  ext ω
  change (∃ x ∈ restrictedIntrinsicBall B ω pc m o, x ∉ restrictedIntrinsicBall B ω pc (m - 1) o) ↔ _
  rw [hEq ω m le_rfl, hEq ω (m - 1) (Nat.sub_le _ _)]
  rfl

/-- [PROVED] The finite-restriction input bounds the supremum over arbitrary
vertex restrictions. The two intrinsic balls defining an arm are determined by
the finite radius-`m` ball in the underlying restricted lattice. -/
theorem invasion_critical_arm_bound (arm : HutchcroftIntrinsicArmInput) {q : ℝ}
    (hq : CriticalSummability q) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m →
      maxIntrinsicArmProbability pc m ≤ ENNReal.ofReal (K / m) := by
  obtain ⟨K, hK, hArm⟩ := arm.critical_arm (invasion_triangle hq)
  refine ⟨K, hK, fun m hm => iSup_le fun D => iSup_le fun o => ?_⟩
  by_cases ho : o ∈ D
  · obtain ⟨F, hF, hEq⟩ := restrictedIntrinsicArm_finiteDomain D m o ho
    rw [← hEq]
    exact hArm F o hF m hm
  · have hEmpty : restrictedIntrinsicArm D pc m o = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨x, ⟨w, _, hStart, _, hSites, _⟩, _⟩
      exact ho (hStart ▸ hSites 0 (Nat.zero_le _))
    rw [hEmpty, measure_empty]
    exact bot_le

/-- [PROVED] At radius `⌊h⁻¹⌋₊`, an ordered list of separated infinite-cluster
sites has probability at most `(C * h)` to the power of its length. -/
theorem invasion_separated_representatives_linear (arm : HutchcroftIntrinsicArmInput) {q : ℝ}
    (hq : CriticalSummability q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → pc + h ≤ 1 → ∀ os : List (Site dd),
      WP2.law dd {ω | (∀ o ∈ os, (WP2.cluster ω (pc + h) univ o).Infinite) ∧
        os.Pairwise (fun a b => b ∉ restrictedIntrinsicBall univ ω (pc + h) (2 * ⌊h⁻¹⌋₊ + 2) a)} ≤
        ENNReal.ofReal (C * h) ^ os.length := by
  obtain ⟨K, hK, hArm⟩ := invasion_critical_arm_bound arm hq
  let A := Real.exp (4 / pc)
  have hA : 0 < A := Real.exp_pos _
  refine ⟨A * (2 * K), mul_pos hA (by positivity), fun {h} hh hh₁ hp os => ?_⟩
  let m := ⌊h⁻¹⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_inv₀ hh).mpr hh₁)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hFloor : h⁻¹ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hHalf : h⁻¹ ≤ 2 * (m : ℝ) := by linarith only [hFloor, hm₁]
  have hDiv : K / (m : ℝ) ≤ 2 * K * h := by
    rw [inv_le_iff_one_le_mul₀ hh] at hHalf
    rw [div_le_iff₀ hm₀]
    have h := mul_le_mul_of_nonneg_left hHalf hK.le
    nlinarith only [h]
  refine (invasion_separated_representatives_near_critical hh hh₁ hp os).trans ?_
  change (ENNReal.ofReal A * maxIntrinsicArmProbability pc m) ^ os.length ≤ _
  refine pow_le_pow_left' ?_ _
  rw [mul_assoc, ENNReal.ofReal_mul hA.le]
  exact mul_le_mul' le_rfl ((hArm m hm).trans (ENNReal.ofReal_le_ofReal hDiv))

/-- [PROVED] Under the intrinsic-arm input and critical summability, every
critical cluster is finite almost surely. -/
theorem invasion_critical_clusters_finite (arm : HutchcroftIntrinsicArmInput) {q : ℝ}
    (hq : CriticalSummability q) :
    ∀ᵐ ω ∂WP2.law dd, ∀ o : Site dd, (WP2.cluster ω pc univ o).Finite := by
  obtain ⟨K, hK, hArm⟩ := invasion_critical_arm_bound arm hq
  rw [ae_all_iff]
  intro o
  change WP2.law dd {ω | ¬ (WP2.cluster ω pc univ o).Finite} = 0
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨m, hm⟩ := exists_nat_gt (K / (ε : ℝ))
  have hε₀ : (0 : ℝ) < ε := by exact_mod_cast hε
  have hm₀ : (0 : ℝ) < m := (div_pos hK hε₀).trans hm
  have hm₁ : 1 ≤ m := Nat.cast_pos.mp hm₀
  have hDiv : K / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm₀, mul_comm, ← div_le_iff₀ hε₀]
    exact hm.le
  have hsub : {ω | ¬ (WP2.cluster ω pc univ o).Finite} ⊆ restrictedIntrinsicArm univ pc m o :=
    fun _ h => arm_of_infinite_cluster hm₁ h
  simpa only [bot_eq_zero, zero_add, ENNReal.ofReal_coe_nnreal] using
    (measure_mono hsub).trans (((le_iSup (fun x => WP2.law dd (restrictedIntrinsicArm univ pc m x)) o).trans
      (le_iSup (fun D : Set (Site dd) => ⨆ x, WP2.law dd (restrictedIntrinsicArm D pc m x)) univ)).trans
      ((hArm m hm₁).trans (ENNReal.ofReal_le_ofReal hDiv)))

end MSF10
