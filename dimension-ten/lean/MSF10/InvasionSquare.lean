import MSF10.InvasionEntranceBounds
import MSF10.InvasionForest

/-! From the entrance estimates to square summability and Claim 18. -/

noncomputable section

namespace MSF10

open MeasureTheory Set OneSided
open WP2 (Site)
open scoped Classical ENNReal

open private criticalEntrance from MSF10.InvasionEntrance
open private invasion_cluster_reachable invasion_open_symm neighbourhood_card_le
  encard_lt_of_mass low_rank_norm from MSF10.Invasion
open private tau_nonneg from MSF10.Subcritical

local notation "μW" => WP2.law dd
local instance : IsProbabilityMeasure μW := by unfold WP2.law; infer_instance

private theorem entrance_mass_at_three (hMom : AdmissibleMomentExponent 3) :
    MassBound entranceProbability (1 - 1 / 3) := by
  obtain ⟨C, h₀, hC, hh₀, hMass⟩ := invasion_entrance_mass (by norm_num) hMom
  let d : ℝ := 2 * dd + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨C * h₀ ^ (1 - (3 : ℝ)) + C * h₀ * d, by positivity, fun S hS => ?_⟩
  let m := (S.card : ℝ)
  have hm₀ : 0 < m := Nat.cast_pos.mpr hS.card_pos
  have hm₁ : 1 ≤ m := Nat.one_le_cast.mpr hS.card_pos
  let h := h₀ * m ^ (-1 / 3 : ℝ)
  have hh : h ∈ Ioc 0 h₀ := ⟨by dsimp only [h]; positivity,
    mul_le_of_le_one_right hh₀.le (Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num))⟩
  have hg (x : Site dd) : WP2.g dd x ≤ 1 := measureReal_le_one
  have hSum : (∑ z ∈ neighbourhood S, WP2.g dd z) ≤ d * m := calc
    _ ≤ ∑ _z ∈ neighbourhood S, 1 := Finset.sum_le_sum fun z _ => hg z
    _ = ((neighbourhood S).card : ℝ) := by simp
    _ ≤ d * m := by dsimp only [d, m]; exact_mod_cast neighbourhood_card_le S
  calc
    _ ≤ C * h ^ (1 - (3 : ℝ)) + C * h * ∑ z ∈ neighbourhood S, WP2.g dd z := hMass h hh S hS
    _ ≤ C * h ^ (1 - (3 : ℝ)) + C * h * (d * m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hSum (mul_nonneg hC.le hh.1.le))
    _ = _ := by
      change _ = (C * h₀ ^ (1 - (3 : ℝ)) + C * h₀ * d) * m ^ (1 - (1 / 3 : ℝ))
      dsimp only [h]
      rw [Real.mul_rpow hh₀.le (Real.rpow_nonneg hm₀.le _), ← Real.rpow_mul hm₀.le,
        show (-1 / 3 : ℝ) * (1 - 3) = 1 - 1 / 3 by norm_num]
      have hPow := Real.rpow_add hm₀ (-1 / 3) 1
      rw [Real.rpow_one, show (-1 / 3 : ℝ) + 1 = 1 - 1 / 3 by ring] at hPow
      rw [hPow]
      ring

private theorem summable_entrance_kernel {q : ℝ} (hq : CriticalSummability q)
    (hMom : AdmissibleMomentExponent 3) (x : Site dd) :
    Summable (fun z => tau pc (x - z) * entranceProbability z) := by
  let r := q.conjExponent
  have hqr : q.HolderConjugate r := Real.HolderConjugate.conjExponent hq.1
  have hr := hqr.symm.pos
  have hlam : 1 / r = 1 - 1 / q := by simpa only [one_div] using hqr.one_sub_inv.symm
  have hu : 1 / r < 1 / 3 := by
    rw [hlam]
    have h := (lt_div_iff₀ (zero_lt_one.trans hq.1)).mpr
      (show (3 / 4 : ℝ) * q < 1 by linarith only [hq.2.1])
    linarith only [h]
  obtain ⟨C, hC, hMass⟩ := entrance_mass_at_three hMom
  have hrank (n : ℕ) (hn : 1 ≤ n) : {z | C * (n : ℝ) ^ (-(1 / 3 : ℝ)) < entranceProbability z}.encard < n := by
    simpa only [show (1 - 1 / 3 - 1 : ℝ) = -(1 / 3) by ring] using encard_lt_of_mass hn hMass
  obtain ⟨_, _, hCut⟩ := low_rank_norm (fun z => show 0 ≤ entranceProbability z from measureReal_nonneg)
    (by norm_num : (0 : ℝ) < 1 / 3) hr ((div_lt_iff₀ hr).mp hu) hC hrank
  have hPoint (z : Site dd) : entranceProbability z ≤ C := by
    simpa using hMass {z} (Finset.singleton_nonempty z)
  have hSummable : Summable (fun z => entranceProbability z ^ r) := by
    simpa only [Nat.cast_one, Real.one_rpow, mul_one, hPoint, ite_true] using (hCut 1 le_rfl).1
  have hτ : Summable (fun z => tau pc (x - z) ^ q) := hq.2.2.comp_injective (Equiv.subLeft x).injective
  exact (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hqr
    (fun z => tau_nonneg pc (x - z)) (fun _ => measureReal_nonneg) hτ hSummable).1

private theorem visit_has_entrance {ω : WP2.Wgt dd} {x : Site dd} (hx : x ∈ WP2.invasion ω 0) :
    ∃ z, ω ∈ criticalEntrance z ∧ x ∈ WP2.cluster ω pc univ z := by
  let next := WP2.primAt ω univ 0
  have hEx : ∃ n, next n ∈ WP2.cluster ω pc univ x := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hn.symm ▸ (invasion_cluster_reachable ω pc x x).mpr Relation.ReflTransGen.refl⟩
  let n := Nat.find hEx
  let z := next n
  let : Std.Symm (WP2.opened ω pc) := ⟨fun _ _ => invasion_open_symm⟩
  have hReach := (invasion_cluster_reachable ω pc x z).mp (Nat.find_spec hEx)
  refine ⟨z, ⟨n, rfl, fun j hj hjConn => ?_⟩, (invasion_cluster_reachable ω pc z x).mpr (symm hReach)⟩
  exact Nat.find_min hEx hj ((invasion_cluster_reachable ω pc x (next j)).mpr
    (hReach.trans ((invasion_cluster_reachable ω pc z (next j)).mp hjConn)))

/-- [PROVED] The invasion two-point function is bounded by the convolution
of the critical kernel and the entrance probabilities. -/
theorem invasion_entrance_convolution {q : ℝ} (hq : CriticalSummability q)
    (hMom : AdmissibleMomentExponent 3) (x : Site dd) :
    WP2.g dd x ≤ conv (tau pc) entranceProbability x := by
  let E (z : Site dd) := criticalEntrance z ∩ {ω | x ∈ WP2.cluster ω pc univ z}
  have hCover : {ω | x ∈ WP2.invasion ω 0} ⊆ ⋃ z, E z := by
    intro ω hω
    exact mem_iUnion.mpr (visit_has_entrance hω)
  have hTerm (z : Site dd) : μW (E z) ≤ ENNReal.ofReal (tau pc (x - z) * entranceProbability z) := by
    have h := ENNReal.ofReal_le_ofReal (invasion_fresh_critical_cluster z x)
    rw [WP2.prob, ENNReal.ofReal_toReal (measure_ne_top μW _), mul_comm] at h
    exact h
  have hNonneg (z : Site dd) : 0 ≤ tau pc (x - z) * entranceProbability z :=
    mul_nonneg (tau_nonneg pc (x - z)) measureReal_nonneg
  have hBound : μW {ω | x ∈ WP2.invasion ω 0} ≤ ENNReal.ofReal (conv (tau pc) entranceProbability x) := calc
    _ ≤ ∑' z, μW (E z) := (measure_mono hCover).trans (measure_iUnion_le _)
    _ ≤ ∑' z, ENNReal.ofReal (tau pc (x - z) * entranceProbability z) := ENNReal.tsum_le_tsum hTerm
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg hNonneg (summable_entrance_kernel hq hMom x)).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal (tsum_nonneg hNonneg))

/-- [PROVED] The conditional fresh-cluster and label estimates supply both
entrance bounds used by the rank recursion. -/
theorem invasion_entrance_estimates (arm : HutchcroftIntrinsicArmInput) {q t : ℝ}
    (hq : CriticalSummability q) (ht : 2 ≤ t) (hMom : AdmissibleMomentExponent t) :
    InvasionEntranceEstimates t :=
  ⟨invasion_entrance_convolution hq (invasion_improved_moments arm hq (by norm_num)),
    invasion_entrance_mass ht hMom⟩

/-- [PROVED] Critical summability and the intrinsic-arm input imply square
summability of the invasion two-point function. -/
theorem invasion_square_summable (arm : HutchcroftIntrinsicArmInput) {q : ℝ}
    (hq : CriticalSummability q) : Summable (fun x => WP2.g dd x ^ 2) :=
  invasion_square_of_entrance hq fun _ ht =>
    invasion_entrance_estimates arm hq ht.le (invasion_improved_moments arm hq ht)

/-- [PROPOSITION] Literature inputs for the summability-to-invasion argument.
The arm input is the critical case of Hutchcroft v2, Lemma 2.1. The released
forest-meeting premise is supplied by the invasion and equality results of
Lyons–Peres–Schramm v5, Propositions 3.3, 3.4, and 3.5(c). -/
structure Claim18Inputs : Prop where
  intrinsicArm : HutchcroftIntrinsicArmInput
  forestMeeting : MSF.Highdim.ForestMeetingInput

/-- [PROVED] The summability-to-invasion statement with the two literature
inputs. The forest-meeting premise yields both the connection bound and
the almost-sure free and wired equality. -/
theorem claim18_proved (inputs : Claim18Inputs) : claim18 := by
  by_cases h : ∃ q, CriticalSummability q
  · obtain ⟨q, hq⟩ := h
    exact claim18_of_invasion_estimates (fun _ => invasion_critical_occupation)
      (fun _ => invasion_prefix_density inputs.intrinsicArm)
      (fun _ => invasion_entrance_estimates inputs.intrinsicArm hq)
      (invasion_forest_eq_wired_of_meeting inputs.forestMeeting) inputs.forestMeeting
  · exact fun q hq₁ hq₂ hsum => (h ⟨q, hq₁, hq₂, hsum⟩).elim

end MSF10
