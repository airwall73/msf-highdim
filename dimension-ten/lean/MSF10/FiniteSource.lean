import MSF10.OneSided
import MSF10.Summability
import MSF.Highdim.BK

/-! Finite-source estimates for the critical percolation kernel in [9]. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open MSF.Highdim (spreadAdj spreadLaw spreadOpened spreadCluster spreadPc SpreadBond SpreadWgt)
open scoped Classical ENNReal Topology

open private spreadLaw_probability from MSF.Highdim.ProofForestLower
open private tau_nonneg tau_root unitStep_iff_signed from MSF10.Subcritical

attribute [local instance] spreadLaw_probability

namespace OneSided

/-- [PROVED] The potential of a nonnegative source for a nonnegative kernel is nonnegative. -/
theorem potential_nonneg {k : Site dd → ℝ} (hk : ∀ x, 0 ≤ k x)
    {U : Finset (Site dd)} {μ : U → ℝ} (hμ : ∀ z, 0 ≤ μ z) (y : Site dd) :
    0 ≤ potential k μ y :=
  Finset.sum_nonneg fun z _ => mul_nonneg (hk _) (hμ z)

/-- [PROVED] The closed set of admissible measures has a mass maximizer. -/
theorem capacity_attained {k : Site dd → ℝ} (hk : SourceKernel k)
    (U : Finset (Site dd)) : ∃ μ : U → ℝ, Maximizes k μ := by
  let A : Set (U → ℝ) := {μ | Admissible k μ}
  let mass : (U → ℝ) → ℝ := fun μ => ∑ z : U, μ z
  have hzero : (0 : U → ℝ) ∈ A := ⟨fun _ => le_rfl, fun _ => by simp [potential]⟩
  have hclosed : IsClosed A := by
    have hcont (y : Site dd) : Continuous (fun μ : U → ℝ => potential k μ y) :=
      continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_apply z)
    have heq : A = (⋂ z : U, {μ | 0 ≤ μ z}) ∩ ⋂ y : Site dd, {μ | potential k μ y ≤ 1} := by
      ext μ
      simp [A, Admissible]
    rw [heq]
    exact (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
      (isClosed_iInter fun y => isClosed_le (hcont y) continuous_const)
  have hsubset : A ⊆ Icc (0 : U → ℝ) (fun _ => 1 / k 0) := by
    intro μ hμ
    have hadm : Admissible k μ := hμ
    refine ⟨hadm.1, fun z => (le_div_iff₀ hk.2.2).mpr ?_⟩
    rw [mul_comm]
    calc
      k 0 * μ z = k (z.val - z.val) * μ z := by rw [sub_self]
      _ ≤ potential k μ z.val :=
        Finset.single_le_sum (f := fun w : U => k (z.val - w.val) * μ w)
          (fun w _ => mul_nonneg (hk.1 _) (hadm.1 w)) (Finset.mem_univ z)
      _ ≤ 1 := hadm.2 _
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hsubset
  have hm : Continuous mass := continuous_finsetSum _ fun z _ => continuous_apply z
  obtain ⟨μ, hμ, hmax⟩ := hcompact.exists_isMaxOn ⟨0, hzero⟩ hm.continuousOn
  have hgreatest : IsGreatest {M | ∃ ν : U → ℝ, Admissible k ν ∧ M = mass ν} (mass μ) :=
    ⟨⟨μ, hμ, rfl⟩, fun M ⟨ν, hν, hM⟩ => hM ▸ hmax hν⟩
  exact ⟨μ, hμ, hgreatest.csSup_eq.symm⟩

/-- [PROVED] The mass of any admissible source is bounded by the capacity. -/
theorem mass_le_capacity {k : Site dd → ℝ} (hk : SourceKernel k)
    {U : Finset (Site dd)} {μ : U → ℝ} (hμ : Admissible k μ) :
    (∑ z : U, μ z) ≤ capacity k U := by
  have hbound : BddAbove {M | ∃ ν : U → ℝ, Admissible k ν ∧ M = ∑ z : U, ν z} := by
    refine ⟨(U.card : ℝ) / k 0, ?_⟩
    rintro M ⟨ν, hν, rfl⟩
    calc
      (∑ z : U, ν z) ≤ ∑ _z : U, 1 / k 0 := by
        refine Finset.sum_le_sum fun z _ => (le_div_iff₀ hk.2.2).mpr ?_
        rw [mul_comm, ← sub_self z.val] at *
        exact (Finset.single_le_sum (f := fun w : U => k (z.val - w.val) * ν w)
          (fun w _ => mul_nonneg (hk.1 _) (hν.1 w)) (Finset.mem_univ z)).trans (hν.2 z.val)
      _ = _ := by simp [div_eq_mul_inv]
  exact le_csSup hbound ⟨μ, hμ, rfl⟩

/-- The ℓ^q norm of a nonnegative summable-power kernel. -/
def sourceLqNorm (k : Site dd → ℝ) (q : ℝ) : ℝ := (∑' x, k x ^ q) ^ (1 / q)

private theorem sourceLqNorm_pos {k : Site dd → ℝ} (hk : SourceKernel k) {q : ℝ}
    (hs : Summable (fun x => k x ^ q)) : 0 < sourceLqNorm k q :=
  Real.rpow_pos_of_pos ((Real.rpow_pos_of_pos hk.2.2 q).trans_le
    (hs.le_tsum (0 : Site dd) fun x _ => Real.rpow_nonneg (hk.1 x) q)) _

private theorem sourceLqNorm_rpow {k : Site dd → ℝ} (hk : ∀ x, 0 ≤ k x) {q : ℝ} (hq : 0 < q) :
    sourceLqNorm k q ^ q = ∑' x, k x ^ q := by
  rw [sourceLqNorm, ← Real.rpow_mul (tsum_nonneg fun x => Real.rpow_nonneg (hk x) q),
    one_div_mul_cancel hq.ne', Real.rpow_one]

private theorem potential_rpow_bound {k : Site dd → ℝ} (hk : ∀ x, 0 ≤ k x)
    {q : ℝ} (hq : 1 ≤ q) {U : Finset (Site dd)} {μ : U → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (y : Site dd) :
    let m := ∑ z : U, μ z
    potential k μ y ^ q ≤ m ^ (q - 1) * ∑ z : U, μ z * k (y - z.val) ^ q := by
  let m := ∑ z : U, μ z
  change potential k μ y ^ q ≤ m ^ (q - 1) * ∑ z : U, μ z * k (y - z.val) ^ q
  rcases (Finset.sum_nonneg fun z _ => hμ z : 0 ≤ m).eq_or_lt with hm | hm
  · have hz (z : U) : μ z = 0 := le_antisymm
      ((Finset.single_le_sum (fun w _ => hμ w) (Finset.mem_univ z)).trans hm.ge) (hμ z)
    simp [potential, hz, Real.zero_rpow (zero_lt_one.trans_le hq).ne']
  · have hJensen := (convexOn_rpow hq).map_sum_le (t := (Finset.univ : Finset U))
      (w := fun z => μ z / m) (p := fun z => k (y - z.val))
      (fun z _ => div_nonneg (hμ z) hm.le)
      (by rw [← Finset.sum_div]; exact div_self hm.ne') (fun z _ => hk _)
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hJensen
    have hpot : (∑ z : U, μ z * k (y - z.val)) = potential k μ y := by
      simp only [potential, mul_comm]
    rw [hpot, Real.div_rpow (potential_nonneg hk hμ _) hm.le] at hJensen
    calc
      _ ≤ ((∑ z : U, μ z * k (y - z.val) ^ q) / m) * m ^ q :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hm q)).mp hJensen
      _ = _ := by rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div,
          ← Real.rpow_sub_one hm.ne']

/-- [PROVED] Young's inequality for a finite nonnegative source and a nonnegative ℓ^q kernel. -/
theorem potential_lq_le {k : Site dd → ℝ} (hk : ∀ x, 0 ≤ k x) {q : ℝ} (hq : 1 ≤ q)
    (hs : Summable (fun x => k x ^ q)) {U : Finset (Site dd)} {μ : U → ℝ} (hμ : ∀ z, 0 ≤ μ z) :
    Summable (fun y => potential k μ y ^ q) ∧
      sourceLqNorm (potential k μ) q ≤ (∑ z : U, μ z) * sourceLqNorm k q := by
  let m := ∑ z : U, μ z
  have hm : 0 ≤ m := Finset.sum_nonneg fun z _ => hμ z
  have hq₀ := zero_lt_one.trans_le hq
  have htrans (z : U) : Summable (fun y : Site dd => μ z * k (y - z.val) ^ q) :=
    (((Equiv.subRight z.val).summable_iff.mpr hs)).mul_left _
  have hsum : Summable (fun y => ∑ z : U, μ z * k (y - z.val) ^ q) :=
    summable_sum fun z _ => htrans z
  have hP := (hsum.mul_left (m ^ (q - 1))).of_nonneg_of_le
    (fun y => Real.rpow_nonneg (potential_nonneg hk hμ y) q) (potential_rpow_bound hk hq hμ)
  have htotal : (∑' y, potential k μ y ^ q) ≤ m ^ q * ∑' y, k y ^ q := by
    calc
      _ ≤ ∑' y, m ^ (q - 1) * ∑ z : U, μ z * k (y - z.val) ^ q :=
        hP.tsum_le_tsum (potential_rpow_bound hk hq hμ) (hsum.mul_left _)
      _ = m ^ (q - 1) * (m * ∑' y, k y ^ q) := by
        rw [tsum_mul_left, Summable.tsum_finsetSum (fun z _ => htrans z), Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro z _
        rw [tsum_mul_left]
        congr 1
        exact (Equiv.subRight z.val).tsum_eq (fun y => k y ^ q)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add_one' hm (by linarith : q - 1 + 1 ≠ 0), sub_add_cancel]
  refine ⟨hP, ?_⟩
  have hnorm := Real.rpow_le_rpow (tsum_nonneg fun y =>
    Real.rpow_nonneg (potential_nonneg hk hμ y) q) htotal (one_div_nonneg.mpr hq₀.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hm _) (tsum_nonneg fun y => Real.rpow_nonneg (hk y) q),
    ← Real.rpow_mul hm, mul_one_div_cancel hq₀.ne', Real.rpow_one] at hnorm
  exact hnorm

/-- [PROVED] The unit potential bound converts the ℓ^q estimate into the square-energy bound. -/
theorem potential_square_le {k : Site dd → ℝ} (hk : ∀ x, 0 ≤ k x) {q : ℝ}
    (hq : 1 ≤ q) (hq₂ : q ≤ 2) (hs : Summable (fun x => k x ^ q))
    {U : Finset (Site dd)} {μ : U → ℝ} (hμ : Admissible k μ) :
    Summable (fun y => potential k μ y ^ 2) ∧
      (∑' y, potential k μ y ^ 2) ≤ (∑ z : U, μ z) ^ q * sourceLqNorm k q ^ q := by
  have h₀ := potential_nonneg hk hμ.1
  obtain ⟨hP, hnorm⟩ := potential_lq_le hk hq hs hμ.1
  have hle (y : Site dd) : potential k μ y ^ 2 ≤ potential k μ y ^ q := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (h₀ y) (hμ.2 y) (zero_le_one.trans hq) hq₂
  have hP₂ := hP.of_nonneg_of_le (fun y => sq_nonneg _) hle
  have hn := Real.rpow_le_rpow (Real.rpow_nonneg (tsum_nonneg fun y =>
    Real.rpow_nonneg (h₀ y) q) _) hnorm (zero_le_one.trans hq)
  have hnorm₀ : 0 ≤ sourceLqNorm k q :=
    Real.rpow_nonneg (tsum_nonneg fun x => Real.rpow_nonneg (hk x) q) _
  change sourceLqNorm (potential k μ) q ^ q ≤ ((∑ z : U, μ z) * sourceLqNorm k q) ^ q at hn
  rw [sourceLqNorm_rpow h₀ (zero_lt_one.trans_le hq),
    Real.mul_rpow (Finset.sum_nonneg fun z _ => hμ.1 z) hnorm₀] at hn
  exact ⟨hP₂, (hP₂.tsum_le_tsum hle hP).trans hn⟩

/-- [PROVED] Hölder's inequality bounds the potential of counting measure uniformly in the centre. -/
theorem counting_potential_le {k : Site dd → ℝ} (hk : ∀ x, 0 ≤ k x) {q : ℝ} (hq : 1 < q)
    (hs : Summable (fun x => k x ^ q)) (U : Finset (Site dd)) (y : Site dd) :
    (∑ z ∈ U, k (y - z)) ≤ sourceLqNorm k q * (U.card : ℝ) ^ (1 - 1 / q) := by
  let f (z : Site dd) := k (y - z)
  let e : Site dd ≃ Site dd := Equiv.subLeft y
  have ht : Summable (fun z => f z ^ q) := e.summable_iff.mpr hs
  have hsum : (∑ z ∈ U, f z ^ q) ≤ ∑' z, k z ^ q :=
    (ht.sum_le_tsum U fun z _ => Real.rpow_nonneg (hk _) _).trans_eq (e.tsum_eq (fun z => k z ^ q))
  have hc := Real.HolderConjugate.conjExponent hq
  have h := Real.inner_le_Lp_mul_Lq U f (fun _ => 1) hc
  have he : 1 / (q / (q - 1)) = 1 - 1 / q := by
    field_simp
  rw [show (q.conjExponent) = q / (q - 1) from rfl, he] at h
  simp only [mul_one, abs_of_nonneg (hk _), f, abs_one, Real.one_rpow, Finset.sum_const,
    nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => Real.rpow_nonneg (hk _) _) hsum
      (one_div_nonneg.mpr (zero_lt_one.trans hq).le)) (Real.rpow_nonneg (by positivity) _))

/-- [PROVED] The supremum over all centres satisfies the same Hölder bound. -/
theorem counting_potential_sup_le {k : Site dd → ℝ} (hk : ∀ x, 0 ≤ k x) {q : ℝ} (hq : 1 < q)
    (hs : Summable (fun x => k x ^ q)) (U : Finset (Site dd)) :
    sSup (Set.range fun y : Site dd => ∑ z ∈ U, k (y - z)) ≤
      sourceLqNorm k q * (U.card : ℝ) ^ (1 - 1 / q) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro r ⟨y, hy⟩
  rw [← hy]
  exact counting_potential_le hk hq hs U y

/-- [PROVED] Rescaling counting measure gives the deterministic capacity lower bound. -/
theorem capacity_card_lower {k : Site dd → ℝ} (hk : SourceKernel k) {q : ℝ} (hq : 1 < q)
    (hs : Summable (fun x => k x ^ q)) (U : Finset (Site dd)) :
    (U.card : ℝ) ^ (1 / q) / sourceLqNorm k q ≤ capacity k U := by
  have hnorm := sourceLqNorm_pos hk hs
  by_cases hU : U.Nonempty
  · let n : ℝ := U.card
    let a : ℝ := sourceLqNorm k q * n ^ (1 - 1 / q)
    have hn : 0 < n := Nat.cast_pos.mpr hU.card_pos
    have ha : 0 < a := mul_pos hnorm (Real.rpow_pos_of_pos hn _)
    have hmass := mass_le_capacity hk (μ := fun _ : U => 1 / a) ⟨fun _ => by positivity, fun y => by
      simp only [potential, mul_one_div, ← Finset.sum_div]
      apply (div_le_one ha).mpr
      simpa only [← Finset.sum_coe_sort U] using counting_potential_le hk.1 hq hs U y⟩
    calc
      _ = n / a := by
        change n ^ (1 / q) / sourceLqNorm k q = n / (sourceLqNorm k q * n ^ (1 - 1 / q))
        calc
          _ = (n ^ (1 : ℝ) / n ^ (1 - 1 / q)) / sourceLqNorm k q := by
            rw [← Real.rpow_sub hn, sub_sub_cancel]
          _ = _ := by rw [Real.rpow_one, div_div, mul_comm (n ^ (1 - 1 / q))]
      _ = ∑ _z : U, 1 / a := by simp [n, div_eq_mul_inv]
      _ ≤ _ := hmass
  · have hzero : (∑ _z : U, (0 : ℝ)) ≤ capacity k U :=
      mass_le_capacity hk (μ := fun _ : U => 0) ⟨fun _ => le_rfl, fun _ => by simp [potential]⟩
    simpa only [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.card_empty, Nat.cast_zero,
      Finset.sum_const_zero, Real.zero_rpow (one_div_pos.mpr (zero_lt_one.trans hq)).ne', zero_div]
      using hzero

end OneSided

open OneSided

/-- [PROVED] The critical kernel is a bounded nonnegative source kernel with unit diagonal. -/
theorem critical_sourceKernel : SourceKernel (tau pc) :=
  ⟨tau_nonneg pc, ⟨1, fun _ ⟨_, hx⟩ => hx ▸ measureReal_le_one⟩,
    by rw [tau_root]; exact zero_lt_one⟩

/-- [PROVED] Attainment and the identification with the capacity in `claim18`. -/
theorem onesided01_proved : onesided01 :=
  ⟨fun _ hk U _ => capacity_attained hk U,
    fun _ => by simp only [capacity, tauCapacity, Admissible, potential, and_assoc]⟩

/-- [PROVED] The critical kernel has the capacity-energy exponent `q - 1`. -/
theorem critical_capacityEnergy {q : ℝ} (hq : CriticalSummability q) :
    CapacityEnergy (tau pc) (q - 1) := by
  refine ⟨sourceLqNorm (tau pc) q ^ q, Real.rpow_pos_of_pos
    (sourceLqNorm_pos critical_sourceKernel hq.2.2) q, fun U _ μ hμ => ?_⟩
  obtain ⟨hs, he⟩ := potential_square_le (tau_nonneg _) hq.1.le (by linarith [hq.2.1]) hq.2.2 hμ.1
  refine ⟨hs, ?_⟩
  rw [show 1 + (q - 1) = q by ring]
  simpa only [hμ.2, mul_comm] using he

private abbrev SourceSite := Site dd
private abbrev SourceBond := SpreadBond dd 1
private abbrev SourceLabels := SpreadWgt dd 1
local notation "ℙ" => spreadLaw dd 1

open private tau_one critical_tau_not_summable exists_chi_eq from MSF10.Summability
open private chi_one_le tau_param_mono from MSF10.Subcritical

private theorem source_pc_pos : 0 < pc := by
  have hp : (0 : ℝ) < pTwo := by norm_num [pTwo]
  exact hp.trans pTwo_subcritical_proved.2

private theorem source_pc_lt_one {q : ℝ} (hq : CriticalSummability q) : pc < 1 := by
  by_contra! hpc
  have heq : pc = 1 := le_antisymm (spreadPc dd 1).property.2 hpc
  apply critical_tau_not_summable
  have hs := hq.2.2
  rw [heq] at hs ⊢
  exact hs.congr fun x => by rw [tau_one, Real.one_rpow]

/-- [PROVED] The subcritical susceptibility is finite and exceeds any prescribed bound
arbitrarily close to criticality. The finite-cut input is the one used in [9], lines 163–175. -/
theorem finiteSource_large_chi {a : ℝ} (ha : a < pc) (B : ℝ) :
    ∃ p ∈ Ioo (max 0 a) pc, Summable (tau p) ∧ B ≤ chi p := by
  let r := (max 0 a + pc) / 2
  have hr : r ∈ Ioo (max 0 a) pc := by
    have h := max_lt source_pc_pos ha
    exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  obtain ⟨p, hp, hχ⟩ := exists_chi_eq (t := max B (chi (max r pTwo) + 1)) (by
    refine le_trans ?_ (le_max_right _ _)
    have hpτ := subcritical_tau_summable (p := max r pTwo)
      ⟨(le_max_left _ _).trans_lt' ((le_max_left 0 a).trans_lt hr.1),
        max_lt hr.2 pTwo_subcritical_proved.2⟩
    have hmon := pTwo_subcritical_proved.1.tsum_le_tsum
      (tau_param_mono (le_max_right r pTwo)) hpτ
    dsimp only [chi] at *
    linarith)
  have hpτ := subcritical_tau_summable (p := p) ⟨(by norm_num [pTwo] : 0 < pTwo).trans_le hp.1, hp.2⟩
  have hrp : r < p := by
    by_contra! h
    have hrτ := subcritical_tau_summable (p := max r pTwo)
      ⟨(by norm_num [pTwo] : 0 < pTwo).trans_le (le_max_right _ _),
        max_lt hr.2 pTwo_subcritical_proved.2⟩
    have hle : chi p ≤ chi (max r pTwo) := hpτ.tsum_le_tsum
      (tau_param_mono (h.trans (le_max_left _ _))) hrτ
    have hge : chi (max r pTwo) + 1 ≤ chi p := hχ ▸ le_max_right _ _
    linarith
  exact ⟨p, ⟨hr.1.trans hrp, hp.2⟩, hpτ, hχ ▸ le_max_left _ _⟩

section NearestNeighbour

open private adj_sub from MSF10.OdeBlock
open private connectedIn edgesBetween from MSF.Highdim.StatementsA
open private finite_referenceExits from MSF.Highdim.ProofReferenceExits
open private spreadWeight_eq_label from MSF.Highdim.ProofForestLower

private theorem step_eq_add {d : ℕ} (x : Site d) (i : Fin d) :
    WP2.step x i = x + Pi.single i 1 := by
  ext j
  simp [WP2.step, Pi.single_apply, eq_comm]

private theorem wp2_adj_iff (x y : SourceSite) : WP2.adj x y ↔ spreadAdj 1 x y := by
  rw [adj_sub]
  change WP2.adj x y ↔ Subcritical.UnitStep (y - x)
  rw [unitStep_iff_signed]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, 1, Or.inl rfl, by rw [step_eq_add, add_sub_cancel_left]⟩
    · exact ⟨i, -1, Or.inr rfl, by rw [step_eq_add, sub_add_cancel_left, Pi.single_neg]⟩
  · rintro ⟨i, e, (rfl | rfl), he⟩
    · exact Or.inl ⟨i, by rw [step_eq_add, ← he, add_sub_cancel]⟩
    · exact Or.inr ⟨i, by rw [step_eq_add, ← neg_neg (1 : ℤ), Pi.single_neg, ← he]; abel⟩

private def nearestBond (e : WP2.Bond dd) : SourceBond :=
  ⟨s(e.1, WP2.step e.1 e.2), (wp2_adj_iff _ _).mp (Or.inl ⟨e.2, rfl⟩)⟩

private theorem nearestBond_injective : Function.Injective nearestBond := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have he : s(x, WP2.step x i) = s(y, WP2.step y j) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with ⟨rfl, hj⟩ | ⟨hxy, hyx⟩
  · have hij : i = j := by
      by_contra hne
      have h := congrFun hj i
      simp [WP2.step, hne] at h
    rw [hij]
  · have hi := congrFun hxy i
    have hj := congrFun hyx i
    simp only [WP2.step, ite_true] at hi hj
    split at hi <;> omega

private theorem nearestBond_surjective : Function.Surjective nearestBond := by
  rintro ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf x y =>
      change spreadAdj 1 x y at he
      rcases (wp2_adj_iff x y).mpr he with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨(x, i), rfl⟩
      · exact ⟨(y, i), Subtype.ext (Sym2.eq_swap ..)⟩

private def nearestBondEquiv : WP2.Bond dd ≃ SourceBond :=
  Equiv.ofBijective nearestBond ⟨nearestBond_injective, nearestBond_surjective⟩

private def nearestLabels : SourceLabels ≃ᵐ WP2.Wgt dd where
  toEquiv := (nearestBondEquiv.arrowCongr (Equiv.refl unitInterval)).symm
  measurable_toFun := Measurable.of_eval fun e => measurable_pi_apply (nearestBondEquiv e)
  measurable_invFun := Measurable.of_eval fun e => measurable_pi_apply (nearestBondEquiv.symm e)

private theorem nearestLabels_preserving : MeasurePreserving nearestLabels (ℙ) (WP2.law dd) :=
  ⟨nearestLabels.measurable, Measure.map_infinitePi_infinitePi_of_inj nearestBond_injective⟩

private theorem nearestWeight_eq (ω : SourceLabels) {x y : SourceSite} (h : WP2.adj x y) :
    WP2.weight (nearestLabels ω) x y = MSF.Highdim.spreadWeight ω x y := by
  rw [spreadWeight_eq_label ω ((wp2_adj_iff _ _).mp h)]
  unfold WP2.weight
  split_ifs with hxy hyx
  · change (ω (nearestBond (x, hxy.choose)) : ℝ) = _
    congr 2
    apply Subtype.ext
    simp only [nearestBond, hxy.choose_spec]
  · change (ω (nearestBond (y, hyx.choose)) : ℝ) = _
    congr 2
    apply Subtype.ext
    simp only [nearestBond, hyx.choose_spec, Sym2.eq_swap]
  · exact (h.elim hxy hyx).elim

private theorem nearestOpened_iff (ω : SourceLabels) (p : ℝ) (x y : SourceSite) :
    WP2.opened (nearestLabels ω) p x y ↔ spreadOpened ω p x y := by
  unfold WP2.opened spreadOpened
  constructor
  · exact fun ⟨ha, hp⟩ => ⟨(wp2_adj_iff x y).mp ha, (nearestWeight_eq ω ha) ▸ hp⟩
  · intro ⟨ha, hp⟩
    have hw := (wp2_adj_iff x y).mpr ha
    exact ⟨hw, (nearestWeight_eq ω hw).symm ▸ hp⟩

private theorem wp2_connectedIn_iff (A : Set SourceSite) {ok : SourceSite → SourceSite → Prop}
    (hAdj : ∀ a b, ok a b → WP2.adj a b) (x y : SourceSite) :
    WP2.connected A ok x y ↔ connectedIn A ok x y := by
  constructor
  · rintro ⟨w, hx, hy, hv, he⟩
    have hprefix (i : ℕ) (hi : i ≤ w.len) :
        Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ ok u v) x (w.atSite i) := by
      induction i with
      | zero => rw [hx]
      | succ i ih => exact (ih (by omega)).tail ⟨hv i (by omega), hv (i + 1) hi, (he i (by omega)).2⟩
    exact ⟨hx ▸ hv 0 (Nat.zero_le _), hy ▸ hv _ le_rfl, hy ▸ hprefix w.len le_rfl⟩
  · rintro ⟨hx, hy, hp⟩
    clear hy
    induction hp with
    | refl => exact ⟨⟨0, fun _ => x⟩, rfl, rfl, fun _ _ => hx, fun i h => (Nat.not_lt_zero i h).elim⟩
    | @tail a b _ hab ih =>
        obtain ⟨w, hxw, haw, hw, he⟩ := ih
        let w' : WP2.Walk dd := ⟨w.len + 1, fun i => if i ≤ w.len then w.atSite i else b⟩
        refine ⟨w', by simpa [w'] using hxw, by simp [w'], ?_, ?_⟩
        · intro i hi
          by_cases h : i ≤ w.len
          · simpa [w', h] using hw i h
          · simpa [w', h] using hab.2.1
        · intro i hi
          change i < w.len + 1 at hi
          by_cases h : i < w.len
          · simpa [w', h.le, Nat.succ_le_of_lt h] using he i h
          · have heq : i = w.len := by omega
            subst i
            simpa [w', haw] using And.intro (hAdj a b hab.2.2) hab.2.2

private theorem nearestConnected_iff (ω : SourceLabels) (η : SourceSite → SourceSite → ℝ)
    (A : Set SourceSite) (x y : SourceSite) :
    WP2.connected A (fun u v => WP2.opened (nearestLabels ω) (η u v) u v) x y ↔
      connectedIn A (fun u v => spreadOpened ω (η u v) u v) x y := by
  rw [wp2_connectedIn_iff A (fun _ _ h => h.1)]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  exact ⟨fun h => h.mono (fun a b ⟨ha, hb, h⟩ => ⟨ha, hb, (nearestOpened_iff ω (η a b) a b).mp h⟩) _ _,
    fun h => h.mono (fun a b ⟨ha, hb, h⟩ => ⟨ha, hb, (nearestOpened_iff ω (η a b) a b).mpr h⟩) _ _⟩

private theorem prefix_eq_visited (ω : WP2.Wgt dd) (n : ℕ) :
    (prefixSites ω (n + 1) : Set SourceSite) = WP2.visited ω univ 0 n := by
  induction n with
  | zero => simp [prefixSites, WP2.visited, WP2.primAt]
  | succ n ih =>
      simp only [prefixSites, Finset.range_add_one, Finset.image_insert, Finset.coe_insert,
        WP2.primAt, WP2.visited, WP2.primEdge] at ih ⊢
      rw [← ih]

private theorem prefix_next_outside (ω : WP2.Wgt dd) (n : ℕ) :
    WP2.primAt ω univ 0 (n + 1) ∉ prefixSites ω (n + 1) := by
  let W := prefixSites ω (n + 1)
  have hW : W.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let i : Fin dd := 0
  obtain ⟨x, hx, hmax⟩ := W.exists_max_image (fun x : SourceSite => x i) hW
  have hy : WP2.step x i ∉ W := by
    intro hy
    have hh := hmax (WP2.step x i) hy
    simp [WP2.step] at hh
  let exits := edgesBetween 1 (W : Set SourceSite) (W : Set SourceSite)ᶜ
  have hne : exits.Nonempty := ⟨(x, WP2.step x i), hx, hy,
    (wp2_adj_iff _ _).mp (Or.inl ⟨i, rfl⟩)⟩
  obtain ⟨uv, huv, hmin⟩ := exits.exists_min_image (fun e => WP2.weight ω e.1 e.2)
    (finite_referenceExits 1 W) hne
  have hex : ∃ e : SourceSite × SourceSite,
      (e.1 ∈ WP2.visited ω univ 0 n ∧ e.2 ∈ univ ∧ e.2 ∉ WP2.visited ω univ 0 n ∧ WP2.adj e.1 e.2) ∧
      ∀ e' : SourceSite × SourceSite,
        (e'.1 ∈ WP2.visited ω univ 0 n ∧ e'.2 ∈ univ ∧ e'.2 ∉ WP2.visited ω univ 0 n ∧ WP2.adj e'.1 e'.2) →
        WP2.weight ω e.1 e.2 ≤ WP2.weight ω e'.1 e'.2 := by
    rw [← prefix_eq_visited]
    exact ⟨uv, ⟨huv.1, mem_univ _, huv.2.1, (wp2_adj_iff _ _).mpr huv.2.2⟩,
      fun ev hev => hmin _ ⟨hev.1, hev.2.2.1, (wp2_adj_iff _ _).mp hev.2.2.2⟩⟩
  change (WP2.nextEdge ω univ (WP2.visited ω univ 0 n) 0).2 ∉ (prefixSites ω (n + 1) : Set SourceSite)
  rw [prefix_eq_visited]
  unfold WP2.nextEdge
  rw [dite_eq_left hex]
  exact hex.choose_spec.1.2.2.1

/-- [PROVED] The first `n` ordinary invasion sites are distinct, including the seed. -/
theorem prefixSites_card (ω : WP2.Wgt dd) (n : ℕ) : (prefixSites ω n).card = n := by
  induction n with
  | zero => simp [prefixSites]
  | succ n ih =>
      have h := show prefixSites ω (n + 1) = insert (WP2.primAt ω univ 0 n) (prefixSites ω n) by
        simp only [prefixSites, Finset.range_add_one, Finset.image_insert]
      rw [h, Finset.card_insert_of_notMem, ih]
      cases n with
      | zero => simp [prefixSites]
      | succ n => exact prefix_next_outside ω n

/-- [PROVED] The deterministic capacity bound on the precise prefix of `claim18`. -/
theorem prefix_tauCapacity_lower {q : ℝ} (hq : CriticalSummability q) :
    ∃ c : ℝ, 0 < c ∧ ∀ ω (n : ℕ), c * (n : ℝ) ^ (1 / q) ≤ tauCapacity (prefixSites ω n) := by
  refine ⟨(sourceLqNorm (tau pc) q)⁻¹, inv_pos.mpr (sourceLqNorm_pos critical_sourceKernel hq.2.2), ?_⟩
  intro ω n
  simpa only [prefixSites_card, onesided01_proved.2, div_eq_inv_mul] using
    capacity_card_lower critical_sourceKernel hq.1 hq.2.2 (prefixSites ω n)

end NearestNeighbour

section TreeGraph

open private spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private connectedIn from MSF.Highdim.StatementsA
open private volumeConfigWith volumeConfigWith_prob configProb_eq_bkProb connection connection_eq_tau
  connectionEvent from MSF10.OdeBlock
open private cutoffEvent cutoffEvent_upper cutoff_apart_subset certified certified_mono
  apart apart_mono junction_cover throughJunction witnessEvent openedBonds
  from MSF.Highdim.ProofTwoSoftSets
open private disjointOpen disjointOpen_le openBonds mem_openBonds
  from MSF.Highdim.ProofTargetDensity

private def sourceWitness (ρ : SourceBond → ℝ) (P : Finset SourceBond → Prop) : Set SourceLabels :=
  {ω | ∃ F, (∀ e ∈ F, (ω e : ℝ) ≤ ρ e) ∧ P F}

private theorem sourceWitness_preimage (ρ : SourceBond → ℝ) (F : Finset SourceBond)
    {P : Finset SourceBond → Prop} (hP : Monotone P) :
    volumeConfigWith F (fun e => ρ e.val) ⁻¹' cutoffEvent F P =
      {ω | ∃ I ⊆ F, (∀ e ∈ I, (ω e : ℝ) ≤ ρ e) ∧ P I} := by
  ext ω
  let O := (openBonds (volumeConfigWith F (fun e => ρ e.val) ω)).map (Function.Embedding.subtype _)
  have hO (e : SourceBond) : e ∈ O ↔ e ∈ F ∧ (ω e : ℝ) ≤ ρ e := by
    simp only [O, Finset.mem_map, mem_openBonds, volumeConfigWith, decide_eq_true_eq]
    exact ⟨fun ⟨i, hi, he⟩ => he ▸ ⟨i.property, hi⟩, fun ⟨he, ho⟩ => ⟨⟨e, he⟩, ho, rfl⟩⟩
  change P O ↔ _
  exact ⟨fun hp => ⟨O, fun e he => (hO e |>.mp he).1, fun e he => (hO e |>.mp he).2, hp⟩,
    fun ⟨I, hi, ho, hp⟩ => hP (fun e he => (hO e).mpr ⟨hi he, ho e he⟩) hp⟩

/-- [PROVED] The finite-cube BK inequality extends to finite open witnesses in the lattice. -/
private theorem sourceWitness_bk (ρ : SourceBond → ℝ) (hρ : ∀ e, ρ e ∈ Icc 0 1)
    {P Q : Finset SourceBond → Prop} (hP : Monotone P) (hQ : Monotone Q) :
    (ℙ).real (sourceWitness ρ (apart P Q)) ≤ (ℙ).real (sourceWitness ρ P) * (ℙ).real (sourceWitness ρ Q) := by
  let E (F : Finset SourceBond) := volumeConfigWith F (fun e => ρ e.val) ⁻¹' cutoffEvent F (apart P Q)
  have hE (F : Finset SourceBond) : E F =
      {ω | ∃ I ⊆ F, (∀ e ∈ I, (ω e : ℝ) ≤ ρ e) ∧ apart P Q I} :=
    sourceWitness_preimage ρ F (apart_mono P Q)
  have hUnion : sourceWitness ρ (apart P Q) = ⋃ F, E F := by
    ext ω
    simp only [mem_iUnion, hE, sourceWitness, mem_ofPred_eq]
    exact ⟨fun ⟨I, ho, hp⟩ => ⟨I, I, Subset.rfl, ho, hp⟩, fun ⟨_, I, _, ho, hp⟩ => ⟨I, ho, hp⟩⟩
  have hd : Monotone E := by
    intro I J hIJ
    rw [hE, hE]
    rintro ω ⟨K, hK, ho, hp⟩
    exact ⟨K, hK.trans hIJ, ho, hp⟩
  have hcut (F : Finset SourceBond) (A : Finset SourceBond → Prop) (hA : Monotone A) :
      (ℙ).real (volumeConfigWith F (fun e => ρ e.val) ⁻¹' cutoffEvent F A) ≤
        (ℙ).real (sourceWitness ρ A) := by
    rw [sourceWitness_preimage ρ F hA]
    exact measureReal_mono (fun _ ⟨I, _, ho, ha⟩ => ⟨I, ho, ha⟩)
  have hbound (F : Finset SourceBond) : (ℙ).real (E F) ≤
      (ℙ).real (sourceWitness ρ P) * (ℙ).real (sourceWitness ρ Q) := by
    let b (i : F) : unitInterval := ⟨ρ i.val, hρ i.val⟩
    let ν (i : F) := ProbabilityTheory.bernoulliMeasure true false (b i)
    let (i : F) : IsProbabilityMeasure (ν i) := by dsimp [ν]; infer_instance
    have hπ (A : Set (F → Bool)) : (Measure.pi ν).real A =
        (ℙ).real (volumeConfigWith F (fun e => ρ e.val) ⁻¹' A) := by
      rw [volumeConfigWith_prob _ (fun i => hρ i.val), configProb_eq_bkProb,
        measureReal_def, LatticeProb.measure_pi_toReal_eq_prob]
      simp [ν, b]
    refine (measureReal_mono (preimage_mono (cutoff_apart_subset (P := P) (Q := Q) F))).trans ?_
    rw [← hπ]
    refine (disjointOpen_le ν (cutoffEvent_upper F hP) (cutoffEvent_upper F hQ)).trans ?_
    rw [hπ, hπ]
    exact mul_le_mul (hcut F P hP) (hcut F Q hQ) measureReal_nonneg measureReal_nonneg
  let a := (ℙ).real (sourceWitness ρ P) * (ℙ).real (sourceWitness ρ Q)
  have ha : 0 ≤ a := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hle : ℙ (sourceWitness ρ (apart P Q)) ≤ ENNReal.ofReal a := by
    rw [hUnion, hd.directed_le.measure_iUnion]
    exact iSup_le fun F => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ℙ (E F))]
      exact ENNReal.ofReal_le_ofReal (hbound F)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal ha)

private def sourceOpened (ρ : SourceBond → ℝ) (ω : SourceLabels) (x y : SourceSite) : Prop :=
  ∃ h : spreadAdj 1 x y, (ω ⟨s(x, y), h⟩ : ℝ) ≤ ρ ⟨s(x, y), h⟩

private theorem sourceOpened_const (ω : SourceLabels) (p : ℝ) (x y : SourceSite) :
    sourceOpened (fun _ => p) ω x y ↔ spreadOpened ω p x y := by
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, by rwa [spreadWeight_eq_label ω h]⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, by rwa [spreadWeight_eq_label ω h] at hp⟩

private theorem sourceWitness_certified (ρ : SourceBond → ℝ) (W : Set SourceSite) (x y : SourceSite) :
    sourceWitness ρ (certified W x y) = {ω | connectedIn W (sourceOpened ρ ω) x y} := by
  ext ω
  constructor
  · rintro ⟨F, hF, hx, hy, hp⟩
    refine ⟨hx, hy, hp.mono (fun u v ⟨hu, hv, e, he, heq⟩ => ⟨hu, hv, ?_⟩) _ _⟩
    have ha : spreadAdj 1 u v := by
      have h := e.property
      rwa [heq] at h
    exact ⟨ha, by simpa only [← (Subtype.ext heq : e = ⟨s(u, v), ha⟩)] using hF e he⟩
  · rintro ⟨hx, hy, hp⟩
    have h : ∃ F : Finset SourceBond, (∀ e ∈ F, (ω e : ℝ) ≤ ρ e) ∧
        Relation.ReflTransGen (fun u v => u ∈ W ∧ v ∈ W ∧ ∃ e ∈ F, e.val = s(u, v)) x y := by
      clear hx hy
      induction hp with
      | refl => exact ⟨∅, by simp, .refl⟩
      | @tail u v _ hs ih =>
          obtain ⟨F, hF, h⟩ := ih
          obtain ⟨hu, hv, ha, ho⟩ := hs
          let e : SourceBond := ⟨s(u, v), ha⟩
          refine ⟨insert e F, ?_, ?_⟩
          · intro f hf
            rcases Finset.mem_insert.mp hf with rfl | hf
            · exact ho
            · exact hF f hf
          · exact (h.mono (fun _ _ ⟨ha, hb, f, hf, he⟩ =>
              ⟨ha, hb, f, Finset.mem_insert_of_mem hf, he⟩) _ _).tail
              ⟨hu, hv, e, Finset.mem_insert_self _ _, rfl⟩
    obtain ⟨F, hF, h⟩ := h
    exact ⟨F, hF, hx, hy, h⟩

private theorem sourceWitness_full (p : ℝ) (x y : SourceSite) :
    sourceWitness (fun _ => p) (certified univ x y) = connectionEvent p x y := by
  rw [sourceWitness_certified]
  ext ω
  simp only [connectedIn, connectionEvent, spreadCluster, mem_ofPred_eq, mem_univ, true_and,
    sourceOpened_const]

private theorem tau_le_one (p : ℝ) (x : SourceSite) : tau p x ≤ 1 := measureReal_le_one

private theorem tree_factor_summable {p : ℝ} (hp : Summable (tau p)) (x y z : SourceSite) :
    Summable (fun a => tau p (a - x) * (tau p (a - y) * tau p (a - z))) := by
  have hs := hp.comp_injective (i := fun a : SourceSite => a - x) (fun _ _ h => sub_left_inj.mp h)
  apply hs.of_nonneg_of_le
  · intro a
    exact mul_nonneg (tau_nonneg p (a - x)) (mul_nonneg (tau_nonneg p (a - y)) (tau_nonneg p (a - z)))
  · intro a
    apply mul_le_of_le_one_right (tau_nonneg p (a - x))
    exact (mul_le_of_le_one_left (tau_nonneg p (a - z)) (tau_le_one p (a - y))).trans (tau_le_one p (a - z))

/-- [PROVED] The subcritical three-point probability is bounded by the summed BK tree diagram. -/
theorem finiteSource_tree_graph (hpc : pc < 1) {p : ℝ} (hp : p ∈ Ioo 0 pc) (x y z : SourceSite) :
    (ℙ).real {ω | y ∈ spreadCluster ω p x ∧ z ∈ spreadCluster ω p x} ≤
      ∑' a, tau p (a - x) * (tau p (a - y) * tau p (a - z)) := by
  let E : Set SourceLabels := connectionEvent p x y ∩ connectionEvent p x z
  let A (a : SourceSite) := sourceWitness (fun _ => p)
    (apart (certified univ x a) (apart (certified univ a y) (certified univ a z)))
  let f (a : SourceSite) := tau p (a - x) * (tau p (a - y) * tau p (a - z))
  have hcover : E ⊆ ⋃ a, A a := by
    rintro ω ⟨hy, hz⟩
    let η : SourceLabels := fun e => if (ω e : ℝ) ≤ p then 0 else 1
    have hlabel (e : SourceBond) : (η e : ℝ) ≤ pc ↔ (ω e : ℝ) ≤ p := by
      by_cases he : (ω e : ℝ) ≤ p <;> simp [η, he, hpc.not_ge, source_pc_pos.le]
    have hopen (u v : SourceSite) : spreadOpened ω p u v ↔ spreadOpened η pc u v := by
      unfold spreadOpened
      refine and_congr_right fun ha => ?_
      rw [spreadWeight_eq_label ω ha, spreadWeight_eq_label η ha, hlabel]
    have hpath (w : SourceSite) (hw : ω ∈ connectionEvent p x w) :
        connectedIn univ (spreadOpened η pc) x w := by
      refine ⟨mem_univ _, mem_univ _, ?_⟩
      exact (show Relation.ReflTransGen (spreadOpened ω p) x w from hw).mono
        (fun u v h => ⟨mem_univ _, mem_univ _, (hopen u v).mp h⟩) _ _
    obtain ⟨a, ha⟩ := junction_cover (hpath y hy) (hpath z hz)
    obtain ⟨F, hF, h⟩ := ha
    exact mem_iUnion.mpr ⟨a, F, fun e he => (hlabel e).mp (hF e he), h⟩
  have hρ (_ : SourceBond) : p ∈ Icc 0 1 := ⟨hp.1.le, hp.2.le.trans hpc.le⟩
  have hdiag (a : SourceSite) : (ℙ).real (A a) ≤ f a := by
    refine (sourceWitness_bk (fun _ => p) hρ (certified_mono _ _ _) (apart_mono _ _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (sourceWitness_bk (fun _ => p) hρ
      (certified_mono _ _ _) (certified_mono _ _ _)) measureReal_nonneg).trans_eq ?_
    simp only [sourceWitness_full, f]
    change connection p x a * (connection p a y * connection p a z) = _
    rw [connection_eq_tau, connection_eq_tau, connection_eq_tau]
    rw [show y - a = -(a - y) by abel, show z - a = -(a - z) by abel, tau_even, tau_even]
  have hf (a : SourceSite) : 0 ≤ f a := mul_nonneg (tau_nonneg _ _) (mul_nonneg (tau_nonneg _ _) (tau_nonneg _ _))
  have hsum : Summable f := tree_factor_summable (subcritical_tau_summable hp) x y z
  have hle : ℙ E ≤ ENNReal.ofReal (∑' a, f a) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf hsum]
    refine ((measure_mono hcover).trans (measure_iUnion_le _)).trans (ENNReal.tsum_le_tsum fun a => ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top ℙ (A a))]
    exact ENNReal.ofReal_le_ofReal (hdiag a)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (tsum_nonneg hf))

end TreeGraph

section WeightedCluster

open private connection connection_eq_tau connectionEvent connectionEvent_measurable from MSF10.OdeBlock

/-- The mass assigned by a finite source to the ordinary cluster at `z`. -/
def finiteSource_clusterMass (p : ℝ) {U : Finset SourceSite} (μ : U → ℝ)
    (z : SourceSite) (ω : SourceLabels) : ℝ :=
  ∑ v : U, (connectionEvent p z v.val).indicator (fun _ => μ v) ω

private theorem integrable_clusterMass (p : ℝ) {U : Finset SourceSite} (μ : U → ℝ) (z : SourceSite)
    (ν : Measure SourceLabels) [IsFiniteMeasure ν] : Integrable (finiteSource_clusterMass p μ z) ν :=
  integrable_finsetSum Finset.univ fun v _ => (integrable_const (μ v)).indicator (connectionEvent_measurable p z v.val)

private theorem clusterMass_nonneg (p : ℝ) {U : Finset SourceSite} {μ : U → ℝ}
    (hμ : ∀ v, 0 ≤ μ v) (z : SourceSite) (ω : SourceLabels) : 0 ≤ finiteSource_clusterMass p μ z ω :=
  Finset.sum_nonneg fun v _ => Set.indicator_nonneg (fun _ _ => hμ v) _

private theorem square_clusterMass_eq (p : ℝ) {U : Finset SourceSite} (μ : U → ℝ) (z : SourceSite) :
    (fun ω => finiteSource_clusterMass p μ z ω ^ 2) = fun ω =>
      ∑ u : U, ∑ v : U, (connectionEvent p z u.val ∩ connectionEvent p z v.val).indicator
        (fun _ => μ u * μ v) ω := by
  funext ω
  simp only [finiteSource_clusterMass, pow_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : ω ∈ connectionEvent p z u.val <;> by_cases hv : ω ∈ connectionEvent p z v.val <;>
    simp [hu, hv, mul_comm (μ u) (μ v)]

private theorem integrable_clusterMass_sq (p : ℝ) {U : Finset SourceSite} (μ : U → ℝ) (z : SourceSite)
    (ν : Measure SourceLabels) [IsFiniteMeasure ν] :
    Integrable (fun ω => finiteSource_clusterMass p μ z ω ^ 2) ν := by
  rw [square_clusterMass_eq]
  exact integrable_finsetSum Finset.univ fun u _ => integrable_finsetSum Finset.univ fun v _ =>
    (integrable_const (μ u * μ v)).indicator
      ((connectionEvent_measurable p z u.val).inter (connectionEvent_measurable p z v.val))

/-- [PROVED] The expected weighted cluster mass is the subcritical source potential. -/
theorem finiteSource_clusterMass_integral (p : ℝ) {U : Finset SourceSite} (μ : U → ℝ) (z : SourceSite) :
    (∫ ω, finiteSource_clusterMass p μ z ω ∂(ℙ)) = potential (tau p) μ z := by
  simp only [finiteSource_clusterMass, potential]
  rw [integral_finsetSum _ (fun v _ => (integrable_const (μ v)).indicator (connectionEvent_measurable p z v.val))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_indicator_const _ (connectionEvent_measurable p z v.val), smul_eq_mul, ← connection,
    connection_eq_tau, show v.val - z = -(z - v.val) by abel, tau_even]

private theorem clusterMass_sq_integral (p : ℝ) {U : Finset SourceSite} (μ : U → ℝ) (z : SourceSite) :
    (∫ ω, finiteSource_clusterMass p μ z ω ^ 2 ∂(ℙ)) =
      ∑ u : U, ∑ v : U, (ℙ).real (connectionEvent p z u.val ∩ connectionEvent p z v.val) * (μ u * μ v) := by
  rw [square_clusterMass_eq]
  have h (u v : U) : MeasurableSet (connectionEvent p z u.val ∩ connectionEvent p z v.val) :=
    (connectionEvent_measurable p z u.val).inter (connectionEvent_measurable p z v.val)
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum Finset.univ fun v _ =>
    (integrable_const (μ u * μ v)).indicator (h u v))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ (fun v _ => (integrable_const (μ u * μ v)).indicator (h u v))]
  exact Finset.sum_congr rfl fun v _ => integral_indicator_const _ (h u v)

private theorem clusterMass_sq_le_tree (hpc : pc < 1) {p : ℝ} (hp : p ∈ Ioo 0 pc)
    {U : Finset SourceSite} {μ : U → ℝ} (hμ : ∀ z, 0 ≤ μ z) (z : SourceSite) :
    (∫ ω, finiteSource_clusterMass p μ z ω ^ 2 ∂(ℙ)) ≤
      ∑' a, tau p (a - z) * potential (tau p) μ a ^ 2 := by
  let g (u v : U) (a : SourceSite) := (tau p (a - z) * (tau p (a - u.val) * tau p (a - v.val))) * (μ u * μ v)
  have hgs (u v : U) : Summable (g u v) := (tree_factor_summable (subcritical_tau_summable hp) z u.val v.val).mul_right _
  have htree (u v : U) : (ℙ).real (connectionEvent p z u.val ∩ connectionEvent p z v.val) * (μ u * μ v) ≤
      ∑' a, g u v a := by
    rw [show (∑' a, g u v a) = (∑' a, tau p (a - z) * (tau p (a - u.val) * tau p (a - v.val))) * (μ u * μ v) from tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (finiteSource_tree_graph hpc hp z u.val v.val) (mul_nonneg (hμ u) (hμ v))
  have hsum (a : SourceSite) : (∑ u : U, ∑ v : U, g u v a) = tau p (a - z) * potential (tau p) μ a ^ 2 := by
    simp only [potential, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by dsimp [g]; ring
  calc
    _ = _ := clusterMass_sq_integral p μ z
    _ ≤ ∑ u : U, ∑ v : U, ∑' a, g u v a := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => htree u v
    _ = _ := by
      simp_rw [← Summable.tsum_finsetSum (fun v _ => hgs _ v)]
      rw [← Summable.tsum_finsetSum (fun u _ => summable_sum fun v _ => hgs u v)]
      simp_rw [hsum]

/-- [PROVED] The summed BK tree bound for the weighted cluster in [9], lines 134–141. -/
theorem finiteSource_clusterMass_second_moment {q p : ℝ} (hq : CriticalSummability q)
    (hp : p ∈ Ioo 0 pc) {U : Finset SourceSite} {μ : U → ℝ} (hμ : Admissible (tau pc) μ) :
    Summable (fun z => ∫ ω, finiteSource_clusterMass p μ z ω ^ 2 ∂(ℙ)) ∧
      (∑' z, ∫ ω, finiteSource_clusterMass p μ z ω ^ 2 ∂(ℙ)) ≤
        chi p * ((∑ v : U, μ v) ^ q * sourceLqNorm (tau pc) q ^ q) := by
  let H := potential (tau p) μ
  have hH (a : SourceSite) : 0 ≤ H a := potential_nonneg (tau_nonneg p) hμ.1 a
  have hcomp (a : SourceSite) : H a ≤ potential (tau pc) μ a :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (tau_param_mono hp.2.le _) (hμ.1 v)
  have hsq (a : SourceSite) : H a ^ 2 ≤ potential (tau pc) μ a ^ 2 := pow_le_pow_left₀ (hH a) (hcomp a) _
  obtain ⟨hs, he⟩ := potential_square_le (tau_nonneg pc) hq.1.le (by linarith [hq.2.1]) hq.2.2 hμ
  have hHs : Summable (fun a => H a ^ 2) := hs.of_nonneg_of_le (fun a => sq_nonneg (H a)) hsq
  have hpτ := subcritical_tau_summable hp
  let g (z a : SourceSite) := tau p (a - z) * H a ^ 2
  have hg (z : SourceSite) : Summable (g z) := by
    refine hHs.of_nonneg_of_le (fun a => mul_nonneg (tau_nonneg p (a - z)) (sq_nonneg (H a))) ?_
    exact fun a => mul_le_of_le_one_left (sq_nonneg (H a)) (tau_le_one p (a - z))
  let I (z : SourceSite) : ℝ := ∫ ω, finiteSource_clusterMass p μ z ω ^ 2 ∂(ℙ)
  have hI (z : SourceSite) : 0 ≤ I z := integral_nonneg fun _ => sq_nonneg _
  have htree (z : SourceSite) : I z ≤ ∑' a, g z a :=
    clusterMass_sq_le_tree (source_pc_lt_one hq) hp hμ.1 z
  have hχ : 0 ≤ chi p := tsum_nonneg (tau_nonneg p)
  have hsum (S : Finset SourceSite) : (∑ z ∈ S, I z) ≤
      chi p * ((∑ v : U, μ v) ^ q * sourceLqNorm (tau pc) q ^ q) := by
    have hsum_s : Summable (fun a => ∑ z ∈ S, g z a) := summable_sum fun z _ => hg z
    have hpoint (a : SourceSite) : (∑ z ∈ S, g z a) ≤ chi p * H a ^ 2 := by
      simp only [g, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (H a))
      have h := hpτ.comp_injective (i := fun z : SourceSite => a - z) (fun _ _ h => sub_right_inj.mp h)
      exact (h.sum_le_tsum S (fun z _ => tau_nonneg p (a - z))).trans_eq ((Equiv.subLeft a).tsum_eq (tau p))
    calc
      _ ≤ ∑ z ∈ S, ∑' a, g z a := Finset.sum_le_sum fun z _ => htree z
      _ = ∑' a, ∑ z ∈ S, g z a := (Summable.tsum_finsetSum (fun z _ => hg z)).symm
      _ ≤ ∑' a, chi p * H a ^ 2 := hsum_s.tsum_le_tsum hpoint (hHs.mul_left (chi p))
      _ = chi p * ∑' a, H a ^ 2 := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hHs.tsum_le_tsum hsq hs).trans he) hχ
  have hIs := summable_of_sum_le hI hsum
  exact ⟨hIs, hIs.tsum_le_of_sum_le hsum⟩

end WeightedCluster

section SourceFlux

open private connectedIn edgesBetween from MSF.Highdim.StatementsA
open private finite_referenceExits from MSF.Highdim.ProofReferenceExits
open private cubeBonds labelInfo labelInfo_le labelInfo_union measurableSet_labelInfo markEvent markEvent_info
  markEvent_real measurable_reachable measurable_spreadOpened spreadLaw_real_inter spreadWeight_eq_label
  spreadOpened_symm from MSF.Highdim.ProofForestLower
open private last_departure from MSF.Highdim.ProofLocal
open private insideEvent insideEvent_info connection_eq_tau connection from MSF10.OdeBlock

private def sourceDensityAt (U : Finset SourceSite) (δ p : ℝ) (u v : SourceSite) : ℝ :=
  if u ∈ U ∧ v ∈ U then 0 else if u ∈ U ∨ v ∈ U then δ else p

private theorem sourceDensityAt_bounds (U : Finset SourceSite) {δ p : ℝ} (hδ : 0 ≤ δ)
    (hδp : δ ≤ p) (u v : SourceSite) : 0 ≤ sourceDensityAt U δ p u v ∧ sourceDensityAt U δ p u v ≤ p := by
  unfold sourceDensityAt
  split_ifs
  · exact ⟨le_rfl, hδ.trans hδp⟩
  · exact ⟨hδ, hδp⟩
  · exact ⟨hδ.trans hδp, le_rfl⟩

private def regionCluster (A S : Set SourceSite) (ρ : SourceSite → SourceSite → ℝ)
    (ω : SourceLabels) : Set SourceSite :=
  {y | ∃ x ∈ S, connectedIn A (fun u v => spreadOpened ω (ρ u v) u v) x y}

private theorem regionCluster_subset (A S : Set SourceSite) (ρ : SourceSite → SourceSite → ℝ)
    (ω : SourceLabels) : regionCluster A S ρ ω ⊆ A :=
  fun _ ⟨_, _, _, hy, _⟩ => hy

private def regionClusterSlice (A S : Set SourceSite) (ρ : SourceSite → SourceSite → ℝ)
    (K : Finset SourceSite) : Set SourceLabels :=
  {ω | regionCluster A S ρ ω = (K : Set SourceSite)}

private def regionClusterLabels (A : Set SourceSite) (K : Finset SourceSite) : Set SourceBond :=
  {e | (∀ z ∈ e.val, z ∈ A) ∧ ∃ x ∈ e.val, x ∈ K}

private theorem measurable_regionCluster (A S : Set SourceSite) (ρ : SourceSite → SourceSite → ℝ)
    (y : SourceSite) : MeasurableSet {ω | y ∈ regionCluster A S ρ ω} :=
  (Measurable.exists fun _ => measurable_const.and (measurable_const.and (measurable_const.and
    (measurable_reachable (fun u v => measurable_const.and (measurable_const.and
      (measurable_spreadOpened (ρ u v) u v))) _ y)))).setOf

private theorem regionClusterSlice_info (A S : Set SourceSite) (ρ : SourceSite → SourceSite → ℝ)
    (K : Finset SourceSite) :
    MeasurableSet[labelInfo (regionClusterLabels A K)] (regionClusterSlice A S ρ K) := by
  have hmeas : MeasurableSet (regionClusterSlice A S ρ K) := by
    simp only [regionClusterSlice, Set.ext_iff]
    exact (Measurable.forall fun y => (measurableSet_setOfPred.mp (measurable_regionCluster A S ρ y)).iff
      measurable_const).setOf
  refine measurableSet_labelInfo hmeas ?_
  intro ω η hEq hω
  change regionCluster A S ρ ω = (K : Set SourceSite) at hω
  let step (ξ : SourceLabels) (u v : SourceSite) := u ∈ A ∧ v ∈ A ∧ spreadOpened ξ (ρ u v) u v
  have hagree {u v : SourceSite} (huK : u ∈ K) (hu : u ∈ A) (hv : v ∈ A) :
      spreadOpened ω (ρ u v) u v ↔ spreadOpened η (ρ u v) u v := by
    refine and_congr_right fun ha => ?_
    have he : (⟨s(u, v), ha⟩ : SourceBond) ∈ regionClusterLabels A K := by
      refine ⟨?_, u, Sym2.mem_mk_left u v, huK⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hu
      · exact hv
    rw [spreadWeight_eq_label ω ha, spreadWeight_eq_label η ha, hEq he]
  have hforward {x y : SourceSite} (hx : x ∈ S) (hxA : x ∈ A)
      (hp : Relation.ReflTransGen (step ω) x y) : Relation.ReflTransGen (step η) x y := by
    induction hp with
    | refl => exact .refl
    | @tail u v hup huv ih =>
        have hu : u ∈ regionCluster A S ρ ω := ⟨x, hx, hxA, huv.1, hup⟩
        have huK : u ∈ (K : Set SourceSite) := hω ▸ hu
        exact ih.tail ⟨huv.1, huv.2.1, (hagree huK huv.1 huv.2.1).mp huv.2.2⟩
  have hbackward {x y : SourceSite} (hx : x ∈ S) (hxA : x ∈ A)
      (hp : Relation.ReflTransGen (step η) x y) : Relation.ReflTransGen (step ω) x y := by
    induction hp with
    | refl => exact .refl
    | @tail u v _ huv ih =>
        have hu : u ∈ regionCluster A S ρ ω := ⟨x, hx, hxA, huv.1, ih⟩
        have huK : u ∈ (K : Set SourceSite) := hω ▸ hu
        exact ih.tail ⟨huv.1, huv.2.1, (hagree huK huv.1 huv.2.1).mpr huv.2.2⟩
  change regionCluster A S ρ η = (K : Set SourceSite)
  rw [← hω]
  ext y
  exact ⟨fun ⟨x, hx, hxA, hy, hp⟩ => ⟨x, hx, hxA, hy, hbackward hx hxA hp⟩,
    fun ⟨x, hx, hxA, hy, hp⟩ => ⟨x, hx, hxA, hy, hforward hx hxA hp⟩⟩

private theorem regionClusterSlice_exit_le {A S : Set SourceSite} {ρ : SourceSite → SourceSite → ℝ}
    {K : Finset SourceSite} {u v z : SourceSite} {r p : ℝ} (hu : u ∈ K) (hv : v ∉ A)
    (ha : spreadAdj 1 u v) (hr : r ∈ Icc 0 1) :
    (ℙ).real (regionClusterSlice A S ρ K ∩ ({ω | spreadOpened ω r u v} ∩ insideEvent (K : Set SourceSite)ᶜ p v z)) ≤
      (ℙ).real (regionClusterSlice A S ρ K) * r * tau p (z - v) := by
  let e : SourceBond := ⟨s(u, v), ha⟩
  let E := regionClusterLabels A K
  let F := cubeBonds 1 (K : Set SourceSite)ᶜ
  let V := markEvent ({e} : Finset SourceBond) ⟨r, hr⟩
  let B := insideEvent (K : Set SourceSite)ᶜ p v z
  have hOpen : {ω | spreadOpened ω r u v} = V := by
    ext ω
    simp [V, markEvent, spreadOpened, ha, spreadWeight_eq_label ω ha, e]
    rfl
  have hEF : Disjoint E F := Set.disjoint_left.mpr fun _ he hf => by
    obtain ⟨a, hae, haK⟩ := he.2
    exact (hf a hae) haK
  have heE : e ∉ E := fun he => hv (he.1 v (Sym2.mem_mk_right u v))
  have heF : e ∉ F := fun he => (he u (Sym2.mem_mk_left u v)) hu
  have hV : MeasurableSet[labelInfo ({e} : Set SourceBond)] V := by
    rw [← Finset.coe_singleton]
    exact markEvent_info {e} ⟨r, hr⟩
  have hB : MeasurableSet[labelInfo F] B := insideEvent_info _ _ _ _
  have hVB : MeasurableSet[labelInfo ({e} ∪ F)] (V ∩ B) := by
    rw [labelInfo_union]
    exact ((le_sup_left : labelInfo ({e} : Set SourceBond) ≤ _) _ hV).inter ((le_sup_right : labelInfo F ≤ _) _ hB)
  have hProb : (ℙ).real V = r := by
    change (ℙ).real (markEvent {e} ⟨r, hr⟩) = ((⟨r, hr⟩ : unitInterval) : ℝ)
    rw [markEvent_real]
    simp
  have hDis : Disjoint E ({e} ∪ F) := disjoint_union_right.mpr ⟨Set.disjoint_singleton_right.mpr heE, hEF⟩
  rw [hOpen, spreadLaw_real_inter hDis (regionClusterSlice_info A S ρ K) hVB,
    spreadLaw_real_inter (Set.disjoint_singleton_left.mpr heF) hV hB, hProb, ← mul_assoc, ← connection_eq_tau]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ h => h.2.2.mono
    (fun _ _ h' => h'.2.2) v z)) (mul_nonneg measureReal_nonneg hr.1)

private abbrev SourceExit (W : Finset SourceSite) :=
  ↥(edgesBetween 1 (W : Set SourceSite) (W : Set SourceSite)ᶜ)

private def spreadSourceFlux (U W : Finset SourceSite) (δ : ℝ) : ℝ :=
  ∑' e : SourceExit W,
    (ℙ).real {ω | e.val.1 ∈ regionCluster W U (sourceDensityAt U δ pc) ω} *
      sourceDensityAt U δ pc e.val.1 e.val.2

/-- [PROVED] The subcritical source connection has the first-exit upper bound through a finite set. -/
private theorem finiteSource_first_exit {U W : Finset SourceSite} (hUW : U ⊆ W)
    {δ p : ℝ} (hδ : 0 ≤ δ) (hδp : δ ≤ p) (hp : p ≤ pc) {z : SourceSite} (hz : z ∉ W) :
    (ℙ).real {ω | z ∈ regionCluster univ U (sourceDensityAt U δ p) ω} ≤
      ∑' e : SourceExit W, (ℙ).real {ω | e.val.1 ∈ regionCluster W U (sourceDensityAt U δ pc) ω} *
        sourceDensityAt U δ pc e.val.1 e.val.2 * tau p (z - e.val.2) := by
  let ρ := sourceDensityAt U δ p
  let ρc := sourceDensityAt U δ pc
  have hρ (u v : SourceSite) : ρ u v ≤ ρc u v := by
    unfold ρ ρc sourceDensityAt
    split_ifs <;> first | exact le_rfl | exact hp
  let hFinite : Fintype (SourceExit W) := (finite_referenceExits 1 W).fintype
  let slices (e : SourceExit W) := W.powerset.filter fun K => e.val.1 ∈ K
  let F (e : SourceExit W) (K : Finset SourceSite) := regionClusterSlice W U ρ K ∩
    ({ω | spreadOpened ω (ρ e.val.1 e.val.2) e.val.1 e.val.2} ∩ insideEvent (K : Set SourceSite)ᶜ p e.val.2 z)
  let B (e : SourceExit W) := ⋃ K ∈ slices e, F e K
  have hCover : {ω | z ∈ regionCluster univ U ρ ω} ⊆ ⋃ e : SourceExit W, B e := by
    rintro ω ⟨x, hx, _, _, hPath⟩
    let C := regionCluster W U ρ ω
    have hxC : x ∈ C := ⟨x, hx, hUW hx, hUW hx, .refl⟩
    have hzC : z ∉ C := fun h => hz (regionCluster_subset W U ρ ω h)
    obtain ⟨u, hu, v, hv, huv, hSuffix⟩ :=
      last_departure (Q := univ) (S := C) hPath hxC ⟨mem_univ _, hzC⟩
    obtain ⟨y, hy, hyW, huW, hPrefix⟩ := hu.1
    have hvW : v ∉ W := fun h => hv.2 ⟨y, hy, hyW, h, hPrefix.tail ⟨huW, h, huv⟩⟩
    let e : SourceExit W := ⟨(u, v), huW, hvW, huv.1⟩
    let K := W.filter (· ∈ C)
    have hK : (K : Set SourceSite) = C := by
      ext y
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨regionCluster_subset W U ρ ω h, h⟩⟩
    have huK : u ∈ (K : Set SourceSite) := hK.symm ▸ hu.1
    have hSlice : K ∈ slices e := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), huK⟩
    refine mem_iUnion.mpr ⟨e, mem_iUnion₂.mpr ⟨K, hSlice, hK.symm, huv, ?_⟩⟩
    change connectedIn (K : Set SourceSite)ᶜ (spreadOpened ω p) v z
    rw [hK]
    refine ⟨hv.2, hzC, hSuffix.mono ?_ _ _⟩
    rintro s t ⟨hs, ht, hOpen⟩
    exact ⟨hs.2, ht.2, hOpen.1, hOpen.2.trans (sourceDensityAt_bounds U hδ hδp _ _).2⟩
  rw [tsum_fintype]
  refine (measureReal_mono hCover).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  refine Finset.sum_le_sum fun e _ => ?_
  have hMass : (∑ K ∈ slices e, (ℙ).real (regionClusterSlice W U ρ K)) ≤
      (ℙ).real {ω | e.val.1 ∈ regionCluster W U ρc ω} := by
    have hDis : (↑(slices e) : Set (Finset SourceSite)).PairwiseDisjoint (regionClusterSlice W U ρ) := by
      intro K _ L _ hne
      refine Set.disjoint_left.mpr fun ω hK hL => hne (Finset.coe_injective ?_)
      exact (show regionCluster W U ρ ω = (K : Set SourceSite) from hK).symm.trans hL
    rw [← measureReal_biUnion_finset hDis (fun K _ =>
      labelInfo_le _ _ (regionClusterSlice_info W U ρ K))]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    obtain ⟨K, hK, hslice⟩ := mem_iUnion₂.mp hω
    have hmem : e.val.1 ∈ regionCluster W U ρ ω := (show regionCluster W U ρ ω = (K : Set SourceSite) from hslice).symm ▸
      (Finset.mem_filter.mp hK).2
    obtain ⟨a, ha, haW, heW, hPath⟩ := hmem
    exact ⟨a, ha, haW, heW, hPath.mono (fun s t ⟨hs, ht, he⟩ => ⟨hs, ht, he.1, he.2.trans (hρ s t)⟩) _ _⟩
  have hdens := sourceDensityAt_bounds U hδ hδp e.val.1 e.val.2
  have hcrit := sourceDensityAt_bounds U hδ (hδp.trans hp) e.val.1 e.val.2
  calc
    (ℙ).real (B e) ≤ ∑ K ∈ slices e, (ℙ).real (F e K) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ K ∈ slices e, (ℙ).real (regionClusterSlice W U ρ K) * ρc e.val.1 e.val.2 * tau p (z - e.val.2) := by
      refine Finset.sum_le_sum fun K hK => ?_
      refine (regionClusterSlice_exit_le (Finset.mem_filter.mp hK).2 e.property.2.1 e.property.2.2
        ⟨hdens.1, hdens.2.trans (hp.trans (spreadPc dd 1).property.2)⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ _ _) measureReal_nonneg) (tau_nonneg _ _)
    _ = (∑ K ∈ slices e, (ℙ).real (regionClusterSlice W U ρ K)) * ρc e.val.1 e.val.2 * tau p (z - e.val.2) := by
      simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass hcrit.1) (tau_nonneg _ _)

open private contactBonds contactPairs contactBond contactBond_across contactBonds_card mem_contactPairs
  from MSF.Highdim.ProofForestLower
open private connectionEvent connectionEvent_measurable cluster_finite_ae from MSF10.OdeBlock

private abbrev OffSource (U : Finset SourceSite) := (U : Set SourceSite)ᶜ
private abbrev ExteriorCluster (U : Finset SourceSite) := {K : Finset SourceSite // (K : Set SourceSite) ⊆ OffSource U}
private abbrev ExteriorSite (U : Finset SourceSite) := ↥(OffSource U)

private def exteriorSlice (U : Finset SourceSite) (p : ℝ) (z : ExteriorSite U)
    (K : ExteriorCluster U) : Set SourceLabels :=
  regionClusterSlice (OffSource U) {z.val} (fun _ _ => p) K.val

private theorem exteriorSlice_info (U : Finset SourceSite) (p : ℝ) (z : ExteriorSite U)
    (K : ExteriorCluster U) : MeasurableSet[labelInfo (regionClusterLabels (OffSource U) K.val)]
      (exteriorSlice U p z K) := regionClusterSlice_info _ _ _ _

private theorem exteriorSlice_measurable (U : Finset SourceSite) (p : ℝ) (z : ExteriorSite U)
    (K : ExteriorCluster U) : MeasurableSet (exteriorSlice U p z K) :=
  labelInfo_le _ _ (exteriorSlice_info U p z K)

private theorem exteriorSlice_disjoint (U : Finset SourceSite) (p : ℝ) (z : ExteriorSite U) :
    Pairwise (fun K L => Disjoint (exteriorSlice U p z K) (exteriorSlice U p z L)) := by
  intro K L hne
  refine Set.disjoint_left.mpr fun ω hK hL => hne (Subtype.ext (Finset.coe_injective ?_))
  exact (show regionCluster (OffSource U) {z.val} (fun _ _ => p) ω = (K.val : Set SourceSite) from hK).symm.trans hL

private theorem hasSum_exteriorSlices (U : Finset SourceSite) {p : ℝ} (hp : Summable (tau p))
    (z : ExteriorSite U) {f : SourceLabels → ℝ} (hf : Integrable f (ℙ)) :
    HasSum (fun K : ExteriorCluster U => ∫ ω in exteriorSlice U p z K, f ω ∂(ℙ)) (∫ ω, f ω ∂(ℙ)) := by
  have hcover : (⋃ K : ExteriorCluster U, exteriorSlice U p z K) =ᵐ[(ℙ)] (univ : Set SourceLabels) := by
    filter_upwards [cluster_finite_ae hp] with ω hω
    apply propext
    refine iff_of_true ?_ (mem_univ _)
    let C := regionCluster (OffSource U) {z.val} (fun _ _ => p) ω
    have hC : C ⊆ spreadCluster ω p z.val := by
      rintro y ⟨x, rfl, hx, hy, hPath⟩
      exact hPath.mono (fun _ _ h => h.2.2) _ _
    have hfin := (hω z.val).subset hC
    let K : ExteriorCluster U := ⟨hfin.toFinset, by
      rw [hfin.coe_toFinset]
      exact regionCluster_subset _ _ _ _⟩
    exact mem_iUnion.mpr ⟨K, hfin.coe_toFinset.symm⟩
  have h := hasSum_integral_iUnion (exteriorSlice_measurable U p z) (exteriorSlice_disjoint U p z) hf.integrableOn
  rw [Measure.restrict_congr_set hcover, Measure.restrict_univ] at h
  exact h

private theorem exteriorSlice_mass_le_count {U : Finset SourceSite} {p : ℝ} (hp : p ∈ Icc 0 1)
    {μ : U → ℝ} (hμ : Admissible (tau pc) μ) (hpc : p ≤ pc)
    (z : ExteriorSite U) (K : ExteriorCluster U) :
    (∫ ω in exteriorSlice U p z K, finiteSource_clusterMass p μ z.val ω ∂(ℙ)) ≤
      (ℙ).real (exteriorSlice U p z K) * (contactBonds 1 K.val U).card := by
  let A := exteriorSlice U p z K
  let E := contactPairs 1 K.val U
  have hKU : Disjoint K.val U := Finset.disjoint_left.mpr fun x hx hxU => K.property hx hxU
  have hcover (u : U) : A ∩ connectionEvent p z.val u.val ⊆ ⋃ e : E,
      A ∩ ({ω | spreadOpened ω p e.val.1 e.val.2} ∩ insideEvent (K.val : Set SourceSite)ᶜ p e.val.2 u.val) := by
    rintro ω ⟨hK, hPath⟩
    change regionCluster (OffSource U) {z.val} (fun _ _ => p) ω = (K.val : Set SourceSite) at hK
    have hzK : z.val ∈ (K.val : Set SourceSite) := hK ▸
      (show z.val ∈ regionCluster (OffSource U) {z.val} (fun _ _ => p) ω from
        ⟨z.val, rfl, z.property, z.property, .refl⟩)
    have hpath : Relation.ReflTransGen (fun a b : SourceSite => a ∈ (univ : Set SourceSite) ∧
        b ∈ (univ : Set SourceSite) ∧ spreadOpened ω p a b) z.val u.val :=
      (show Relation.ReflTransGen (spreadOpened ω p) z.val u.val from hPath).mono
        (fun _ _ h => ⟨mem_univ _, mem_univ _, h⟩) _ _
    have huK : u.val ∉ (K.val : Set SourceSite) := fun h => K.property h u.property
    obtain ⟨a, ha, b, hb, hab, hs⟩ :=
      last_departure (Q := univ) (S := (K.val : Set SourceSite)) hpath hzK ⟨mem_univ _, huK⟩
    have hca : a ∈ regionCluster (OffSource U) {z.val} (fun _ _ => p) ω := hK.symm ▸ ha.1
    obtain ⟨x, hx, hxA, haA, hPrefix⟩ := hca
    have hbU : b ∈ U := by
      by_contra hbU
      exact hb.2 (hK ▸ (show b ∈ regionCluster (OffSource U) {z.val} (fun _ _ => p) ω from
        ⟨x, hx, hxA, hbU, hPrefix.tail ⟨haA, hbU, hab⟩⟩))
    let e : E := ⟨(a, b), mem_contactPairs.mpr ⟨ha.1, hbU, hab.1⟩⟩
    exact mem_iUnion.mpr ⟨e, hK, hab, hb.2, huK, hs.mono (fun _ _ h => ⟨h.1.2, h.2.1.2, h.2.2⟩) _ _⟩
  have hconn (u : U) : (ℙ).real (A ∩ connectionEvent p z.val u.val) ≤
      ∑ e : E, (ℙ).real A * p * tau p (u.val - e.val.2) := by
    refine (measureReal_mono (hcover u)).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    refine Finset.sum_le_sum fun e _ => ?_
    have he := mem_contactPairs.mp e.property
    exact regionClusterSlice_exit_le he.1 (fun h => h he.2.1) he.2.2 hp
  have hP (w : SourceSite) : potential (tau p) μ w ≤ 1 :=
    (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (tau_param_mono hpc _) (hμ.1 v)).trans (hμ.2 w)
  simp only [finiteSource_clusterMass]
  rw [integral_finsetSum _ (fun u _ => (integrable_const (μ u)).indicator (connectionEvent_measurable p z.val u.val))]
  calc
    _ = ∑ u : U, (ℙ).real (A ∩ connectionEvent p z.val u.val) * μ u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_indicator_const _ (connectionEvent_measurable p z.val u.val), smul_eq_mul,
        measureReal_restrict_apply (connectionEvent_measurable p z.val u.val), inter_comm]
    _ ≤ ∑ u : U, (∑ e : E, (ℙ).real A * p * tau p (u.val - e.val.2)) * μ u :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hconn u) (hμ.1 u)
    _ = ∑ e : E, (ℙ).real A * p * potential (tau p) μ e.val.2 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [potential, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show (u.val - e.val.2) = -(e.val.2 - u.val) by abel, tau_even, mul_assoc]
    _ ≤ ∑ _ : E, (ℙ).real A := Finset.sum_le_sum fun e _ =>
      (mul_le_of_le_one_right (mul_nonneg measureReal_nonneg hp.1) (hP e.val.2)).trans
        (mul_le_of_le_one_right measureReal_nonneg hp.2)
    _ = _ := by rw [contactBonds_card hKU]; simp [E, A, mul_comm]

private def exteriorMarked (U : Finset SourceSite) (δ : unitInterval) (p : ℝ)
    (z : ExteriorSite U) (K : ExteriorCluster U) : Set SourceLabels :=
  exteriorSlice U p z K ∩ markEvent (contactBonds 1 K.val U) δ

private theorem exteriorMarked_probability (U : Finset SourceSite) (δ : unitInterval) (p : ℝ)
    (z : ExteriorSite U) (K : ExteriorCluster U) :
    (ℙ).real (exteriorMarked U δ p z K) = (ℙ).real (exteriorSlice U p z K) *
      (1 - (1 - (δ : ℝ)) ^ (contactBonds 1 K.val U).card) := by
  have hdis : Disjoint (regionClusterLabels (OffSource U) K.val) (↑(contactBonds 1 K.val U) : Set SourceBond) := by
    refine Set.disjoint_left.mpr fun e he hm => ?_
    obtain ⟨_, ⟨v, hv, hvU⟩⟩ := contactBond_across hm
    exact (he.1 v hv) hvU
  rw [exteriorMarked, spreadLaw_real_inter hdis (exteriorSlice_info U p z K) (markEvent_info _ _), markEvent_real]

private theorem exteriorMarked_subset (U : Finset SourceSite) (δ : unitInterval) (p : ℝ)
    (z : ExteriorSite U) (K : ExteriorCluster U) :
    exteriorMarked U δ p z K ⊆ {ω | z.val ∈ regionCluster univ U (sourceDensityAt U δ p) ω} := by
  rintro ω ⟨hK, hmark⟩
  obtain ⟨e, he, hopen⟩ := hmark
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (show e ∈ (contactPairs 1 K.val U).attach.image contactBond from he)
  obtain ⟨ha, hb, hf⟩ := mem_contactPairs.mp f.property
  have hopen' : spreadOpened ω (δ : ℝ) f.val.1 f.val.2 :=
    ⟨hf, by rwa [spreadWeight_eq_label ω hf]⟩
  have hrev : spreadOpened ω (sourceDensityAt U δ p f.val.2 f.val.1) f.val.2 f.val.1 := by
    simpa [sourceDensityAt, hb, show f.val.1 ∉ U from K.property ha] using spreadOpened_symm hopen'
  have hA : f.val.1 ∈ regionCluster (OffSource U) {z.val} (fun _ _ => p) ω :=
    (show regionCluster (OffSource U) {z.val} (fun _ _ => p) ω = (K.val : Set SourceSite) from hK).symm ▸ ha
  obtain ⟨x, rfl, _, _, hPath⟩ := hA
  refine ⟨f.val.2, hb, mem_univ _, mem_univ _, ?_⟩
  have hreverse {x y : SourceSite}
      (hp : Relation.ReflTransGen (fun a b => a ∈ OffSource U ∧ b ∈ OffSource U ∧ spreadOpened ω p a b) x y) :
      Relation.ReflTransGen (fun a b => a ∈ (univ : Set SourceSite) ∧ b ∈ (univ : Set SourceSite) ∧
        spreadOpened ω (sourceDensityAt U δ p a b) a b) y x := by
    induction hp with
    | refl => exact .refl
    | @tail a b _ hab ih =>
        refine ih.head ⟨mem_univ _, mem_univ _, ?_⟩
        simpa [sourceDensityAt, show a ∉ U from hab.1, show b ∉ U from hab.2.1] using spreadOpened_symm hab.2.2
  exact (hreverse hPath).head ⟨mem_univ _, mem_univ _, hrev⟩

private theorem exteriorMarked_measurable (U : Finset SourceSite) (δ : unitInterval) (p : ℝ)
    (z : ExteriorSite U) (K : ExteriorCluster U) : MeasurableSet (exteriorMarked U δ p z K) :=
  (exteriorSlice_measurable U p z K).inter (labelInfo_le _ _ (markEvent_info _ _))

private theorem sum_exteriorMarked_le (U : Finset SourceSite) (δ : unitInterval) (p : ℝ)
    (z : ExteriorSite U) :
    Summable (fun K : ExteriorCluster U => (ℙ).real (exteriorMarked U δ p z K)) ∧
      (∑' K : ExteriorCluster U, (ℙ).real (exteriorMarked U δ p z K)) ≤
        (ℙ).real {ω | z.val ∈ regionCluster univ U (sourceDensityAt U δ p) ω} := by
  let F := exteriorMarked U δ p z
  have hdis : Pairwise (fun K L => Disjoint (F K) (F L)) := fun K L hKL =>
    (exteriorSlice_disjoint U p z hKL).mono inter_subset_left inter_subset_left
  have h := hasSum_integral_iUnion (exteriorMarked_measurable U δ p z) hdis
    (integrable_const (1 : ℝ) (μ := (ℙ))).integrableOn
  simp_rw [setIntegral_const, smul_eq_mul, mul_one] at h
  exact ⟨h.summable, h.tsum_eq.le.trans (measureReal_mono (iUnion_subset (exteriorMarked_subset U δ p z)))⟩

private theorem integral_sq_cauchy {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {f : Ω → ℝ} (hf : Integrable f ν) (hf₂ : Integrable (fun ω => f ω ^ 2) ν) :
    (∫ ω, f ω ∂ν) ^ 2 ≤ ν.real univ * (∫ ω, f ω ^ 2 ∂ν) := by
  let a := ∫ ω, f ω ∂ν
  let b := ν.real univ
  by_cases hb : b = 0
  · have hν : ν = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact (ENNReal.toReal_eq_zero_iff (ν univ)).mp hb |>.resolve_right (measure_ne_top _ _)
    simp [hν]
  have hb₀ : 0 < b := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
  let g (ω : Ω) := b ^ 2 * f ω ^ 2 - (2 * b * a) * f ω + a ^ 2
  have hg (ω : Ω) : 0 ≤ g ω := by
    dsimp only [g]
    nlinarith only [sq_nonneg (b * f ω - a)]
  have hI : 0 ≤ ∫ ω, g ω ∂ν := integral_nonneg hg
  let g₁ : Ω → ℝ := fun ω => b ^ 2 * f ω ^ 2
  let g₂ : Ω → ℝ := fun ω => 2 * b * a * f ω
  let g₃ : Ω → ℝ := fun _ => a ^ 2
  change 0 ≤ ∫ ω, (g₁ - g₂ + g₃) ω ∂ν at hI
  rw [integral_add' ((hf₂.const_mul _).sub (hf.const_mul _)) (integrable_const _),
    integral_sub' (hf₂.const_mul _) (hf.const_mul _)] at hI
  rw [integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at hI
  change 0 ≤ b ^ 2 * (∫ ω, f ω ^ 2 ∂ν) - 2 * b * a * a + b * a ^ 2 at hI
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ hb₀
  nlinarith only [hI]

private theorem mark_probability_ge_fraction {δ : ℝ} (hδ : δ ∈ Icc 0 1) (N : ℕ) :
    δ * (N : ℝ) / (1 + δ * (N : ℝ)) ≤ 1 - (1 - δ) ^ N := by
  have hd : 0 ≤ δ := hδ.1
  have hinv : 1 - δ ≤ (1 + δ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + δ)).mpr
    nlinarith only [sq_nonneg δ]
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hδ.2) hinv N
  rw [inv_pow] at hpow
  have hBern := one_add_mul_le_pow (by linarith [hδ.1] : -2 ≤ δ) N
  have h := hpow.trans (inv_anti₀ (by positivity : 0 < 1 + (N : ℝ) * δ) hBern)
  rw [mul_comm (N : ℝ) δ] at h
  calc
    _ = 1 - (1 + δ * (N : ℝ))⁻¹ := by
      have hden : 0 < 1 + δ * (N : ℝ) := by positivity
      field_simp [hden.ne']
      ring
    _ ≤ _ := sub_le_sub_left h _

private theorem marked_cauchy {r a b δ : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hδ : δ ∈ Icc 0 1) (hcap : a ≤ r * (N : ℝ)) (hcs : a ^ 2 ≤ r * b) :
    δ * a ^ 2 ≤ r * (1 - (1 - δ) ^ N) * (a + δ * b) := by
  let f := 1 - (1 - δ) ^ N
  have hd : 0 ≤ δ := hδ.1
  have hf : 0 ≤ f := (div_nonneg (by positivity) (by positivity)).trans (mark_probability_ge_fraction hδ N)
  by_cases hz : r = 0
  · have ha₀ : a = 0 := le_antisymm (by simpa [hz] using hcap) ha
    simp [hz, ha₀]
  have hr₀ : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hfrac : δ * a / (r + δ * a) ≤ f := by
    refine ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_).trans (mark_probability_ge_fraction hδ N)
    have h := mul_le_mul_of_nonneg_left hcap hδ.1
    nlinarith only [h]
  have hline := (div_le_iff₀ (by positivity : 0 < r + δ * a)).mp hfrac
  have hm := mul_le_mul_of_nonneg_right hline ha
  have hh := mul_le_mul_of_nonneg_left hcs (mul_nonneg hf hδ.1)
  nlinarith only [hm, hh]

private theorem tsum_marked_cauchy {ι : Type*} {a b F : ι → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hF : ∀ i, 0 ≤ F i)
    (hsa : Summable a) (hsb : Summable b) (hsF : Summable F)
    (hpoint : ∀ i, δ * (a i) ^ 2 ≤ F i * (a i + δ * b i)) :
    δ * (∑' i, a i) ^ 2 ≤ (∑' i, F i) * ((∑' i, a i) + δ * (∑' i, b i)) := by
  have hm (i : ι) : 0 ≤ a i + δ * b i := add_nonneg (ha i) (mul_nonneg hδ (hb i))
  have hf (s : Finset ι) : δ * (∑ i ∈ s, a i) ^ 2 ≤
      (∑ i ∈ s, F i) * ((∑ i ∈ s, a i) + δ * (∑ i ∈ s, b i)) := by
    have hterm (i : ι) : Real.sqrt δ * a i ≤ Real.sqrt (F i) * Real.sqrt (a i + δ * b i) := by
      rw [← Real.sqrt_mul (hF i)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hδ]
      exact hpoint i
    have hs := (Finset.sum_le_sum (fun i (_ : i ∈ s) => hterm i)).trans
      (Real.sum_sqrt_mul_sqrt_le s hF hm)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ => ha i)) hs 2
    simpa only [mul_pow, Real.sq_sqrt hδ, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hF i),
      Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun i _ => ha i)
        (mul_nonneg hδ (Finset.sum_nonneg fun i _ => hb i)))] using hsq
  have hR := Tendsto.mul hsF.hasSum (Tendsto.add hsa.hasSum (Tendsto.const_mul δ hsb.hasSum))
  exact le_of_tendsto_of_tendsto (Tendsto.const_mul δ (Tendsto.pow hsa.hasSum 2)) hR (Eventually.of_forall hf)

private def sourceReach (U : Finset SourceSite) (δ p : ℝ) (z : SourceSite) : ℝ :=
  (ℙ).real {ω | z ∈ regionCluster univ U (sourceDensityAt U δ p) ω}

private theorem sourceReach_sum_upper {U W : Finset SourceSite} (hUW : U ⊆ W)
    {δ p : ℝ} (hδ : 0 ≤ δ) (hδp : δ ≤ p) (hp : p < pc) (hτ : Summable (tau p)) :
    Summable (sourceReach U δ p) ∧
      (∑' z, sourceReach U δ p z) ≤ (W.card : ℝ) + chi p * spreadSourceFlux U W δ := by
  let _ : Fintype (SourceExit W) := (finite_referenceExits 1 W).fintype
  let w (e : SourceExit W) := (ℙ).real {ω | e.val.1 ∈ regionCluster W U (sourceDensityAt U δ pc) ω} *
    sourceDensityAt U δ pc e.val.1 e.val.2
  have hw (e : SourceExit W) : 0 ≤ w e :=
    mul_nonneg measureReal_nonneg (sourceDensityAt_bounds U hδ (hδp.trans hp.le) _ _).1
  let f (z : SourceSite) := ∑ e : SourceExit W, w e * tau p (z - e.val.2)
  let g (z : SourceSite) : ℝ := if z ∈ W then 1 else 0
  have hf (z : SourceSite) : 0 ≤ f z := Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (tau_nonneg _ _)
  have hs (e : SourceExit W) : Summable (fun z : SourceSite => w e * tau p (z - e.val.2)) :=
    (hτ.comp_injective (i := fun z : SourceSite => z - e.val.2) (fun _ _ h => sub_left_inj.mp h)).mul_left _
  have hg : Summable g := summable_of_ne_finset_zero (s := W) fun z hz => by simp [g, hz]
  have hfs : Summable f := summable_sum fun e _ => hs e
  have hle (z : SourceSite) : sourceReach U δ p z ≤ g z + f z := by
    by_cases hz : z ∈ W
    · exact (show sourceReach U δ p z ≤ 1 from measureReal_le_one).trans
        (by simpa only [g, ite_eq_left hz] using le_add_of_nonneg_right (hf z))
    · simpa only [sourceReach, g, ite_eq_right hz, zero_add, tsum_fintype, f, w] using
        finiteSource_first_exit hUW hδ hδp hp.le hz
  have hS : Summable (sourceReach U δ p) := (hg.add hfs).of_nonneg_of_le (fun _ => measureReal_nonneg) hle
  refine ⟨hS, (hS.tsum_le_tsum hle (hg.add hfs)).trans_eq ?_⟩
  have hgsum : (∑' z, g z) = (W.card : ℝ) := by
    rw [tsum_eq_sum (s := W) (fun z hz => by simp [g, hz])]
    exact_mod_cast (Finset.sum_congr rfl fun z hz => show g z = 1 by simp [g, hz]).trans (by simp)
  have hfsum : (∑' z, f z) = chi p * spreadSourceFlux U W δ := by
    have hterm (e : SourceExit W) : (∑' z, w e * tau p (z - e.val.2)) = w e * chi p := by
      rw [tsum_mul_left]
      exact congrArg (w e * ·) ((Equiv.subRight e.val.2).tsum_eq (tau p))
    rw [show (∑' z, f z) = ∑ e : SourceExit W, ∑' z, w e * tau p (z - e.val.2) from
      Summable.tsum_finsetSum (fun e _ => hs e)]
    simp only [hterm, ← Finset.sum_mul, spreadSourceFlux, tsum_fintype, w, mul_comm (chi p)]
  rw [hg.tsum_add hfs, hgsum, hfsum]

private theorem potential_summed {U : Finset SourceSite} (μ : U → ℝ) {p : ℝ} (hp : Summable (tau p)) :
    Summable (potential (tau p) μ) ∧ (∑' z, potential (tau p) μ z) = (∑ v : U, μ v) * chi p := by
  have hs (v : U) : Summable (fun z : SourceSite => tau p (z - v.val) * μ v) :=
    (hp.comp_injective (i := fun z : SourceSite => z - v.val) (fun _ _ h => sub_left_inj.mp h)).mul_right _
  have hshift (v : U) : (∑' z : SourceSite, tau p (z - v.val)) = chi p :=
    (Equiv.subRight v.val).tsum_eq (tau p)
  refine ⟨summable_sum fun _ _ => hs _, ?_⟩
  simp only [potential, Summable.tsum_finsetSum (fun v _ => hs v), tsum_mul_right, hshift, ← Finset.mul_sum]
  exact mul_comm _ _

/-- [PROVED] The marked-source lower bound before taking susceptibility large. -/
private theorem sourceReach_sum_lower {q p : ℝ} (hq : CriticalSummability q)
    (hp : p ∈ Ioo 0 pc) {U : Finset SourceSite} {μ : U → ℝ} (hμ : Admissible (tau pc) μ)
    {δ : unitInterval} (hδ : (0 : ℝ) < δ) (hχ : 2 * (U.card : ℝ) ≤ chi p)
    (hm : 0 < ∑ v : U, μ v) (hreach : Summable (sourceReach U δ p)) :
    let m := ∑ v : U, μ v
    chi p * ((δ : ℝ) * m / (1 + (δ : ℝ) * sourceLqNorm (tau pc) q ^ q * m ^ (q - 1))) / 4 ≤
      ∑' z, sourceReach U δ p z := by
  let m := ∑ v : U, μ v
  let C := sourceLqNorm (tau pc) q ^ q
  let H := potential (tau p) μ
  have hτ := subcritical_tau_summable hp
  have hχ₀ : 0 < chi p := zero_lt_one.trans_le (chi_one_le hτ)
  have hC : 0 ≤ C := Real.rpow_nonneg (sourceLqNorm_pos critical_sourceKernel hq.2.2).le _
  let I := ExteriorSite U × ExteriorCluster U
  let a (i : I) := ∫ ω in exteriorSlice U p i.1 i.2, finiteSource_clusterMass p μ i.1.val ω ∂(ℙ)
  let b (i : I) := ∫ ω in exteriorSlice U p i.1 i.2, finiteSource_clusterMass p μ i.1.val ω ^ 2 ∂(ℙ)
  let F (i : I) := (ℙ).real (exteriorMarked U δ p i.1 i.2)
  have ha (i : I) : 0 ≤ a i := integral_nonneg (clusterMass_nonneg p hμ.1 i.1.val)
  have hb (i : I) : 0 ≤ b i := integral_nonneg fun ω => sq_nonneg _
  have hF (i : I) : 0 ≤ F i := measureReal_nonneg
  have hasA (z : ExteriorSite U) : HasSum (fun K => a (z, K)) (H z.val) := by
    change HasSum (fun K => a (z, K)) (potential (tau p) μ z.val)
    rw [← finiteSource_clusterMass_integral]
    exact hasSum_exteriorSlices U hτ z (integrable_clusterMass p μ z.val (ℙ))
  let J (z : SourceSite) : ℝ := ∫ ω, finiteSource_clusterMass p μ z ω ^ 2 ∂(ℙ)
  have hasB (z : ExteriorSite U) : HasSum (fun K => b (z, K)) (J z.val) :=
    hasSum_exteriorSlices U hτ z (integrable_clusterMass_sq p μ z.val (ℙ))
  have hasF (z : ExteriorSite U) := sum_exteriorMarked_le U δ p z
  obtain ⟨hHs, htHs⟩ := potential_summed μ hτ
  obtain ⟨hJs, htJs⟩ := finiteSource_clusterMass_second_moment hq hp hμ
  have hA_s : Summable a := (summable_prod_of_nonneg ha).mpr ⟨fun z => (hasA z).summable, by
    simp_rw [(hasA _).tsum_eq]
    exact hHs.subtype (OffSource U)⟩
  have hB_s : Summable b := (summable_prod_of_nonneg hb).mpr ⟨fun z => (hasB z).summable, by
    simp_rw [(hasB _).tsum_eq]
    exact hJs.subtype (OffSource U)⟩
  have hreach_sub := hreach.subtype (OffSource U)
  have hF_s : Summable F := (summable_prod_of_nonneg hF).mpr
    ⟨fun z => (hasF z).1, hreach_sub.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => measureReal_nonneg)
      (fun z => (hasF z).2)⟩
  have hAw : (∑' i, a i) + (∑ z ∈ U, H z) = m * chi p := by
    rw [hA_s.tsum_prod]
    simp_rw [(hasA _).tsum_eq]
    rw [add_comm, hHs.sum_add_tsum_compl, htHs]
  have hAlo : m * chi p / 2 ≤ ∑' i, a i := by
    have hmU : (∑ z ∈ U, H z) ≤ (U.card : ℝ) * m := calc
      _ ≤ ∑ _z ∈ U, m := Finset.sum_le_sum fun z _ =>
        Finset.sum_le_sum fun v _ => mul_le_of_le_one_left (hμ.1 v) (tau_le_one p (z - v.val))
      _ = _ := by simp
    nlinarith only [hAw, hmU, mul_le_mul_of_nonneg_right hχ hm.le]
  have hAup : (∑' i, a i) ≤ m * chi p := by
    have hc : 0 ≤ ∑ z ∈ U, H z := Finset.sum_nonneg fun z _ => potential_nonneg (tau_nonneg p) hμ.1 z
    linarith only [hAw, hc]
  have hBup : (∑' i, b i) ≤ chi p * (m ^ q * C) := by
    rw [hB_s.tsum_prod]
    simp_rw [(hasB _).tsum_eq]
    exact ((hJs.subtype (OffSource U)).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun z _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => le_rfl) hJs).trans htJs
  have hFup : (∑' i, F i) ≤ ∑' z, sourceReach U δ p z := by
    rw [hF_s.tsum_prod]
    exact (((summable_prod_of_nonneg hF).mp hF_s).2.tsum_le_tsum (fun z => (hasF z).2) hreach_sub).trans
      (hreach_sub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective (fun _ _ => measureReal_nonneg)
        (fun _ => le_rfl) hreach)
  have hpoint (i : I) : (δ : ℝ) * (a i) ^ 2 ≤ F i * (a i + (δ : ℝ) * b i) := by
    let A := exteriorSlice U p i.1 i.2
    have hcap : a i ≤ (ℙ).real A * (contactBonds 1 i.2.val U).card :=
      exteriorSlice_mass_le_count ⟨hp.1.le, hp.2.le.trans (spreadPc dd 1).property.2⟩ hμ hp.2.le i.1 i.2
    have hcs := integral_sq_cauchy (integrable_clusterMass p μ i.1.val ((ℙ).restrict A))
      (integrable_clusterMass_sq p μ i.1.val ((ℙ).restrict A))
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter] at hcs
    rw [show F i = _ from exteriorMarked_probability U δ p i.1 i.2]
    exact marked_cauchy measureReal_nonneg (ha i) δ.property hcap hcs
  have hcs := tsum_marked_cauchy hδ.le ha hb hF hA_s hB_s hF_s hpoint
  have hdenom : 0 < m * chi p + (δ : ℝ) * (chi p * (m ^ q * C)) := by positivity
  have hratio : (δ : ℝ) * (m * chi p / 2) ^ 2 / (m * chi p + (δ : ℝ) * (chi p * (m ^ q * C))) ≤
      ∑' z, sourceReach U δ p z := by
    apply (div_le_iff₀ hdenom).mpr
    calc
      _ ≤ (δ : ℝ) * (∑' i, a i) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAlo 2) hδ.le
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul hFup (add_le_add hAup (mul_le_mul_of_nonneg_left hBup hδ.le))
        (add_nonneg (tsum_nonneg ha) (mul_nonneg hδ.le (tsum_nonneg hb))) (tsum_nonneg fun _ => measureReal_nonneg)
  change chi p * ((δ : ℝ) * m / (1 + (δ : ℝ) * C * m ^ (q - 1))) / 4 ≤ _
  refine (le_of_eq ?_).trans hratio
  have hmPower : m ^ (q - 1) * m = m ^ q := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  have hD : 0 < 1 + (δ : ℝ) * C * m ^ (q - 1) := by positivity
  have heq : m * chi p + (δ : ℝ) * (chi p * (m ^ q * C)) =
      (chi p * m) * (1 + (δ : ℝ) * C * m ^ (q - 1)) := by rw [← hmPower]; ring
  rw [heq]
  field_simp [hD.ne', hχ₀.ne', hm.ne']
  ring

/-- [PROVED] The reference flux in the spread-bond model, with the exponent `q - 1`. -/
private theorem critical_source_flux_spread {q : ℝ} (hq : CriticalSummability q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U W : Finset SourceSite), U.Nonempty → U ⊆ W →
      ∀ δ ∈ Ioo (0 : ℝ) (pc / 2),
        c * δ * tauCapacity U / (1 + δ * tauCapacity U ^ (q - 1)) ≤ spreadSourceFlux U W δ := by
  let C := sourceLqNorm (tau pc) q ^ q
  have hC : 0 ≤ C := Real.rpow_nonneg (sourceLqNorm_pos critical_sourceKernel hq.2.2).le _
  refine ⟨1 / (8 * max 1 C), by positivity, ?_⟩
  intro U W hU hUW δ hδ
  have hd : 0 < δ := hδ.1
  obtain ⟨μ, hμ, hmass⟩ := capacity_attained critical_sourceKernel U
  rw [onesided01_proved.2] at hmass
  let m := ∑ v : U, μ v
  have hm : 0 < m := by
    rw [show m = tauCapacity U from hmass, ← onesided01_proved.2]
    exact (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hU.card_pos) _)
      (sourceLqNorm_pos critical_sourceKernel hq.2.2)).trans_le
        (capacity_card_lower critical_sourceKernel hq.1 hq.2.2 U)
  let L := δ * m / (1 + δ * C * m ^ (q - 1))
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨p, hp, hpτ, hχ⟩ := finiteSource_large_chi (a := pc / 2) (by linarith [source_pc_pos])
    (max (2 * (U.card : ℝ)) (8 * (W.card : ℝ) / L))
  have hp₀ : 0 < p := (le_max_left _ _).trans_lt hp.1
  have hδp : δ ≤ p := (hδ.2.trans_le (le_max_right _ _)).le.trans hp.1.le
  let δ' : unitInterval := ⟨δ, hδ.1.le, hδp.trans (hp.2.le.trans (spreadPc dd 1).property.2)⟩
  obtain ⟨hs, hupper⟩ := sourceReach_sum_upper hUW hδ.1.le hδp hp.2 hpτ
  have hlower : chi p * L / 4 ≤ ∑' z, sourceReach U δ p z :=
    sourceReach_sum_lower hq ⟨hp₀, hp.2⟩ hμ (δ := δ') hδ.1 ((le_max_left _ _).trans hχ) hm hs
  have hW : 8 * (W.card : ℝ) ≤ chi p * L :=
    (div_le_iff₀ hL).mp ((le_max_right _ _).trans hχ)
  have hF : L / 8 ≤ spreadSourceFlux U W δ := by
    have hχ₀ : 0 < chi p := zero_lt_one.trans_le (chi_one_le hpτ)
    apply le_of_mul_le_mul_left _ hχ₀
    linarith only [hlower.trans hupper, hW]
  rw [← hmass]
  change 1 / (8 * max 1 C) * δ * m / (1 + δ * m ^ (q - 1)) ≤ _
  refine le_trans ?_ hF
  have hmax₀ : 1 ≤ max 1 C := le_max_left _ _
  have hmaxC : C ≤ max 1 C := le_max_right _ _
  have hm'q : 0 ≤ δ * m ^ (q - 1) := by positivity
  calc
    _ = δ * m / (8 * max 1 C * (1 + δ * m ^ (q - 1))) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, div_div]
    _ ≤ δ * m / (8 * (1 + δ * C * m ^ (q - 1))) := by
      apply div_le_div_of_nonneg_left (mul_nonneg hd.le hm.le) (by positivity)
      nlinarith only [hmax₀, mul_le_mul_of_nonneg_right hmaxC hm'q]
    _ = L / 8 := by unfold L; rw [div_div, mul_comm (8 : ℝ)]

private theorem spreadSourceFlux_eq (U W : Finset SourceSite) (δ : ℝ) :
    spreadSourceFlux U W δ = OneSided.escapeFlux U W δ := by
  have hconn (u : SourceSite) :
      WP2.prob {ω | ∃ z ∈ U, WP2.connected (W : Set SourceSite)
        (fun a b => WP2.opened ω (sourceDensity U δ a b) a b) z u} =
        (ℙ).real {ω | u ∈ regionCluster W U (sourceDensityAt U δ pc) ω} := by
    rw [WP2.prob, ← nearestLabels_preserving.map_eq, nearestLabels.measurableEmbedding.map_apply,
      measureReal_def]
    congr 2
    ext ω
    exact exists_congr fun z => and_congr_right (fun _ => nearestConnected_iff ω (sourceDensity U δ) W z u)
  let C : Set (SourceSite × SourceSite) := edgesBetween 1 (W : Set SourceSite) (W : Set SourceSite)ᶜ
  let f (e : SourceSite × SourceSite) := C.indicator (fun e =>
    (ℙ).real {ω | e.1 ∈ regionCluster W U (sourceDensityAt U δ pc) ω} * sourceDensityAt U δ pc e.1 e.2) e
  have hC : C.Finite := finite_referenceExits 1 W
  have hf : Summable f := summable_of_ne_finset_zero (s := hC.toFinset) fun e he =>
    indicator_of_notMem (fun hm => he (hC.mem_toFinset.mpr hm)) _
  calc
    spreadSourceFlux U W δ = ∑' e, f e := tsum_subtype C (fun e =>
      (ℙ).real {ω | e.1 ∈ regionCluster W U (sourceDensityAt U δ pc) ω} * sourceDensityAt U δ pc e.1 e.2)
    _ = ∑' u, ∑' v, f (u, v) := hf.tsum_prod
    _ = ∑ u ∈ W, ∑' v, f (u, v) := by
      apply tsum_eq_sum
      intro u hu
      have hzero (v : SourceSite) : f (u, v) = 0 := indicator_of_notMem (fun he => hu he.1) _
      simp only [hzero, tsum_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun u hu => tsum_congr fun v => ?_
      simp only [f, C, edgesBetween, Set.indicator, mem_ofPred_eq, Finset.mem_coe,
        mem_compl_iff, hu, true_and, wp2_adj_iff, hconn]
      split_ifs
      · exact mul_comm _ _
      · rfl

/-- [PROVED] The uniform escape flux lower bound `eq:onesided-flux` for the critical kernel. -/
theorem finiteSource_flux {q : ℝ} (hq : CriticalSummability q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (U W : Finset (Site dd)), U ⊆ W →
      ∀ δ ∈ Ioo (0 : ℝ) (pc / 2),
        c * δ * tauCapacity U / (1 + δ * tauCapacity U ^ (q - 1)) ≤ OneSided.escapeFlux U W δ := by
  obtain ⟨c, hc, h⟩ := critical_source_flux_spread hq
  refine ⟨c, hc, fun U W hUW δ hδ => ?_⟩
  by_cases hU : U.Nonempty
  · exact (spreadSourceFlux_eq U W δ) ▸ h U W hU hUW δ hδ
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hU
    obtain ⟨μ, hμ⟩ := capacity_attained critical_sourceKernel (∅ : Finset SourceSite)
    have hzero : tauCapacity ∅ = 0 := by
      rw [← onesided01_proved.2, ← hμ.2]
      simp
    simp [hzero, OneSided.escapeFlux, WP2.prob]

end SourceFlux

/-- [PROPOSITION] The finite-source tail in `claim18`, expressed using the public objects of [9]. -/
def FiniteSourceTransfer (q : ℝ) : Prop :=
  ∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧
    ∀ h ∈ Ioc 0 h₀, ∀ n ≥ 1, ∀ M : ℝ, 0 < M →
      WP2.prob (entranceTail h n) ≤ C * Real.exp (-c * min (h ^ 2 * M) (h * M ^ (2 - q))) +
        WP2.prob {ω | tauCapacity (prefixSites ω n) < M}

section WeakSourceTransfer

open MSF.Highdim (WeakExitWgt weakExitLaw weakExitExtend weakPrimNext weakPrimVisited weakPrimEdge
  weakPrimAt S_b V_b X_b)
open private retainedPrefix prefixTargetEdgeCount deletedTarget deletedTargetEdgeCount fewDeletedEdgesProb
  weakEscapeFailure connectedIn from MSF.Highdim.StatementsA
open private weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private weakEscapeFailure_differential weakEscapeFailure_continuousOn weakEscapeFailure_endpoint
  exponential_bound fewDeletedEdges_bound from MSF.Highdim.ProofWeakEscape
open private measurable_weakLabels weakLabels weakLabels_map resampleLabels_ae_injective weakThreshold
  from MSF.Highdim.ProofPropUpper
open private measurable_weakExit_injective from MSF.Highdim.ProofClusterTests
open private escapeRate escapeRate_le_of_le min_div_two_le_escapeRate integral_le_add_measure
  retainedPrefix_sites from MSF.Highdim.ProofPrefixTransfer
open private prefix_avoids_target target_mono replay_frozen_prefix targetHistory measurable_targetHistory
  targetHistory_closedContacts contactBonds contactBonds_card closedContacts closedContacts_of_target
  from MSF.Highdim.ProofTargetManyEdges
open private retained_of_mass prefix_subset_domain retainedPrefixEvent measurable_retainedPrefixEvent
  deletedTarget_eq_of_avoids retainedPrefixEvent_congr measurable_fewDeletedEdges deletedTarget_congr
  from MSF.Highdim.ProofTargetFewEdges
open private weakExit_real_inter from MSF.Highdim.ProofExploration
open private cubeBonds from MSF.Highdim.ProofForestLower

attribute [local instance] weakExitLaw_isProbabilityMeasure

open private prefixSites from MSF.Highdim.StatementsA in
private abbrev weakSourcePrefix {D : Finset SourceSite} (ω : WeakExitWgt 1 D) (o : D) (n : ℕ) :=
  prefixSites ω o n

private theorem weakSource_injective (hpc : pc < 1) (D : Finset SourceSite) :
    ∀ᵐ ω ∂weakExitLaw 1 D, Function.Injective ω := by
  rw [← weakLabels_map D, ae_map_iff (measurable_weakLabels D).aemeasurable measurable_weakExit_injective]
  have hTop (e : SourceBond) : (weakThreshold (D : Set SourceSite) e : ℝ) < 1 := by
    unfold weakThreshold
    split
    · exact hpc
    · norm_num
  filter_upwards [resampleLabels_ae_injective (weakThreshold (D : Set SourceSite)) hTop] with ω h
  exact fun _ _ he => Subtype.ext (h he)

private theorem weakSource_fewDeleted_bound {U D : Finset SourceSite} (hUD : U ⊆ D) {γ c h : ℝ}
    (hh : 0 < h) (hhpc : 3 * h / 2 < pc) (hTop : pc + 2 * h < 1)
    (hhalf : (1 / 2 : ℝ) ≤ 1 - 3 * h / 2)
    (hFlux : ∀ W : Finset SourceSite, U ⊆ W → W ⊆ D →
      c * (h * tauCapacity U / (1 + h * tauCapacity U ^ γ)) ≤ spreadSourceFlux U W h)
    (k : ℕ) : fewDeletedEdgesProb 1 D U h k ≤
      Real.exp (3 * h * (k : ℝ) - (c / 2) * escapeRate h γ (tauCapacity U)) := by
  have hpc : pc < 1 := by linarith
  have hDiff := weakEscapeFailure_differential hh hhpc hTop hUD hFlux
  have hEndpoint := weakEscapeFailure_endpoint hUD hh hhpc hpc
  have hExp : weakEscapeFailure 1 D U h (h / 2) ≤
      Real.exp (-((c / 2) * escapeRate h γ (tauCapacity U))) := by
    have h := exponential_bound (by positivity : 0 ≤ h / 2)
      (weakEscapeFailure_continuousOn hh hhpc hTop) measureReal_le_one hDiff
    convert h using 2
    unfold escapeRate
    ring
  exact fewDeletedEdges_bound hUD hh hhalf (hEndpoint.trans_le hExp) k

/-- [PROVED] The proof of `targetManyEdges_proved` uses only `pc < 1` for the label law.
This specializes its history and independence lemmas to the nearest-neighbour model. -/
private theorem weakSource_many_bound {D : Finset SourceSite} (o : D) {h : ℝ} (hh : 0 < h)
    (hp : pc + h < 1) {n k : ℕ} (hn : 1 ≤ n) :
    (weakExitLaw 1 D).real {ω | n ≤ X_b ω o h ∧ k ≤ prefixTargetEdgeCount ω o h n} ≤
      ((1 - (pc + h)) / (1 - (pc + h / 2))) ^ k := by
  let q := pc + h / 2
  let p := pc + h
  let r := (1 - p) / (1 - q)
  let μ := weakExitLaw 1 D
  have hHalf : h / 2 ≤ h := by linarith
  have hqp : q ≤ p := add_le_add le_rfl hHalf
  have hDen : 0 < 1 - q := sub_pos.mpr (hqp.trans_lt hp)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hp.le) hDen.le
  have hr₁ : r ≤ 1 := (div_le_one hDen).mpr (sub_le_sub_left hqp 1)
  let contacts (s : Finset SourceSite × Finset SourceSite) := contactBonds 1 D s.2 s.1
  let strata := (D.powerset ×ˢ D.powerset).filter fun s => s.2 ⊆ s.1 ∧ k ≤ (contacts s).card
  let B (s : Finset SourceSite × Finset SourceSite) := targetHistory (R := 1) o n (h / 2) s.1 s.2
  let A (s : Finset SourceSite × Finset SourceSite) := B s ∩ closedContacts (contacts s) p
  let E : Set (WeakExitWgt 1 D) := {ω | n ≤ X_b ω o h ∧ k ≤ prefixTargetEdgeCount ω o h n}
  have hCover : E ≤ᵐ[μ] (⋃ s ∈ strata, A s) := by
    filter_upwards [weakSource_injective (by linarith : pc < 1) D] with ω hInj hω
    let W := D.filter fun u => u ∉ S_b ω (h / 2)
    let U := weakSourcePrefix ω o n
    have hWD : W ⊆ D := Finset.filter_subset _ _
    have hTarget : S_b ω (h / 2) = (W : Set SourceSite)ᶜ := by
      ext u
      change u ∈ S_b ω (h / 2) ↔ u ∉ W
      constructor
      · exact fun hu hW => (Finset.mem_filter.mp hW).2 hu
      · intro hu
        by_contra hNot
        exact hu (Finset.mem_filter.mpr ⟨by
          by_contra hOutside
          exact hNot (Or.inl hOutside), hNot⟩)
    have hAvoid := prefix_avoids_target hn hω.1
    have hUW : U ⊆ W := by
      intro u hu
      by_contra hNot
      exact hAvoid u hu (target_mono ω hHalf (hTarget.symm ▸ hNot))
    have hUD := hUW.trans hWD
    have hCount : (contacts (W, U)).card = prefixTargetEdgeCount ω o h n := by
      rw [show contacts (W, U) = contactBonds 1 D U W from rfl, contactBonds_card hUD hUW,
        prefixTargetEdgeCount, hTarget]
    have hs : (W, U) ∈ strata := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hWD, Finset.mem_powerset.mpr hUD⟩,
        hUW, hCount ▸ hω.2⟩
    exact mem_iUnion₂.mpr ⟨(W, U), hs, ⟨hTarget, replay_frozen_prefix hInj hWD hUW⟩,
      closedContacts_of_target hUD hHalf hTarget hAvoid⟩
  have hDis : (strata : Set (Finset SourceSite × Finset SourceSite)).PairwiseDisjoint B := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro ⟨W, U⟩ _ ⟨W', U'⟩ _ ⟨ω, hω, hω'⟩
    obtain rfl : W = W' := Finset.coe_injective (compl_injective (hω.1.symm.trans hω'.1))
    obtain rfl : U = U' := hω.2.symm.trans hω'.2
    rfl
  have hBound s (hs : s ∈ strata) : μ.real (A s) ≤ μ.real (B s) * r ^ k := by
    obtain ⟨hPower, hUW, hCount⟩ := Finset.mem_filter.mp hs
    have hWD := Finset.mem_powerset.mp (Finset.mem_product.mp hPower).1
    exact (targetHistory_closedContacts o n hWD hUW (by positivity) hqp hp).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr₁ hCount) measureReal_nonneg)
  change μ.real E ≤ r ^ k
  calc
    _ ≤ μ.real (⋃ s ∈ strata, A s) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hCover)
    _ ≤ ∑ s ∈ strata, μ.real (A s) := measureReal_biUnion_finset_le strata A
    _ ≤ ∑ s ∈ strata, μ.real (B s) * r ^ k := Finset.sum_le_sum hBound
    _ = μ.real (⋃ s ∈ strata, B s) * r ^ k := by
      rw [← Finset.sum_mul, measureReal_biUnion_finset hDis (fun s _ => measurable_targetHistory o n _ s.1 s.2)]
    _ ≤ r ^ k := mul_le_of_le_one_left (pow_nonneg hr k) measureReal_le_one

/-- [PROVED] The few-contact comparison uses independent labels on bonds incident to the prefix
and on bonds with both endpoints outside it. See `targetFewEdges_proved`. -/
private theorem weakSource_few_bound {D : Finset SourceSite} (o : D) {h : ℝ} (hh : 0 < h)
    {n k : ℕ} (hn : 1 ≤ n) :
    (weakExitLaw 1 D).real {ω | n ≤ X_b ω o h ∧ prefixTargetEdgeCount ω o h n < k} ≤
      ∫ ω, (if retainedPrefix ω o n then fewDeletedEdgesProb 1 D (weakSourcePrefix ω o n) h k else 0)
        ∂weakExitLaw 1 D := by
  let μ := weakExitLaw 1 D
  let A (U : Finset SourceSite) := retainedPrefixEvent (R := 1) o n U
  let B (U : Finset SourceSite) : Set (WeakExitWgt 1 D) := {ω | deletedTargetEdgeCount ω U h < k}
  let ψ (U : Finset SourceSite) := fewDeletedEdgesProb 1 D U h k
  let E : Set (WeakExitWgt 1 D) := {ω | n ≤ X_b ω o h ∧ prefixTargetEdgeCount ω o h n < k}
  have hCover : E ⊆ ⋃ U ∈ D.powerset, A U ∩ B U := by
    rintro ω ⟨hMass, hCount⟩
    let U := weakSourcePrefix ω o n
    have hRetained := retained_of_mass hn hMass
    have hTarget : deletedTarget ω U (h / 2) = S_b ω (h / 2) :=
      deletedTarget_eq_of_avoids fun z hz hContact =>
        prefix_avoids_target hn hMass z hz (target_mono ω (by linarith) hContact)
    refine mem_iUnion₂.mpr ⟨U, Finset.mem_powerset.mpr (prefix_subset_domain hn hRetained),
      ⟨hRetained, rfl⟩, ?_⟩
    change deletedTargetEdgeCount ω U h < k
    rw [deletedTargetEdgeCount, hTarget]
    exact hCount
  have hMeas (U : Finset SourceSite) : MeasurableSet (A U) := measurable_retainedPrefixEvent o n U
  have hProduct (U : Finset SourceSite) (hU : U ∈ D.powerset) : μ.real (A U ∩ B U) = μ.real (A U) * ψ U := by
    have hUD := Finset.mem_powerset.mp hU
    refine weakExit_real_inter (E := (cubeBonds 1 (U : Set SourceSite)ᶜ)ᶜ)
      (F := cubeBonds 1 (U : Set SourceSite)ᶜ) disjoint_compl_left (hMeas U)
      (measurable_fewDeletedEdges hUD h k) ?_ ?_
    · intro ω η hEq hω
      exact retainedPrefixEvent_congr hUD hEq hω
    · intro ω η hEq hω
      change deletedTargetEdgeCount ω U h < k at hω
      change deletedTargetEdgeCount η U h < k
      unfold deletedTargetEdgeCount at hω ⊢
      rwa [← deletedTarget_congr hUD (h / 2) hEq]
  have hIntegrand (ω : WeakExitWgt 1 D) :
      (if retainedPrefix ω o n then ψ (weakSourcePrefix ω o n) else 0) =
        ∑ U ∈ D.powerset, (A U).indicator (fun _ => ψ U) ω := by
    by_cases hRetained : retainedPrefix ω o n
    · let U := weakSourcePrefix ω o n
      have hU : U ∈ D.powerset := Finset.mem_powerset.mpr (prefix_subset_domain hn hRetained)
      rw [ite_eq_left hRetained, Finset.sum_eq_single_of_mem U hU,
        Set.indicator_of_mem (show ω ∈ A U from ⟨hRetained, rfl⟩)]
      intro V _ hVU
      exact Set.indicator_of_notMem (fun hω : ω ∈ A V => hVU hω.2.symm) _
    · rw [ite_eq_right hRetained]
      exact (Finset.sum_eq_zero fun U _ => Set.indicator_of_notMem (fun hω : ω ∈ A U => hRetained hω.1) _).symm
  change μ.real E ≤ ∫ ω, (if retainedPrefix ω o n then ψ (weakSourcePrefix ω o n) else 0) ∂μ
  calc
    _ ≤ μ.real (⋃ U ∈ D.powerset, A U ∩ B U) := measureReal_mono hCover (measure_ne_top μ _)
    _ ≤ ∑ U ∈ D.powerset, μ.real (A U ∩ B U) := measureReal_biUnion_finset_le _ _
    _ = ∑ U ∈ D.powerset, μ.real (A U) * ψ U := Finset.sum_congr rfl hProduct
    _ = _ := by
      simp_rw [hIntegrand]
      rw [integral_finsetSum _ (fun U _ => (integrable_const (ψ U)).indicator (hMeas U))]
      simp_rw [integral_indicator_const _ (hMeas _), smul_eq_mul]

private theorem weakSource_prefix_tail {q : ℝ} (hq : CriticalSummability q) :
    ∃ C c h₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < h₀ ∧ pc + h₀ ≤ 1 ∧ ∀ (D : Finset SourceSite) (o : D),
      ∀ h ∈ Ioc 0 h₀, ∀ n ≥ 1, ∀ M : ℝ, 0 < M →
        (weakExitLaw 1 D).real {ω | n ≤ X_b ω o h} ≤
          C * Real.exp (-c * min (h ^ 2 * M) (h * M ^ (2 - q))) +
            (weakExitLaw 1 D).real {ω | retainedPrefix ω o n ∧ tauCapacity (weakSourcePrefix ω o n) < M} := by
  obtain ⟨c, hc, hFlux⟩ := critical_source_flux_spread hq
  let ε := c / 12
  let a := min (ε / 2) (c / 4)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hpc := source_pc_lt_one hq
  let h₀ := min (pc / 4) ((1 - pc) / 4)
  have hh₀ : 0 < h₀ := lt_min (div_pos source_pc_pos (by norm_num)) (div_pos (sub_pos.mpr hpc) (by norm_num))
  have hTop₀ : pc + h₀ ≤ 1 := by
    have h := min_le_right (pc / 4) ((1 - pc) / 4)
    change h₀ ≤ (1 - pc) / 4 at h
    linarith
  refine ⟨1 + Real.exp 3, a / 2, h₀, by positivity, by positivity, hh₀, hTop₀, ?_⟩
  intro D o h hh n hn M hM
  have hpos : 0 < h := hh.1
  have hhpc : h < pc / 2 := by
    have hh₁ := hh.2.trans (min_le_left (pc / 4) ((1 - pc) / 4))
    linarith [source_pc_pos]
  have hTop : pc + 2 * h < 1 := by
    have hh₁ := hh.2.trans (min_le_right (pc / 4) ((1 - pc) / 4))
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 3 * h / 2 := by
    have hh₁ := hh.2.trans (min_le_left (pc / 4) ((1 - pc) / 4))
    linarith
  have hh₁ : h ≤ 1 := by linarith [source_pc_pos, hh.1]
  have hp : pc + h < 1 := by linarith [hh.1]
  let γ := q - 1
  let L := escapeRate h γ M
  have hL : 0 < L := by dsimp only [L, escapeRate]; positivity
  let k := ⌈ε * L / h⌉₊
  have hkLo : ε * L ≤ h * (k : ℝ) := by
    rw [mul_comm h]
    exact (div_le_iff₀ hh.1).mp (Nat.le_ceil (ε * L / h))
  have hkHi : h * (k : ℝ) ≤ ε * L + h := calc
    _ ≤ h * (ε * L / h + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * L / h)).le hh.1.le
    _ = _ := by rw [mul_add, mul_one, mul_comm h (ε * L / h), div_mul_cancel₀ _ hh.1.ne']
  let μ := weakExitLaw 1 D
  let bad : Set (WeakExitWgt 1 D) := {ω | retainedPrefix ω o n ∧ tauCapacity (weakSourcePrefix ω o n) < M}
  let many : Set (WeakExitWgt 1 D) := {ω | n ≤ X_b ω o h ∧ k ≤ prefixTargetEdgeCount ω o h n}
  let few : Set (WeakExitWgt 1 D) := {ω | n ≤ X_b ω o h ∧ prefixTargetEdgeCount ω o h n < k}
  have hMany : μ.real many ≤ Real.exp (-h / 2 * (k : ℝ)) :=
    (weakSource_many_bound o hh.1 hp hn).trans (WP2.PrefixAssembly.largeContact_factor_le_exp source_pc_pos.le hh.1 hp k)
  let ψ : WeakExitWgt 1 D → ℝ := fun ω =>
    if retainedPrefix ω o n then fewDeletedEdgesProb 1 D (weakSourcePrefix ω o n) h k else 0
  have hProb (ω : WeakExitWgt 1 D) : 0 ≤ ψ ω ∧ ψ ω ≤ 1 := by
    dsimp only [ψ]
    split
    · exact ⟨measureReal_nonneg, measureReal_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hEscape (ω : WeakExitWgt 1 D) (hω : ω ∉ bad) : ψ ω ≤ Real.exp (3 * h * (k : ℝ) - (c / 2) * L) := by
    by_cases hRetained : retainedPrefix ω o n
    · have hCap : M ≤ tauCapacity (weakSourcePrefix ω o n) := le_of_not_gt fun h => hω ⟨hRetained, h⟩
      obtain ⟨hNonempty, hSubset⟩ := retainedPrefix_sites hn hRetained
      have hB := weakSource_fewDeleted_bound hSubset hh.1 (by linarith [hhpc]) hTop hhalf
        (γ := γ) (c := c) (fun W hUW _ => by
          have h := hFlux (weakSourcePrefix ω o n) W hNonempty hUW h ⟨hh.1, hhpc⟩
          convert h using 1
          ring) k
      dsimp only [ψ]
      rw [ite_eq_left hRetained]
      refine hB.trans (Real.exp_le_exp.mpr ?_)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (escapeRate_le_of_le hh.1
        (by dsimp only [γ]; linarith [hq.2.1]) hM hCap) (by positivity)) _
    · simpa only [ψ, ite_eq_right hRetained] using (Real.exp_pos (3 * h * (k : ℝ) - (c / 2) * L)).le
  have hFew : μ.real few ≤ Real.exp (3 * h * (k : ℝ) - (c / 2) * L) + μ.real bad :=
    (weakSource_few_bound o hh.1 hn).trans
      (integral_le_add_measure (fun ω => (hProb ω).1) (fun ω => (hProb ω).2) (Real.exp_pos _).le hEscape)
  let scale := min (h ^ (2 : ℕ) * M) (h * M ^ (1 - γ))
  have hScale : a / 2 * scale ≤ a * L := calc
    _ = a * (scale / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (min_div_two_le_escapeRate hh.1 hM) ha.le
  let T := Real.exp (-(a / 2) * scale)
  have hMn : Real.exp (-h / 2 * (k : ℝ)) ≤ T := by
    apply Real.exp_le_exp.mpr
    have hδ : a * L ≤ (ε / 2) * L := mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (c / 4)) hL.le
    change -h / 2 * (k : ℝ) ≤ -(a / 2) * scale
    nlinarith only [hkLo, hδ, hScale]
  have hFw : Real.exp (3 * h * (k : ℝ) - (c / 2) * L) ≤ Real.exp 3 * T := by
    dsimp only [T]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hδ : a * L ≤ (c / 4) * L := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (c / 4)) hL.le
    dsimp only [ε] at hkHi
    nlinarith only [hkHi, hδ, hScale, hh₁]
  have hκ : 1 - γ = 2 - q := by dsimp [γ]; ring
  rw [← hκ]
  change μ.real {ω | n ≤ X_b ω o h} ≤ (1 + Real.exp 3) * T + μ.real bad
  calc
    _ ≤ μ.real (many ∪ few) := measureReal_mono (fun ω hω =>
      (le_or_gt k (prefixTargetEdgeCount ω o h n)).elim (fun h => Or.inl ⟨hω, h⟩) (fun h => Or.inr ⟨hω, h⟩))
    _ ≤ μ.real many + μ.real few := measureReal_union_le _ _
    _ ≤ T + (Real.exp 3 * T + μ.real bad) := add_le_add (hMany.trans hMn) (hFew.trans (add_le_add hFw le_rfl))
    _ = _ := by ring

open private ordinaryPrimNext ordinaryPrimSites measurable_X_b V_b_subset_domain from MSF.Highdim.StatementsB
open private ordinaryEligible ordinaryMinimizer ordinaryPrimNext_congr spreadLaw_ae_injective
  spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private eligible_eq_of_weight_eq ordinaryPrimSites_eq_weakPrimVisited ordinaryPrimSites_subset_box
  eligible_endpoints_in_box weakLabels_weight weakThreshold_edge resampleLabels from MSF.Highdim.ProofPropUpper
open WP2.FaceMass (finiteBox mem_finiteBox)
open private mem_weakPrimVisited_iff from MSF.Highdim.ProofDyadicDensity

private theorem ordinaryNext_nearest (ω : SourceLabels) (hω : Function.Injective ω) (j : ℕ) :
    ordinaryPrimNext ω (prefixSites (nearestLabels ω) (j + 1)) = some (WP2.primEdge (nearestLabels ω) univ 0 j) := by
  let η := nearestLabels ω
  let P := prefixSites η (j + 1)
  let E (e : SourceSite × SourceSite) := e.1 ∈ WP2.visited η univ 0 j ∧ e.2 ∈ univ ∧
    e.2 ∉ WP2.visited η univ 0 j ∧ WP2.adj e.1 e.2
  let w (e : SourceSite × SourceSite) := WP2.weight η e.1 e.2
  have hWP : ∃ e, E e ∧ ∀ f, E f → w e ≤ w f := by
    by_contra h
    have hnew := prefix_next_outside η j
    change (WP2.nextEdge η univ (WP2.visited η univ 0 j) 0).2 ∉ P at hnew
    unfold WP2.nextEdge at hnew
    rw [dite_eq_right h] at hnew
    exact hnew (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  have heq : WP2.primEdge η univ 0 j = hWP.choose := by
    unfold WP2.primEdge WP2.nextEdge
    rw [dite_eq_left hWP]
  have hE (f : SourceSite × SourceSite) : E f ↔ ordinaryEligible 1 P f := by
    change (_ ∧ _ ∧ _ ∧ _) ↔ _
    simp only [ordinaryEligible, ← prefix_eq_visited, mem_univ, true_and, wp2_adj_iff, P, Finset.mem_coe]
  let e := hWP.choose
  have he := (hE e).mp hWP.choose_spec.1
  have hm : ordinaryMinimizer ω P e := ⟨he, fun f hf => by
    rw [← nearestWeight_eq ω ((wp2_adj_iff _ _).mpr he.2.2),
      ← nearestWeight_eq ω ((wp2_adj_iff _ _).mpr hf.2.2)]
    exact hWP.choose_spec.2 f ((hE f).mpr hf)⟩
  change ordinaryPrimNext ω P = some (WP2.primEdge η univ 0 j)
  rw [heq]
  change (if h : ∃ f, ordinaryMinimizer ω P f then some h.choose else none) = some e
  have H : ∃ f, ordinaryMinimizer ω P f := ⟨e, hm⟩
  rw [dite_eq_left H]
  exact congrArg some (eligible_eq_of_weight_eq hω H.choose_spec.1 he
    (le_antisymm (H.choose_spec.2 e he) (hm.2 _ H.choose_spec.1)))

private theorem ordinarySites_nearest (ω : SourceLabels) (hω : Function.Injective ω) (j : ℕ) :
    ordinaryPrimSites ω {0} j = prefixSites (nearestLabels ω) (j + 1) := by
  induction j with
  | zero => simp [ordinaryPrimSites, prefixSites, WP2.primAt]
  | succ j ih =>
      rw [ordinaryPrimSites, ih, ordinaryNext_nearest ω hω]
      simp only [prefixSites, Finset.range_add_one, Finset.image_insert, WP2.primAt]

private theorem weakSource_weight_ge {D : Finset SourceSite} (ω : SourceLabels)
    {x y : SourceSite} (hx : x ∈ D) (ha : spreadAdj 1 x y) :
    MSF.Highdim.spreadWeight ω x y ≤ MSF.Highdim.spreadWeight (weakExitExtend (weakLabels D ω)) x y := by
  rw [weakLabels_weight ω hx ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
  let e : SourceBond := ⟨s(x, y), ha⟩
  unfold resampleLabels
  rw [Icc.coe_convexComb]
  change (ω e : ℝ) ≤ (1 - (ω e : ℝ)) * (weakThreshold (D : Set SourceSite) e : ℝ) + (ω e : ℝ) * 1
  linarith only [mul_nonneg (sub_nonneg.mpr (ω e).property.2) (weakThreshold (D : Set SourceSite) e).property.1]

private theorem weakSource_replay (ω : SourceLabels) (hω : Function.Injective ω)
    {n r : ℕ} (hn : 1 ≤ n) (hr : n ≤ r) :
    let D : Finset SourceSite := finiteBox 0 r
    let o : D := ⟨0, (mem_finiteBox ..).mpr (by simp [WP2.box, WP2.rad])⟩
    let ξ := weakLabels (R := 1) D ω
    (∀ j < n, weakPrimAt ξ o j = some (WP2.primAt (nearestLabels ω) univ 0 j)) ∧
      retainedPrefix ξ o n ∧ weakSourcePrefix ξ o n = prefixSites (nearestLabels ω) n := by
  dsimp only
  let D : Finset SourceSite := finiteBox 0 r
  let o : D := ⟨0, (mem_finiteBox ..).mpr (by simp [WP2.box, WP2.rad])⟩
  let ξ := weakLabels (R := 1) D ω
  have hBox : (finiteBox (0 : SourceSite) (n * 1)) ⊆ D := by
    intro x hx
    have hrad : WP2.rad (x - 0) ≤ n * 1 := (mem_finiteBox ..).mp hx
    exact (mem_finiteBox ..).mpr (hrad.trans (by simpa only [Nat.mul_one] using hr))
  have hInside (j : ℕ) (hj : j ≤ n) : ordinaryPrimSites ω {0} j ⊆ D := fun x hx =>
    hBox ((mem_finiteBox ..).mpr (((mem_finiteBox ..).mp (ordinaryPrimSites_subset_box ω 0 j hx)).trans
      (Nat.mul_le_mul_right _ hj)))
  have hLabels (j : ℕ) (hj : j < n) (e : SourceSite × SourceSite)
      (he : ordinaryEligible 1 (ordinaryPrimSites ω {0} j) e) :
      MSF.Highdim.spreadWeight ω e.1 e.2 = MSF.Highdim.spreadWeight (weakExitExtend ξ) e.1 e.2 := by
    obtain ⟨h₁, h₂⟩ := eligible_endpoints_in_box hj he
    have he₁ := hBox h₁
    have he₂ : e.2 ∈ (D : Set SourceSite) := hBox h₂
    have ha : spreadAdj 1 e.1 e.2 := he.2.2
    rw [weakLabels_weight ω he₁ ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
    unfold resampleLabels
    rw [weakThreshold_edge (D : Set SourceSite) he₁ ha, ite_eq_left he₂, Icc.convexComb_zero_one]
  have hVisited (j : ℕ) (hj : j ≤ n) : ordinaryPrimSites ω {0} j = weakPrimVisited ξ o j :=
    ordinaryPrimSites_eq_weakPrimVisited (o := o) (fun t ht => hInside t (ht.le.trans hj))
      (fun t ht e he => hLabels t (ht.trans_le hj) e he)
  have hNext (j : ℕ) (hj : j < n) : ordinaryPrimNext ω (ordinaryPrimSites ω {0} j) = weakPrimEdge ξ o j := by
    rw [ordinaryPrimNext_congr (hLabels j hj), weakPrimEdge, ← hVisited j hj.le]
    simp only [ordinaryPrimNext, weakPrimNext, hInside j hj.le, true_and]
  have hAt (j : ℕ) (hj : j < n) : weakPrimAt ξ o j = some (WP2.primAt (nearestLabels ω) univ 0 j) := by
    cases j with
    | zero => rfl
    | succ j =>
        rw [weakPrimAt, ← hNext j (by omega), ordinarySites_nearest ω hω, ordinaryNext_nearest ω hω]
        rfl
  have hP : weakSourcePrefix ξ o n = prefixSites (nearestLabels ω) n := by
    have hj : n - 1 + 1 = n := by omega
    rw [show weakSourcePrefix ξ o n = weakPrimVisited ξ o (n - 1) from rfl, ← hVisited _ (by omega),
      ordinarySites_nearest ω hω, hj]
  refine ⟨hAt, fun j hj => ⟨_, ?_, hAt j hj⟩, hP⟩
  have hmem : WP2.primAt (nearestLabels ω) univ 0 j ∈ prefixSites (nearestLabels ω) n :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  rw [← show ordinaryPrimSites ω {0} (n - 1) = prefixSites (nearestLabels ω) n by
    rw [ordinarySites_nearest ω hω, show n - 1 + 1 = n by omega]] at hmem
  exact hInside _ (by omega) hmem

private theorem nearestCluster_eq (ω : SourceLabels) (p : ℝ) (x : SourceSite) :
    WP2.cluster (nearestLabels ω) p univ x = spreadCluster ω p x := by
  ext y
  simpa only [WP2.cluster, spreadCluster, connectedIn, mem_ofPred_eq, mem_univ, true_and] using
    nearestConnected_iff ω (fun _ _ => p) univ x y

private theorem nearestProb_eq (A : Set (WP2.Wgt dd)) : WP2.prob A = (ℙ).real (nearestLabels ⁻¹' A) := by
  rw [WP2.prob, ← nearestLabels_preserving.map_eq, nearestLabels.measurableEmbedding.map_apply,
    measureReal_def]

private theorem weakSource_bad_measurable {D : Finset SourceSite} (o : D) (n : ℕ) (M : ℝ) :
    MeasurableSet {ξ : WeakExitWgt 1 D | retainedPrefix ξ o n ∧ tauCapacity (weakSourcePrefix ξ o n) < M} := by
  have hEq : {ξ : WeakExitWgt 1 D | retainedPrefix ξ o n ∧ tauCapacity (weakSourcePrefix ξ o n) < M} =
      ⋃ U : Finset SourceSite, retainedPrefixEvent o n U ∩ {ξ | tauCapacity U < M} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨weakSourcePrefix ξ o n, ⟨hr, rfl⟩, h⟩
    · rintro ⟨U, ⟨hr, rfl⟩, h⟩
      exact ⟨hr, h⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun U => (measurable_retainedPrefixEvent o n U).inter (MeasurableSet.const _)

/-- [PROVED] The finite-source prefix inequality `eq:onesided-transfer` for `τ` in [9]. -/
theorem finiteSource_transfer {q : ℝ} (hq : CriticalSummability q) : FiniteSourceTransfer q := by
  obtain ⟨C, c, h₀, hC, hc, hh₀, hpc, hWeak⟩ := weakSource_prefix_tail hq
  refine ⟨C, c, h₀, hC, hc, hh₀, hpc, ?_⟩
  intro h hh n hn M hM
  let D (j : ℕ) : Finset SourceSite := finiteBox 0 (n + j)
  let o (j : ℕ) : D j := ⟨0, (mem_finiteBox ..).mpr (by simp [WP2.box, WP2.rad])⟩
  let Eweak (j : ℕ) : Set (WeakExitWgt 1 (D j)) := {ξ | n ≤ X_b ξ (o j) h}
  let Bweak (j : ℕ) : Set (WeakExitWgt 1 (D j)) :=
    {ξ | retainedPrefix ξ (o j) n ∧ tauCapacity (weakSourcePrefix ξ (o j) n) < M}
  let E (j : ℕ) : Set SourceLabels := weakLabels (D j) ⁻¹' Eweak j
  let B : Set SourceLabels := {ω | tauCapacity (prefixSites (nearestLabels ω) n) < M}
  let Λ := C * Real.exp (-c * min (h ^ 2 * M) (h * M ^ (2 - q))) + (ℙ).real B
  have hEd (j : ℕ) : (ℙ).real (E j) ≤ Λ := by
    have hEmeas : MeasurableSet (Eweak j) := measurableSet_Ici.preimage (measurable_X_b (o j) h)
    have hBmeas : MeasurableSet (Bweak j) := weakSource_bad_measurable (o j) n M
    have hEeq : (ℙ).real (E j) = (weakExitLaw 1 (D j)).real (Eweak j) := by
      rw [← weakLabels_map (D j), map_measureReal_apply (measurable_weakLabels (D j)) hEmeas]
    have hBeq : (weakExitLaw 1 (D j)).real (Bweak j) = (ℙ).real B := by
      have hAE : weakLabels (D j) ⁻¹' Bweak j =ᵐ[(ℙ)] B := by
        filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hinj
        obtain ⟨_, hr, hP⟩ := weakSource_replay ω hinj hn (r := n + j) (by omega)
        change (retainedPrefix (weakLabels (D j) ω) (o j) n ∧
          tauCapacity (weakSourcePrefix (weakLabels (D j) ω) (o j) n) < M) =
            (tauCapacity (prefixSites (nearestLabels ω) n) < M)
        rw [hP, and_iff_right hr]
      rw [← weakLabels_map (D j), map_measureReal_apply (measurable_weakLabels (D j)) hBmeas,
        measureReal_def, measure_congr hAE]
      rfl
    rw [hEeq]
    exact (hWeak (D j) (o j) h hh n hn M hM).trans_eq (congrArg (_ + ·) hBeq)
  let G (N : ℕ) : Set SourceLabels := ⋂ j, ⋂ (_ : N ≤ j), E j
  have hcover : nearestLabels ⁻¹' entranceTail h n ≤ᵐ[(ℙ)] (⋃ N, G N) := by
    filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hinj hω
    let ξ := nearestLabels ω
    let x (i : ℕ) := WP2.primAt ξ univ 0 i
    have hx (i : ℕ) (hi : i < n) : (spreadCluster ω (pc + h) (x i)).Finite := by
      rw [← nearestCluster_eq]
      exact Set.not_infinite.mp (show ¬ (WP2.cluster ξ (pc + h) univ (x i)).Infinite from hω i hi)
    let F := ⋃ i : Fin n, spreadCluster ω (pc + h) (x i.val)
    have hF : F.Finite := Set.finite_iUnion fun i => hx i.val i.isLt
    let R := hF.toFinset.sup WP2.rad
    refine mem_iUnion.mpr ⟨R, mem_iInter₂.mpr fun j hj => ?_⟩
    let η := weakLabels (D j) ω
    obtain ⟨hAt, _, hP⟩ := weakSource_replay ω hinj hn (r := n + j) (by omega)
    have hInside (i : ℕ) (hi : i < n) : spreadCluster ω (pc + h) (x i) ⊆ (D j : Set SourceSite) := by
      intro y hy
      have hyF : y ∈ hF.toFinset := hF.mem_toFinset.mpr (mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩)
      have hRy : WP2.rad y ≤ R := Finset.le_sup (f := WP2.rad) hyF
      apply (mem_finiteBox ..).mpr
      change WP2.rad (y - 0) ≤ n + j
      rw [sub_zero]
      omega
    have hAvoid (i : ℕ) (hi : i < n) : x i ∉ S_b η h := by
      rintro (hout | ⟨_, y, hy, hPath⟩)
      · exact hout (hInside i hi (show x i ∈ spreadCluster ω (pc + h) (x i) from .refl))
      · apply hy
        exact hInside i hi (hPath.mono (fun u v ⟨hu, ha, hp⟩ =>
          ⟨ha, (weakSource_weight_ge ω hu ha).trans hp⟩) _ _)
    have hsub : (weakSourcePrefix η (o j) n : Set SourceSite) ⊆ V_b η (o j) h := by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := (mem_weakPrimVisited_iff η (o j) z (n - 1)).mp hz
      refine ⟨i, hzi, fun k hk y hy => ?_⟩
      have hk' : k < n := by omega
      have hey : y = x k := Option.some.inj (hy.symm.trans (hAt k hk'))
      exact hey ▸ hAvoid k hk'
    have hcount := Set.ncard_le_ncard hsub ((D j).finite_toSet.subset (V_b_subset_domain η (o j) h))
    have heq : weakSourcePrefix η (o j) n = prefixSites (nearestLabels ω) n := hP
    rw [Set.ncard_coe_finset, heq, prefixSites_card] at hcount
    change n ≤ X_b η (o j) h
    exact hcount
  have hMono : Monotone G := by
    intro N N' hNN' ω hω
    exact mem_iInter₂.mpr fun j hj => mem_iInter₂.mp hω j (hNN'.trans hj)
  have hbound : (ℙ) (nearestLabels ⁻¹' entranceTail h n) ≤ ENNReal.ofReal Λ := by
    refine (measure_mono_ae hcover).trans ?_
    rw [hMono.directed_le.measure_iUnion]
    refine iSup_le fun N => ?_
    have hsub : G N ⊆ E N := fun ω hω => mem_iInter₂.mp hω N le_rfl
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ℙ) (E N))]
    exact ENNReal.ofReal_le_ofReal (hEd N)
  have hΛ : 0 ≤ Λ := add_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) measureReal_nonneg
  rw [nearestProb_eq, nearestProb_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hΛ)

end WeakSourceTransfer

section InitialMoment

open private stretchedExp_le_rpow from MSF.Highdim.ProofCapacityVolume

private def momentIncrement (j n : ℕ) : ℝ := ((n : ℝ) + 1) ^ j - (n : ℝ) ^ j

private theorem momentIncrement_nonneg (j n : ℕ) : 0 ≤ momentIncrement j n :=
  sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _)

private theorem momentIncrement_le (j n : ℕ) :
    momentIncrement j n ≤ (j : ℝ) * ((n : ℝ) + 1) ^ (j - 1) := by
  have h := abs_pow_sub_pow_le (a := (n : ℝ) + 1) (b := (n : ℝ)) (n := j)
  have ha : 0 ≤ (n : ℝ) + 1 := by positivity
  change |momentIncrement j n| ≤ _ at h
  simpa only [abs_of_nonneg (momentIncrement_nonneg j n), abs_of_nonneg ha,
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), add_sub_cancel_left,
    abs_one, one_mul, max_eq_left (le_add_of_nonneg_right zero_le_one)] using h

private theorem stretched_tail_partial_sum {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {j : ℕ}
    (hj : 1 ≤ j) : ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 < s → ∀ N : ℕ,
      (∑ n ∈ Finset.range N, momentIncrement j n * Real.exp (-(c * (s * ((n : ℝ) + 1)) ^ a))) ≤ K / s ^ j := by
  obtain ⟨D, hD, hdecay⟩ := stretchedExp_le_rpow (p := ((j - 1 + 2 : ℕ) : ℝ)) hc ha
  let B := 4 * (1 + D)
  have hB : 0 < B := by dsimp [B]; positivity
  have hj₀ : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hpoly (x : ℝ) (hx : 0 < x) : x ^ (j - 1) * Real.exp (-(c * x ^ a)) ≤ B / (1 + x) ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < (1 + x) ^ 2)).mpr
    by_cases h : x ≤ 1
    · have hp : x ^ (j - 1) ≤ 1 := pow_le_one₀ hx.le h
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (Real.rpow_nonneg hx.le a)))
      have hb : (1 + x) ^ 2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 3 + x)]
      have hprod := mul_le_mul (mul_le_mul hp he (Real.exp_nonneg _) zero_le_one) hb (by positivity) (by norm_num : (0 : ℝ) ≤ 1 * 1)
      dsimp only [B]
      linarith
    · have h₁ : 1 ≤ x := le_of_lt (lt_of_not_ge h)
      have hb : (1 + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ 3 * x + 1)]
      have hprod : x ^ (j - 1 + 2) * Real.exp (-(c * x ^ a)) ≤ D := calc
        _ ≤ x ^ (j - 1 + 2) * (D * x ^ (-((j - 1 + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdecay x h₁) (by positivity)
        _ = _ := by
          rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, mul_one]
      calc
        _ ≤ x ^ (j - 1) * Real.exp (-(c * x ^ a)) * (4 * x ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 4 * (x ^ (j - 1 + 2) * Real.exp (-(c * x ^ a))) := by rw [pow_add]; ring
        _ ≤ B := by dsimp only [B]; linarith
  refine ⟨(j : ℝ) * B, mul_pos hj₀ hB, fun s hs N => ?_⟩
  let f (n : ℕ) := (1 + s * (n : ℝ))⁻¹
  have hstep (n : ℕ) : s / (1 + s * ((n : ℝ) + 1)) ^ 2 ≤ f n - f (n + 1) := by
    let b := 1 + s * (n : ℝ)
    let d := 1 + s * ((n : ℝ) + 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hd : 0 < d := by dsimp [d]; positivity
    have hbd : b ≤ d := by dsimp only [b, d]; linarith
    simp only [f, Nat.cast_add, Nat.cast_one]
    change s / d ^ 2 ≤ b⁻¹ - d⁻¹
    have heq : b⁻¹ - d⁻¹ = s / (b * d) := by
      field_simp
      dsimp only [b, d]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hs.le (mul_pos hb hd) (by rw [pow_two]; gcongr)
  have hterm (n : ℕ) :
      momentIncrement j n * Real.exp (-(c * (s * ((n : ℝ) + 1)) ^ a)) ≤
        ((j : ℝ) * B / s ^ j) * (f n - f (n + 1)) := by
    let x := s * ((n : ℝ) + 1)
    have hx : 0 < x := by dsimp [x]; positivity
    calc
      _ ≤ ((j : ℝ) * ((n : ℝ) + 1) ^ (j - 1)) * Real.exp (-(c * x ^ a)) :=
        mul_le_mul_of_nonneg_right (momentIncrement_le j n) (Real.exp_nonneg _)
      _ = ((j : ℝ) / s ^ (j - 1)) * (x ^ (j - 1) * Real.exp (-(c * x ^ a))) := by
        dsimp only [x]
        rw [mul_pow]
        field_simp
      _ ≤ ((j : ℝ) / s ^ (j - 1)) * (B / (1 + x) ^ 2) :=
        mul_le_mul_of_nonneg_left (hpoly x hx) (by positivity)
      _ = ((j : ℝ) * B / s ^ j) * (s / (1 + x) ^ 2) := by
        rw [← pow_sub_one_mul (Nat.ne_of_gt hj) s]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hstep n) (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.range N, ((j : ℝ) * B / s ^ j) * (f n - f (n + 1)) :=
      Finset.sum_le_sum fun n _ => hterm n
    _ = ((j : ℝ) * B / s ^ j) * (1 - f N) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      simp [f]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (by dsimp [f]; positivity))

/-- [PROVED] The finite-source tail and the deterministic capacity bound give the two moment powers
from [9], lines 284–288, for the tail-sum moment of the ordinary invasion. -/
theorem finiteSource_moment_two_powers {q : ℝ} (hq : CriticalSummability q)
    (transfer : FiniteSourceTransfer q) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ pc + h₀ ≤ 1 ∧ ∀ j : ℕ, 1 ≤ j →
      ∃ K : ℝ, 0 < K ∧ ∀ h ∈ Ioc 0 h₀,
        entranceMoment h j ≤ ENNReal.ofReal (K * (h ^ (-(j : ℝ) * (2 * q)) +
          h ^ (-(j : ℝ) * (q / (2 - q))))) := by
  obtain ⟨C, c, h₀, hC, hc, hh₀, hpc, htail⟩ := transfer
  obtain ⟨A, hA, hcap⟩ := prefix_tauCapacity_lower hq
  let κ := 2 - q
  have hq₀ : 0 < q := zero_lt_one.trans hq.1
  have hκ : 0 < κ := by dsimp only [κ]; linarith [hq.2.1]
  refine ⟨h₀, hh₀, hpc, fun j hj => ?_⟩
  obtain ⟨K₁, hK₁, hsum₁⟩ := stretched_tail_partial_sum (a := 1 / q) (one_div_pos.mpr hq₀) (mul_pos hc hA) hj
  obtain ⟨K₂, hK₂, hsum₂⟩ := stretched_tail_partial_sum (a := κ / q) (div_pos hκ hq₀)
    (mul_pos hc (Real.rpow_pos_of_pos hA κ)) hj
  let K := C * max K₁ K₂
  refine ⟨K, mul_pos hC (hK₁.trans_le (le_max_left _ _)), fun h hh => ?_⟩
  let s₁ := h ^ (2 * q)
  let s₂ := h ^ (q / κ)
  have hs₁ := Real.rpow_pos_of_pos hh.1 (2 * q)
  have hs₂ := Real.rpow_pos_of_pos hh.1 (q / κ)
  let f₁ (n : ℕ) := Real.exp (-((c * A) * (s₁ * ((n : ℝ) + 1)) ^ (1 / q)))
  let f₂ (n : ℕ) := Real.exp (-((c * A ^ κ) * (s₂ * ((n : ℝ) + 1)) ^ (κ / q)))
  have hprob (n : ℕ) : WP2.prob (entranceTail h (n + 1)) ≤ C * (f₁ n + f₂ n) := by
    let x := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    let M := A * x ^ (1 / q)
    have hM : 0 < M := mul_pos hA (Real.rpow_pos_of_pos hx _)
    have hbad : {ω | tauCapacity (prefixSites ω (n + 1)) < M} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact (not_lt_of_ge (by simpa only [Nat.cast_add, Nat.cast_one] using hcap ω (n + 1))) hω
    have he₁ : c * (h ^ 2 * M) = (c * A) * (s₁ * x) ^ (1 / q) := by
      rw [Real.mul_rpow hs₁.le hx.le, ← Real.rpow_mul hh.1.le,
        show (2 * q) * (1 / q) = 2 by field_simp, Real.rpow_two]
      dsimp only [M]
      ring
    have he₂ : c * (h * M ^ κ) = (c * A ^ κ) * (s₂ * x) ^ (κ / q) := by
      rw [Real.mul_rpow hs₂.le hx.le, ← Real.rpow_mul hh.1.le,
        show (q / κ) * (κ / q) = 1 by field_simp, Real.rpow_one]
      dsimp only [M]
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        show 1 / q * κ = κ / q by ring]
      ring
    have hle := htail h hh (n + 1) (by omega) M hM
    simp only [hbad, WP2.prob, measure_empty, ENNReal.toReal_zero, add_zero] at hle
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rcases le_total (h ^ 2 * M) (h * M ^ κ) with hl | hl
    · rw [min_eq_left hl, neg_mul, he₁]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [min_eq_right hl, neg_mul, he₂]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hlaw (s : Set (WP2.Wgt dd)) : WP2.law dd s ≠ ∞ := by
    let : IsProbabilityMeasure (WP2.law dd) := by unfold WP2.law; infer_instance
    exact measure_ne_top _ _
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  have hs₁' : (s₁ ^ j)⁻¹ = h ^ (-(j : ℝ) * (2 * q)) := by
    dsimp only [s₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.1.le, ← Real.rpow_neg hh.1.le]
    congr 1
    ring
  have hs₂' : (s₂ ^ j)⁻¹ = h ^ (-(j : ℝ) * (q / κ)) := by
    dsimp only [s₂]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.1.le, ← Real.rpow_neg hh.1.le]
    congr 1
    ring
  change ∑ n ∈ Finset.range N, ENNReal.ofReal (momentIncrement j n) * WP2.law dd (entranceTail h (n + 1)) ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (C * (momentIncrement j n * f₁ n + momentIncrement j n * f₂ n)) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← ENNReal.ofReal_toReal (hlaw (entranceTail h (n + 1))), ← ENNReal.ofReal_mul (momentIncrement_nonneg j n)]
      apply ENNReal.ofReal_le_ofReal
      change momentIncrement j n * WP2.prob (entranceTail h (n + 1)) ≤ _
      calc
        _ ≤ momentIncrement j n * (C * (f₁ n + f₂ n)) :=
          mul_le_mul_of_nonneg_left (hprob n) (momentIncrement_nonneg j n)
        _ = _ := by ring
    _ = ENNReal.ofReal (C * ((∑ n ∈ Finset.range N, momentIncrement j n * f₁ n) +
        ∑ n ∈ Finset.range N, momentIncrement j n * f₂ n)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg hC.le (add_nonneg
        (mul_nonneg (momentIncrement_nonneg j n) (Real.exp_nonneg _))
        (mul_nonneg (momentIncrement_nonneg j n) (Real.exp_nonneg _)))), ← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (add_le_add (hsum₁ s₁ hs₁ N) (hsum₂ s₂ hs₂ N)) hC.le).trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, hs₁', hs₂']
      dsimp only [K, κ]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.1.le _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh.1.le _))

/-- [PROVED] The initial exponent is `2q` once the finite-source tail is available. -/
theorem finiteSource_initialMoment_of_transfer {q : ℝ} (hq : CriticalSummability q)
    (transfer : FiniteSourceTransfer q) : AdmissibleMomentExponent (2 * q) := by
  obtain ⟨h₀, hh₀, hpc, hm⟩ := finiteSource_moment_two_powers hq transfer
  refine ⟨h₀, hh₀, hpc, fun j hj => ?_⟩
  obtain ⟨K, hK, hmoment⟩ := hm j hj
  refine ⟨2 * K, by positivity, fun h hh => (hmoment h hh).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hh₁ : h ≤ 1 := hh.2.trans (by linarith [source_pc_pos])
  have hκ : 1 / 2 < 2 - q := by linarith [hq.2.1]
  have hq₀ := zero_lt_one.trans hq.1
  have hqκ : q / (2 - q) ≤ 2 * q := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_pos hq₀ (sub_pos.mpr hκ)])
  have hr := Real.rpow_le_rpow_of_exponent_ge hh.1 hh₁
    (mul_le_mul_of_nonpos_left hqκ (neg_nonpos.mpr (Nat.cast_nonneg j)))
  linarith [mul_le_mul_of_nonneg_left hr hK.le]

/-- [PROVED] Critical ℓ^q summability gives the admissible initial exponent `2q`. -/
theorem finiteSource_initialMoment {q : ℝ} (hq : CriticalSummability q) :
    AdmissibleMomentExponent (2 * q) :=
  finiteSource_initialMoment_of_transfer hq (finiteSource_transfer hq)

/-- [PROVED] The critical-kernel finite-source specialization in the [9] statement layer. -/
theorem onesided05_proved : onesided05 := by
  intro q hq
  exact ⟨⟨critical_sourceKernel, 1, zero_lt_one, fun x => by rw [one_mul]⟩,
    critical_capacityEnergy hq, prefix_tauCapacity_lower hq,
    finiteSource_transfer hq, finiteSource_initialMoment hq⟩

end InitialMoment

end MSF10
