import MSF.Highdim.ProofTwoSoftSets
import MSF.Highdim.ProofLocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The marked connection to a finite set (result 11, manuscript lines 1388–1514). -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site rad)
open scoped BigOperators Classical ENNReal Topology

open private capExponent connectedIn markedHitProb from MSF.Highdim.StatementsA
open private exteriorCriticalCluster from MSF.Highdim.StatementsB
open private contactBond contactBonds contactBonds_card contactBond_across contactPairs cubeBonds
  labelInfo labelInfo_le labelInfo_union markEvent markEvent_info markEvent_real mem_contactPairs
  measurableSet_exteriorCluster_eq measurableSet_labelInfo rectangle_labelInfo rectangle_real
  spreadLaw_probability spreadLaw_real_inter spreadWeight_eq_label
  from MSF.Highdim.ProofForestLower
open private clusterEvent connectionEvent_labelInfo criticalCluster_stable critical_exit_closed
  last_departure twoPoint_mono_domain from MSF.Highdim.ProofLocal
open private bulkPotential bulkPotential_bound bulk_bounds connectionEvent connectionProb
  junctionKernel junction_summable measurable_connectionEvent mem_ports ports separationFactor triplet_bound
  from MSF.Highdim.ProofTwoSoftSets
open private rad_triangle from MSF.Highdim.ProofDyadicDensity
open private rad_sub_rev from MSF.Highdim.ProofExploration
open private kernel_scale from MSF.Highdim.ProofPropPoint
open private kernel_sub_comm from MSF.Highdim.ProofPropUpper
open private count_layer shellCount shellRadius shellRadius_pos from MSF.Highdim.Vocabulary
open WP2.FaceMass (finiteBox mem_finiteBox)

attribute [local instance] spreadLaw_probability

variable {d R : ℕ}

private def potential {U : Finset (Site d)} (m : U → ℝ) (x : Site d) : ℝ :=
  ∑ u : U, k 2 (x - u.val) * m u

private theorem kernel_pos (x : Site d) : 0 < k 2 x :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem kernel_zero : k 2 (0 : Site d) = 1 := by
  simp [k, WP2.ModelChecks.rad_eq_norm]

private theorem potential_nonneg {U : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) (x : Site d) : 0 ≤ potential m x :=
  Finset.sum_nonneg fun u _ => mul_nonneg (kernel_pos _).le (hm u)

/-- The admissible masses attain the capacity (lines 1367–1371 and 1405–1409). -/
private theorem equilibrium (U : Finset (Site d)) :
    ∃ m : U → ℝ, (∀ u, 0 ≤ m u) ∧ (∀ x, potential m x ≤ 1) ∧
      (∑ u : U, m u) = Cap U := by
  let S : Set (U → ℝ) := {m | (∀ u, 0 ≤ m u) ∧ ∀ x, potential m x ≤ 1}
  have hbound {m : U → ℝ} (hm : m ∈ S) (u : U) : m u ≤ 1 := by
    have h := Finset.single_le_sum
      (f := fun v : U => k 2 (u.val - v.val) * m v)
      (fun v _ => mul_nonneg (kernel_pos _).le (hm.1 v)) (Finset.mem_univ u)
    simpa only [sub_self, kernel_zero, one_mul] using h.trans (hm.2 u.val)
  have hc (x : Site d) : Continuous (fun m : U → ℝ => potential m x) := by
    unfold potential
    fun_prop
  have hclosed : IsClosed S := by
    have hS : S = (⋂ u : U, {m | 0 ≤ m u}) ∩ ⋂ x : Site d, {m | potential m x ≤ 1} := by
      ext m
      simp [S]
    rw [hS]
    exact (isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)).inter
      (isClosed_iInter fun x => isClosed_le (hc x) continuous_const)
  have hcompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hclosed (fun m hm => ⟨hm.1, hbound hm⟩ :
      S ⊆ Icc (0 : U → ℝ) 1)
  have hnonempty : S.Nonempty := ⟨0, by simp [S, potential]⟩
  have hmass : Continuous (fun m : U → ℝ => ∑ u : U, m u) := by fun_prop
  obtain ⟨m, hm, hmax⟩ := hcompact.exists_isMaxOn hnonempty hmass.continuousOn
  refine ⟨m, hm.1, hm.2, ?_⟩
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, m, hm.1, hm.2, rfl⟩
  · rintro _ ⟨n, hn, hp, rfl⟩
    exact hmax (show n ∈ S from ⟨hn, hp⟩)
  · exact fun b hb => ⟨_, ⟨m, hm.1, hm.2, rfl⟩, hb⟩

private theorem cap_positive (mf : MeanField d R) (U : Finset (Site d)) (hU : U.Nonempty) :
    0 < Cap U := by
  obtain ⟨y, hy⟩ := hU
  have hU : U.Nonempty := ⟨y, hy⟩
  have hrow : 0 < ∑ z ∈ U, k 2 (y - z) :=
    Finset.sum_pos (fun z _ => kernel_pos (y - z)) ⟨y, hy⟩
  have hmax := hrow.trans_le (Finset.le_sup' (fun x => ∑ z ∈ U, k 2 (x - z)) hy)
  exact (div_pos (mul_pos (by positivity : 0 < (2 : ℝ) ^ (2 - (d : ℝ)))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hU))) hmax).trans_le (lemCountCap d R mf U hU)

private def clusterLabels (R : ℕ) (A C : Finset (Site d)) : Set (SpreadBond d R) :=
  {e ∈ cubeBonds R (A : Set (Site d)) | ∃ x ∈ e.val, x ∈ C}

private theorem cluster_info {A C : Finset (Site d)} {z : Site d} (hz : z ∈ A) :
    MeasurableSet[labelInfo (clusterLabels R A C)] (clusterEvent R A C z) := by
  apply measurableSet_labelInfo (measurableSet_exteriorCluster_eq ..)
  intro ω η he hω
  refine criticalCluster_stable hz hω fun u hu v hv => and_congr_right fun ha => ?_
  have huA : u ∈ A := (show u ∈ exteriorCriticalCluster ω (A : Set (Site d)) z from
    (show exteriorCriticalCluster ω (A : Set (Site d)) z = C from hω).symm ▸ hu).2.1
  have h : (⟨s(u, v), ha⟩ : SpreadBond d R) ∈ clusterLabels R A C := by
    refine ⟨fun x hx => ?_, u, Sym2.mem_mk_left .., hu⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact huA
    · exact hv
  rw [spreadWeight_eq_label ω ha, spreadWeight_eq_label η ha, he h]

private abbrev openBond (e : SpreadBond d R) : Set (SpreadWgt d R) :=
  (fun ω => ω e) ⁻¹' Iic (spreadPc d R)

private theorem openBond_rectangle (e : SpreadBond d R) :
    openBond e = Set.pi (↑({e} : Finset (SpreadBond d R))) (fun _ => Iic (spreadPc d R)) := by
  ext ω
  simp

private theorem openBond_info (e : SpreadBond d R) :
    MeasurableSet[labelInfo ({e} : Set (SpreadBond d R))] (openBond e) := by
  rw [openBond_rectangle]
  exact rectangle_labelInfo (by simp) (fun _ _ => measurableSet_Iic)

private theorem openBond_real (e : SpreadBond d R) :
    (spreadLaw d R).real (openBond e) = (spreadPc d R : ℝ) := by
  rw [openBond_rectangle, spreadLaw, rectangle_real _ _ _ (fun _ _ => measurableSet_Iic)]
  simp [Measure.real, unitInterval.volume_Iic, (spreadPc d R).property.1]

/-- Last departure from an exterior cluster in a finite window (lines 1426–1433). -/
private theorem slice_connection_le {W U C : Finset (Site d)} {z y : Site d}
    (hz : z ∈ W \ U) (hC : C ⊆ W \ U) (hy : y ∈ U) :
    let K := clusterEvent R (W \ U) C z
    (spreadLaw d R).real (K ∩ connectionEvent (W : Set (Site d)) z y) ≤
      (spreadLaw d R).real K * ((spreadPc d R : ℝ) *
        ∑ e : contactPairs R C U, connectionProb R univ e.val.2 y) := by
  let K := clusterEvent R (W \ U) C z
  let D := (W : Set (Site d)) \ C
  let E := clusterLabels R (W \ U) C
  let F := cubeBonds R D
  let B (e : contactPairs R C U) := openBond (contactBond e) ∩ connectionEvent D e.val.2 y
  have hcover : K ∩ connectionEvent (W : Set (Site d)) z y ⊆
      ⋃ e : contactPairs R C U, K ∩ B e := by
    rintro ω ⟨hω, hp⟩
    have hω' : exteriorCriticalCluster ω (↑(W \ U) : Set (Site d)) z = C := hω
    have hzC : z ∈ (C : Set (Site d)) := hω' ▸ ⟨hz, hz, .refl⟩
    have hyD : y ∈ D := ⟨hp.2.1, fun h => (Finset.mem_sdiff.mp (hC h)).2 hy⟩
    obtain ⟨v, hv, w, hw, hOpen, hPath⟩ := last_departure hp.2.2 hzC hyD
    have hwU : w ∈ U := by
      by_contra hn
      exact (not_le_of_gt (critical_exit_closed hω' hv.1
        ⟨Finset.mem_sdiff.mpr ⟨hw.1, hn⟩, hw.2⟩ hOpen.1)) hOpen.2
    let e : contactPairs R C U := ⟨(v, w), mem_contactPairs.mpr ⟨hv.1, hwU, hOpen.1⟩⟩
    refine mem_iUnion.mpr ⟨e, hω, ?_, hw, hyD, hPath⟩
    change (ω (contactBond e) : ℝ) ≤ (spreadPc d R : ℝ)
    exact (spreadWeight_eq_label ω hOpen.1) ▸ hOpen.2
  refine ((measureReal_mono hcover).trans (measureReal_iUnion_fintype_le _)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  let f := contactBond e
  have he := mem_contactPairs.mp e.property
  have hEF : Disjoint E F := Set.disjoint_left.mpr fun _ he' hf => by
    obtain ⟨u, hu, huC⟩ := he'.2
    exact (hf u hu).2 huC
  have hfE : f ∉ E := fun hf => (Finset.mem_sdiff.mp (hf.1 e.val.2 (Sym2.mem_mk_right ..))).2 he.2.1
  have hfF : f ∉ F := fun hf => (hf e.val.1 (Sym2.mem_mk_left ..)).2 he.1
  have hinfo : MeasurableSet[labelInfo ({f} ∪ F)] (B e) := by
    rw [labelInfo_union]
    exact ((le_sup_left : labelInfo ({f} : Set (SpreadBond d R)) ≤ _) _ (openBond_info f)).inter
      ((le_sup_right : labelInfo F ≤ _) _
        (connectionEvent_labelInfo D (spreadPc d R : ℝ) e.val.2 y))
  have hdis : Disjoint E ({f} ∪ F) := disjoint_union_right.mpr
    ⟨Set.disjoint_singleton_right.mpr hfE, hEF⟩
  rw [spreadLaw_real_inter hdis (cluster_info hz) hinfo]
  change _ * (spreadLaw d R).real (openBond f ∩ connectionEvent D e.val.2 y) ≤ _
  have hprod : (spreadLaw d R).real (openBond f ∩ connectionEvent D e.val.2 y) =
      (spreadLaw d R).real (openBond f) * connectionProb R D e.val.2 y :=
    spreadLaw_real_inter (Set.disjoint_singleton_left.mpr hfF) (openBond_info f)
      (connectionEvent_labelInfo D (spreadPc d R : ℝ) e.val.2 y)
  rw [hprod, openBond_real]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (twoPoint_mono_domain (subset_univ D) _ _ _)
      (spreadPc d R).property.1) measureReal_nonneg

private def sliceMean (R : ℕ) {U : Finset (Site d)} (m : U → ℝ)
    (W : Finset (Site d)) (z : Site d) (C : Finset (Site d)) : ℝ :=
  let K := clusterEvent R (W \ U) C z
  (∑ u : U, m u * (spreadLaw d R).real (K ∩ connectionEvent (W : Set (Site d)) z u.val)) /
    (spreadLaw d R).real K

private theorem sliceMean_nonneg {U W C : Finset (Site d)} (m : U → ℝ)
    (hm : ∀ u, 0 ≤ m u) (z : Site d) : 0 ≤ sliceMean R m W z C :=
  div_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hm u) measureReal_nonneg)
    measureReal_nonneg

/-- The conditional weighted count is bounded by the number of boundary edges. -/
private theorem sliceMean_le {U W C : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) (hP : ∀ x, potential m x ≤ 1)
    {C₀ : ℝ} (h₀ : 0 ≤ C₀)
    (hHigh : ∀ x y : Site d, connectionProb R univ x y ≤ C₀ * k 2 (x - y))
    {z : Site d} (hz : z ∈ W \ U) (hC : C ⊆ W \ U) :
    sliceMean R m W z C ≤ C₀ * (contactPairs R C U).card := by
  let K := clusterEvent R (W \ U) C z
  let p := (spreadLaw d R).real K
  change _ / p ≤ _
  by_cases hp : p = 0
  · rw [hp, div_zero]
    positivity
  apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp))).mpr
  have hPot (x : Site d) : bulkPotential R m x ≤ C₀ := by
    have h := bulkPotential_bound hm hHigh h₀ x
      (show (∑ u : U, m u * k 2 (x - u.val)) ≤ 1 by simpa only [potential, mul_comm] using hP x)
    simpa only [mul_one] using h
  calc
    _ ≤ ∑ u : U, m u * (p * ((spreadPc d R : ℝ) *
          ∑ e : contactPairs R C U, connectionProb R univ e.val.2 u.val)) :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (slice_connection_le (R := R) hz hC u.property) (hm u)
    _ = p * ((spreadPc d R : ℝ) * ∑ e : contactPairs R C U, bulkPotential R m e.val.2) := by
      unfold bulkPotential
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => ?_
      ring
    _ ≤ p * ((spreadPc d R : ℝ) * ∑ _e : contactPairs R C U, C₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun e _ => hPot e.val.2) (spreadPc d R).property.1) measureReal_nonneg
    _ ≤ _ := by
      rw [mul_comm _ p]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm C₀]
      exact mul_le_of_le_one_left (by positivity) (spreadPc d R).property.2

private theorem shellCount_nonneg (d : ℕ) : 0 ≤ shellCount d := by
  unfold shellCount
  positivity

private theorem kernel_shellRadius (x : Site d) :
    k 2 x = (shellRadius x : ℝ) ^ (2 - (d : ℝ)) := by
  simp only [shellRadius, Nat.cast_add, Nat.cast_one, k, add_comm]

private theorem kernel_sum_radius (hd : 1 ≤ d) (S : Finset (Site d)) {n : ℕ}
    (hS : ∀ x ∈ S, shellRadius x ≤ n) :
    (∑ x ∈ S, k 2 x) ≤ shellCount d * (n : ℝ) ^ 2 := by
  have hmaps (x : Site d) (hx : x ∈ S) : shellRadius x ∈ Finset.Ioc 0 n :=
    Finset.mem_Ioc.mpr ⟨shellRadius_pos x, hS x hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ i ∈ Finset.Ioc 0 n, shellCount d * (i : ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hip : 0 < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hi).1
      calc
        _ = ((S.filter fun x => shellRadius x = i).card : ℝ) * (i : ℝ) ^ (2 - (d : ℝ)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun x hx => by
            rw [kernel_shellRadius, (Finset.mem_filter.mp hx).2]
        _ ≤ (shellCount d * (i : ℝ) ^ (d - 1)) * (i : ℝ) ^ (2 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (count_layer hd S i (Finset.mem_Ioc.mp hi).1) (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hip, Nat.cast_sub hd, Nat.cast_one,
            show (d : ℝ) - 1 + (2 - d) = 1 by ring, Real.rpow_one]
    _ ≤ ∑ _i ∈ Finset.Ioc 0 n, shellCount d * (n : ℝ) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hi).2) (shellCount_nonneg d)
    _ = _ := by simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring

/-- A sum of the kernel over any prescribed number of sites (lines 1457–1458). -/
private theorem kernel_sum_card (hd : 6 < d) (S : Finset (Site d)) :
    (∑ x ∈ S, k 2 x) ≤ (shellCount d + 1) * (S.card : ℝ) ^ (2 / (d : ℝ)) := by
  by_cases hS : S.Nonempty
  swap
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    have := shellCount_nonneg d
    positivity
  let n : ℝ := S.card
  let r := n ^ (d : ℝ)⁻¹
  let T := S.filter fun x => shellRadius x ≤ ⌊r⌋₊
  have hn : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < r := Real.rpow_pos_of_pos hn _
  have hrpow : r ^ (d : ℝ) = n := Real.rpow_inv_rpow hn.le (by linarith)
  have hrpow2 : r ^ 2 = n ^ (2 / (d : ℝ)) := by
    rw [← Real.rpow_natCast r 2]
    dsimp only [r]
    rw [← Real.rpow_mul hn.le]
    norm_num [div_eq_mul_inv, mul_comm]
  have hSmall : ∑ x ∈ T, k 2 x ≤ shellCount d * r ^ 2 :=
    (kernel_sum_radius (d := d) (by omega) T (fun x hx => (Finset.mem_filter.mp hx).2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le hr.le) 2) (shellCount_nonneg d))
  have hLarge : ∑ x ∈ S \ T, k 2 x ≤ r ^ 2 := by
    calc
      _ ≤ ∑ _x ∈ S \ T, r ^ (2 - (d : ℝ)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := Finset.mem_sdiff.mp hx
        have hfloor : ⌊r⌋₊ < shellRadius x :=
          lt_of_not_ge fun h => hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, h⟩)
        rw [kernel_shellRadius]
        exact Real.rpow_le_rpow_of_nonpos hr (Nat.lt_of_floor_lt hfloor).le (by linarith)
      _ ≤ n * r ^ (2 - (d : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (by positivity)
      _ = _ := by
        rw [← hrpow, ← Real.rpow_add hr, show (d : ℝ) + (2 - d) = 2 by ring, Real.rpow_two]
  have hsplit : S \ T ∪ T = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  change (∑ x ∈ S, k 2 x) ≤ (shellCount d + 1) * n ^ (2 / (d : ℝ))
  rw [← hsplit, Finset.sum_union disjoint_sdiff_self_left, ← hrpow2, add_mul, one_mul]
  exact (add_le_add hLarge hSmall).trans_eq (add_comm _ _)

private def squareExponent (d : ℕ) : ℝ := (d : ℝ) / ((d : ℝ) - 2)

private theorem superlevel_card (hd : 6 < d) {U : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) {Γ s : ℝ} (hΓ : 0 < Γ) (hmass : (∑ u : U, m u) = Γ)
    (hs : 0 < s) (S : Finset (Site d)) :
    ((S.filter fun w => s < potential m w).card : ℝ) ≤
      ((shellCount d + 1) * Γ / s) ^ squareExponent d := by
  let A := S.filter fun w => s < potential m w
  let n : ℝ := A.card
  let p := squareExponent d
  let B := shellCount d + 1
  have hB : 0 < B := by have := shellCount_nonneg d; dsimp [B]; linarith
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < p := by
    unfold p squareExponent
    exact div_pos (by linarith) (by linarith)
  change n ≤ (B * Γ / s) ^ p
  by_cases hA : A.Nonempty
  swap
  · have hn : n = 0 := by simp [n, Finset.not_nonempty_iff_eq_empty.mp hA]
    rw [hn]
    positivity
  have hn : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hsum (u : U) : (∑ w ∈ A, k 2 (w - u.val)) ≤ B * n ^ (2 / (d : ℝ)) := by
    have h := kernel_sum_card hd (A.image fun w => w - u.val)
    rwa [Finset.sum_image (by intro a _ b _ he; exact sub_left_injective he),
      Finset.card_image_of_injective _ (by intro a b he; exact sub_left_injective he)] at h
  have htotal : s * n ≤ (B * Γ) * n ^ (2 / (d : ℝ)) := calc
    _ = ∑ _w ∈ A, s := by simp [n, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ A, potential m w :=
      Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2.le
    _ = ∑ u : U, (∑ w ∈ A, k 2 (w - u.val)) * m u := by
      unfold potential
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ u : U, (B * n ^ (2 / (d : ℝ))) * m u :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hsum u) (hm u)
    _ = _ := by rw [← Finset.mul_sum, hmass]; ring
  have hnp : n ^ (1 - 2 / (d : ℝ)) ≤ B * Γ / s := by
    rw [Real.rpow_sub hn, Real.rpow_one, div_le_div_iff₀ (by positivity) hs]
    simpa only [mul_comm n s] using htotal
  have hprod : (1 - 2 / (d : ℝ)) * p = 1 := by
    dsimp [p, squareExponent]
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) - 2 ≠ 0 by linarith]
  have h := Real.rpow_le_rpow (by positivity) hnp hp.le
  rwa [← Real.rpow_mul hn.le, hprod, Real.rpow_one] at h

private theorem integral_level (b : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∫ s in (0 : ℝ)..1, (Iio b).indicator (fun s : ℝ => 2 * s) s) = b ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have h : Iio b ∩ Ioo (0 : ℝ) 1 = Ioo 0 b := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨hs, hs₀, _⟩ => ⟨hs₀, hs⟩, fun ⟨hs₀, hs⟩ => ⟨hs, hs₀, hs.trans_le hb₁⟩⟩
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_const_mul, integral_id]
  ring

private def potentialSquareConstant (d : ℕ) : ℝ :=
  2 * (shellCount d + 1) ^ squareExponent d / (2 - squareExponent d)

/-- The layer-cake bound for the squared potential (lines 1456–1473). -/
private theorem potential_square_sum (hd : 6 < d) {U : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) (hP : ∀ w, potential m w ≤ 1)
    {Γ : ℝ} (hΓ : 0 < Γ) (hmass : (∑ u : U, m u) = Γ) (S : Finset (Site d)) :
    (∑ w ∈ S, potential m w ^ 2) ≤ potentialSquareConstant d * Γ ^ squareExponent d := by
  let p := squareExponent d
  let B := shellCount d + 1
  let f (w : Site d) := (Iio (potential m w)).indicator (fun s : ℝ => 2 * s)
  have hB : 0 < B := by have := shellCount_nonneg d; dsimp [B]; linarith
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have hp : p < 2 := by
    unfold p squareExponent
    exact (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hf (w : Site d) : IntervalIntegrable (f w) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((continuous_const.mul continuous_id).intervalIntegrable 0 1).1.indicator measurableSet_Iio)
  have hF : IntervalIntegrable (fun s : ℝ => ∑ w ∈ S, f w s) volume 0 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum S (fun w _ => hf w)
  have hg : IntervalIntegrable (fun s : ℝ => (2 * (B * Γ) ^ p) * s ^ (1 - p)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (show -1 < 1 - p by linarith)).const_mul _
  calc
    _ = ∫ s in (0 : ℝ)..1, ∑ w ∈ S, f w s := by
      rw [intervalIntegral.integral_finsetSum (fun w _ => hf w)]
      exact Finset.sum_congr rfl fun w _ => (integral_level _ (potential_nonneg hm w) (hP w)).symm
    _ ≤ ∫ s in (0 : ℝ)..1, (2 * (B * Γ) ^ p) * s ^ (1 - p) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hF hg
      intro s hs
      have hs₀ : 0 < s := hs.1
      calc
        (∑ w ∈ S, f w s) = ((S.filter fun w => s < potential m w).card : ℝ) * (2 * s) := by
          simp only [f, indicator, mem_Iio, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B * Γ / s) ^ p * (2 * s) :=
          mul_le_mul_of_nonneg_right (superlevel_card hd hm hΓ hmass hs₀ S) (by positivity)
        _ = _ := by
          rw [Real.div_rpow (by positivity) hs.1.le, Real.rpow_sub hs.1, Real.rpow_one]
          ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < 1 - p)),
        Real.one_rpow, Real.zero_rpow (by linarith : 1 - p + 1 ≠ 0), sub_zero,
        Real.mul_rpow hB.le hΓ.le]
      change _ = (2 * B ^ p / (2 - p)) * Γ ^ p
      rw [show 1 - p + 1 = 2 - p by ring]
      ring

private abbrev radius (x : Site d) : ℝ := 1 + (rad x : ℝ)

private theorem kernel_half (hd : (2 : ℝ) ≤ d) {x y : Site d} (h : radius x ≤ 2 * radius y) :
    k 2 y ≤ separationFactor d * k 2 x :=
  kernel_scale hd (by positivity) zero_lt_two h

/-- The distance comparisons in lines 1440–1443. -/
private theorem kernel_shift (hd : (2 : ℝ) ≤ d) {U : Finset (Site d)} {z : Site d}
    (hz : 2 * U.sup rad ≤ rad z) (u : U) :
    (2 : ℝ) ^ (2 - (d : ℝ)) * k 2 z ≤ k 2 (z - u.val) ∧
      k 2 (z - u.val) ≤ separationFactor d * k 2 z := by
  have hrad : (2 : ℝ) * (rad u.val : ℝ) ≤ rad z := by
    exact_mod_cast (show 2 * rad u.val ≤ rad z from (Nat.mul_le_mul_left 2 (Finset.le_sup u.property)).trans hz)
  have h₁ := rad_triangle z (0 : Site d) u.val
  have h₂ := rad_triangle z u.val (0 : Site d)
  simp only [rad_sub_rev (0 : Site d) u.val, sub_zero] at h₁ h₂
  constructor
  · have h : radius (z - u.val) ≤ 2 * radius z := by dsimp [radius]; linarith only [h₁, hrad, Nat.cast_nonneg (α := ℝ) (rad z)]
    have hk := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < radius (z - u.val)) h (sub_nonpos.mpr hd)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hk
    exact hk
  · exact kernel_half hd (by dsimp [radius]; linarith only [h₂, hrad])

private theorem potential_shift_le (hd : (2 : ℝ) ≤ d) {U : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) {Γ : ℝ} (hmass : (∑ u : U, m u) = Γ) {z : Site d}
    (hz : 2 * U.sup rad ≤ rad z) :
    potential m z ≤ (separationFactor d * Γ) * k 2 z := by
  calc
    _ ≤ ∑ u : U, (separationFactor d * k 2 z) * m u :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (kernel_shift hd hz u).2 (hm u)
    _ = _ := by rw [← Finset.mul_sum, hmass]; ring

private def convolutionRemainder (d : ℕ) (Γ : ℝ) : ℝ :=
  shellCount d * (separationFactor d ^ 2 * Γ) ^ 2

/-- Separate the convolution at half the distance to the source (lines 1475–1484). -/
private theorem potential_convolution (hd : 6 < d) {U : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) (hP : ∀ w, potential m w ≤ 1)
    {Γ : ℝ} (hΓ : 0 < Γ) (hmass : (∑ u : U, m u) = Γ) {z : Site d}
    (hz : 4 * U.sup rad ≤ rad z) :
    (∑' w : Site d, k 2 (z - w) * potential m w ^ 2) ≤
      (separationFactor d * potentialSquareConstant d) * Γ ^ squareExponent d * k 2 z +
      convolutionRemainder d Γ * radius z ^ (6 - 2 * (d : ℝ)) := by
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hs : 0 < separationFactor d := by unfold separationFactor; positivity
  apply Real.tsum_le_of_sum_le (fun w => mul_nonneg (kernel_pos _).le (sq_nonneg _))
  intro S
  let F := S.filter fun w => rad z ≤ 2 * rad (z - w)
  let N := S \ F
  have hNear (w : Site d) (hw : w ∈ N) : 2 * rad (z - w) < rad z := by
    have h := Finset.mem_sdiff.mp hw
    exact lt_of_not_ge fun hn => h.2 (Finset.mem_filter.mpr ⟨h.1, hn⟩)
  have hF : (∑ w ∈ F, k 2 (z - w) * potential m w ^ 2) ≤
      (separationFactor d * potentialSquareConstant d) * Γ ^ squareExponent d * k 2 z := by
    calc
      _ ≤ ∑ w ∈ F, (separationFactor d * k 2 z) * potential m w ^ 2 := by
        refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right (kernel_half hd₂ ?_) (sq_nonneg _)
        have h : (rad z : ℝ) ≤ 2 * (rad (z - w) : ℝ) :=
          by exact_mod_cast (Finset.mem_filter.mp hw).2
        dsimp [radius]
        linarith only [h]
      _ ≤ (separationFactor d * k 2 z) * (potentialSquareConstant d * Γ ^ squareExponent d) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (potential_square_sum hd hm hP hΓ hmass F)
          (mul_nonneg hs.le (kernel_pos _).le)
      _ = _ := by ring
  have hK : (∑ w ∈ N, k 2 (z - w)) ≤ shellCount d * radius z ^ 2 := by
    have h := kernel_sum_radius (d := d) (by omega) (N.image (fun w => z - w))
      (n := rad z + 1) (fun x hx => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        dsimp [shellRadius]
        have := hNear w hw
        omega)
    rw [Finset.sum_image (by intro a _ b _ hab; exact sub_right_injective hab)] at h
    simpa only [radius, Nat.cast_add, Nat.cast_one, add_comm] using h
  have hN : (∑ w ∈ N, k 2 (z - w) * potential m w ^ 2) ≤
      convolutionRemainder d Γ * radius z ^ (6 - 2 * (d : ℝ)) := by
    calc
      _ ≤ ∑ w ∈ N, k 2 (z - w) * ((separationFactor d ^ 2 * Γ) * k 2 z) ^ 2 := by
        refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (kernel_pos _).le
        have ht : rad z ≤ rad (z - w) + rad w := by
          exact_mod_cast (by simpa only [sub_zero] using rad_triangle z w (0 : Site d) :
            (rad z : ℝ) ≤ (rad (z - w) : ℝ) + (rad w : ℝ))
        have hwFar : rad z ≤ 2 * rad w := by have := hNear w hw; omega
        have hwU : 2 * U.sup rad ≤ rad w := by omega
        have hk : k 2 w ≤ separationFactor d * k 2 z := by
          have h : (rad z : ℝ) ≤ 2 * (rad w : ℝ) := by exact_mod_cast hwFar
          apply kernel_half hd₂
          dsimp [radius]
          linarith only [h]
        apply pow_le_pow_left₀ (potential_nonneg hm w) _ 2
        refine (potential_shift_le hd₂ hm hmass hwU).trans ?_
        convert mul_le_mul_of_nonneg_left hk (mul_nonneg hs.le hΓ.le) using 1
        ring
      _ ≤ (shellCount d * radius z ^ 2) * ((separationFactor d ^ 2 * Γ) * k 2 z) ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)
      _ = _ := by
        change (shellCount d * radius z ^ (2 : ℕ)) *
            ((separationFactor d ^ 2 * Γ) * radius z ^ (2 - (d : ℝ))) ^ (2 : ℕ) = _
        rw [mul_pow, mul_mul_mul_comm, ← Real.rpow_natCast (radius z) 2,
          ← Real.rpow_natCast (radius z ^ (2 - (d : ℝ))) 2,
          ← Real.rpow_mul (by positivity : 0 ≤ radius z), ← Real.rpow_add (by positivity : 0 < radius z)]
        simp only [Nat.cast_ofNat, convolutionRemainder]
        rw [show (2 : ℝ) + (2 - d) * 2 = 6 - 2 * d by ring]
  have hsplit : N ∪ F = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
  rw [← hsplit, Finset.sum_union disjoint_sdiff_self_left]
  exact (add_le_add hN hF).trans_eq (add_comm _ _)

/-- After division by the distant kernel, the contribution from the near part
of the convolution tends to zero (line 1481). -/
private theorem normalized_remainder_tendsto (hd : 6 < d) (Γ : ℝ) :
    Tendsto (fun n : ℕ => convolutionRemainder d Γ * (1 + (n : ℝ)) ^ (4 - (d : ℝ))) atTop (𝓝 0) := by
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have ha : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    linarith
  have h := (tendsto_rpow_neg_atTop (show 0 < (d : ℝ) - 4 by linarith)).comp ha
  simp only [neg_sub, Function.comp_def] at h
  simpa only [mul_zero] using tendsto_const_nhds.mul h

private theorem connection_event_mono {A B : Set (Site d)} (h : A ⊆ B) (x y : Site d) :
    connectionEvent (R := R) A x y ⊆ connectionEvent B x y := by
  rintro ω ⟨hx, hy, hp⟩
  exact ⟨h hx, h hy, Relation.ReflTransGen.mono
    (fun _ _ he => ⟨h he.1, h he.2.1, he.2.2⟩) _ _ hp⟩

private theorem box_connection_tendsto (x y : Site d) :
    Tendsto (fun n : ℕ => connectionProb R (finiteBox (0 : Site d) n) x y) atTop
      (𝓝 (connectionProb R univ x y)) := by
  let B (n : ℕ) : Set (Site d) := finiteBox (0 : Site d) n
  have hB (n : ℕ) (u : Site d) : u ∈ B n ↔ rad u ≤ n := by
    rw [show u ∈ B n ↔ u ∈ WP2.box (0 : Site d) n from mem_finiteBox _ _ _]
    change rad (u - 0) ≤ n ↔ _
    rw [sub_zero]
  have hMono : Monotone B := fun n m h u hu => (hB m u).mpr ((hB n u).mp hu |>.trans h)
  have hUnion : (⋃ n, connectionEvent (R := R) (B n) x y) = connectionEvent univ x y := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => connection_event_mono (subset_univ _) x y
    · intro ω hω
      have hp := hω.2.2
      clear hω
      refine mem_iUnion.mpr ?_
      induction hp with
      | refl => exact ⟨rad x, (hB _ _).mpr le_rfl, (hB _ _).mpr le_rfl, .refl⟩
      | @tail u v _ huv ih =>
        obtain ⟨n, hn⟩ := ih
        let m := max n (rad v)
        have hprev := connection_event_mono (R := R) (hMono (show n ≤ m from le_max_left ..)) x u hn
        have hv : v ∈ B m := (hB m v).mpr (le_max_right ..)
        exact ⟨m, hprev.1, hv, hprev.2.2.tail ⟨hprev.2.1, hv, huv.2.2⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := spreadLaw d R)
    (s := fun n => connectionEvent (B n) x y)
    (fun _ _ h => connection_event_mono (hMono h) x y)
  rw [hUnion] at hlim
  exact (ENNReal.continuousAt_toReal (measure_ne_top (spreadLaw d R) _)).tendsto.comp hlim

private def weightedCount (R : ℕ) {U : Finset (Site d)} (m : U → ℝ)
    (W : Set (Site d)) (z : Site d) (ω : SpreadWgt d R) : ℝ :=
  ∑ u : U, (connectionEvent W z u.val).indicator (fun _ => m u) ω

private theorem weightedCount_integrable {U : Finset (Site d)} (m : U → ℝ)
    (W : Set (Site d)) (z : Site d) :
    Integrable (weightedCount R m W z) (spreadLaw d R) := by
  unfold weightedCount
  exact integrable_finsetSum (Finset.univ : Finset U) fun u _ =>
    (integrable_const (m u)).indicator (measurable_connectionEvent ..)

private theorem setIntegral_weightedCount {U : Finset (Site d)} (m : U → ℝ)
    (W : Set (Site d)) (z : Site d) (K : Set (SpreadWgt d R)) :
    (∫ ω in K, weightedCount R m W z ω ∂spreadLaw d R) =
      ∑ u : U, m u * (spreadLaw d R).real (K ∩ connectionEvent W z u.val) := by
  unfold weightedCount
  rw [integral_finsetSum _ (fun u _ => (integrable_const _).indicator (measurable_connectionEvent ..))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_indicator_const _ (measurable_connectionEvent ..),
    measureReal_restrict_apply (measurable_connectionEvent ..), smul_eq_mul, inter_comm, mul_comm]

private theorem weightedCount_square {U : Finset (Site d)} (m : U → ℝ)
    (W : Set (Site d)) (z : Site d) (ω : SpreadWgt d R) :
    weightedCount R m W z ω ^ 2 = ∑ u : U, ∑ v : U,
      (connectionEvent W z u.val ∩ connectionEvent W z v.val).indicator (fun _ => m u * m v) ω := by
  unfold weightedCount
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : ω ∈ connectionEvent W z u.val <;> by_cases hv : ω ∈ connectionEvent W z v.val <;>
    simp [indicator, hu, hv]

private theorem weightedCount_square_integrable {U : Finset (Site d)} (m : U → ℝ)
    (W : Set (Site d)) (z : Site d) :
    Integrable (fun ω => weightedCount R m W z ω ^ 2) (spreadLaw d R) := by
  simp_rw [weightedCount_square]
  exact integrable_finsetSum (Finset.univ : Finset U) fun u _ =>
    integrable_finsetSum (Finset.univ : Finset U) fun v _ =>
      (integrable_const (m u * m v)).indicator
        ((measurable_connectionEvent ..).inter (measurable_connectionEvent ..))

/-- The second moment before conditioning, using the three-branch BK bound (lines 1447–1453). -/
private theorem weightedCount_square_bound (hd : 6 < d) {U : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) {C : ℝ} (hC : 0 < C)
    (hHigh : ∀ x y : Site d, connectionProb R univ x y ≤ C * k 2 (x - y))
    (W : Set (Site d)) (z : Site d) :
    (∫ ω, weightedCount R m W z ω ^ 2 ∂spreadLaw d R) ≤
      C ^ 3 * ∑' w : Site d, k 2 (z - w) * potential m w ^ 2 := by
  let f (u v : U) (w : Site d) := (m u * m v) * (C ^ 3 * junctionKernel z u.val v.val w)
  have hf (u v : U) : Summable (f u v) :=
    ((junction_summable hd z u.val v.val).mul_left (C ^ 3)).mul_left (m u * m v)
  have hi (u v : U) : Integrable (fun ω : SpreadWgt d R =>
      (connectionEvent W z u.val ∩ connectionEvent W z v.val).indicator (fun _ => m u * m v) ω)
      (spreadLaw d R) :=
    (integrable_const _).indicator ((measurable_connectionEvent ..).inter (measurable_connectionEvent ..))
  simp_rw [weightedCount_square]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ fun v _ => hi u v)]
  simp_rw [integral_finsetSum _ (fun v _ => hi _ v)]
  calc
    _ ≤ ∑ u : U, ∑ v : U, ∑' w, f u v w := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      rw [integral_indicator_const _ ((measurable_connectionEvent ..).inter (measurable_connectionEvent ..)),
        smul_eq_mul, mul_comm]
      change _ ≤ ∑' w, (m u * m v) * (C ^ 3 * junctionKernel z u.val v.val w)
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (triplet_bound hC hd hHigh W z u.val v.val)
        (mul_nonneg (hm u) (hm v))
    _ = ∑' w, ∑ u : U, ∑ v : U, f u v w := by
      rw [Summable.tsum_finsetSum (fun u _ => summable_sum fun v _ => hf u v)]
      exact Finset.sum_congr rfl fun u _ => (Summable.tsum_finsetSum (fun v _ => hf u v)).symm
    _ = _ := by
      rw [← tsum_mul_left]
      refine tsum_congr fun w => ?_
      simp only [f, junctionKernel, kernel_sub_comm 2 w z, potential, pow_two,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

private theorem cluster_partition (A : Finset (Site d)) (z : Site d) :
    (⋃ C : A.powerset, clusterEvent R A C.val z) = univ := by
  refine eq_univ_of_forall fun ω => ?_
  let C := A.filter fun u => u ∈ exteriorCriticalCluster ω (A : Set (Site d)) z
  refine mem_iUnion.mpr ⟨⟨C, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_⟩
  change exteriorCriticalCluster ω (A : Set (Site d)) z = C
  ext u
  exact ⟨fun h => Finset.mem_filter.mpr ⟨h.2.1, h⟩, fun h => (Finset.mem_filter.mp h).2⟩

private theorem cluster_partition_disjoint (A : Finset (Site d)) (z : Site d) :
    Pairwise (fun C D : A.powerset => Disjoint (clusterEvent R A C.val z) (clusterEvent R A D.val z)) := by
  intro C D h
  refine Set.disjoint_left.mpr fun ω hω hω' => h (Subtype.ext (Finset.coe_injective ?_))
  exact (show exteriorCriticalCluster ω (A : Set (Site d)) z = C.val from hω).symm.trans hω'

private abbrev clusterMass (R : ℕ) (A : Finset (Site d)) (z : Site d) (C : A.powerset) : ℝ :=
  (spreadLaw d R).real (clusterEvent R A C.val z)

private theorem mean_square_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {Y : Ω → ℝ} (hY : Integrable Y ν) (hY₂ : Integrable (fun ω => Y ω ^ 2) ν) :
    ν.real univ * ((∫ ω, Y ω ∂ν) / ν.real univ) ^ 2 ≤ ∫ ω, Y ω ^ 2 ∂ν := by
  let p := ν.real univ
  let Z := (∫ ω, Y ω ∂ν) / p
  change p * Z ^ 2 ≤ _
  by_cases hp : p = 0
  · rw [hp, zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  have hZ : Z * p = ∫ ω, Y ω ∂ν := div_mul_cancel₀ _ hp
  have h : 0 ≤ ∫ ω, (Y ω - Z) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have heq : (∫ ω, (Y ω - Z) ^ 2 ∂ν) =
      (∫ ω, Y ω ^ 2 ∂ν) - (2 * Z) * (∫ ω, Y ω ∂ν) + p * Z ^ 2 := by
    calc
      _ = ∫ ω, Y ω ^ 2 - (2 * Z) * Y ω + Z ^ 2 ∂ν := by
        exact integral_congr_ae (ae_of_all _ fun _ => by ring)
      _ = _ := by
        have hSub : Integrable (fun ω => Y ω ^ 2 - (2 * Z) * Y ω) ν :=
          hY₂.sub (hY.const_mul _)
        rw [integral_add hSub (integrable_const (Z ^ 2)),
          integral_sub hY₂ (hY.const_mul (2 * Z)), integral_const_mul, integral_const, smul_eq_mul]
  rw [heq, ← hZ] at h
  nlinarith only [h]

/-- Finite-window conditioning preserves the mean and decreases the second moment
(lines 1436–1447). -/
private theorem slice_moments {W U : Finset (Site d)} (m : U → ℝ) (z : Site d) :
    let A := W \ U
    (∑ C : A.powerset, clusterMass R A z C * sliceMean R m W z C.val) =
      (∫ ω, weightedCount R m W z ω ∂spreadLaw d R) ∧
    (∑ C : A.powerset, clusterMass R A z C * sliceMean R m W z C.val ^ 2) ≤
      ∫ ω, weightedCount R m W z ω ^ 2 ∂spreadLaw d R := by
  let A := W \ U
  let K (C : A.powerset) := clusterEvent R A C.val z
  let μ := spreadLaw d R
  let Y := weightedCount R m W z
  have hY : Integrable Y μ := weightedCount_integrable ..
  have hY₂ : Integrable (fun ω => Y ω ^ 2) μ := weightedCount_square_integrable ..
  have hK (C : A.powerset) : MeasurableSet (K C) := measurableSet_exteriorCluster_eq ..
  have hZ (C : A.powerset) : sliceMean R m W z C.val =
      (∫ ω in K C, Y ω ∂μ) / μ.real (K C) := by
    rw [setIntegral_weightedCount]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← setIntegral_univ, ← cluster_partition (R := R) A z,
      integral_iUnion_fintype hK (cluster_partition_disjoint A z) (fun _ => hY.integrableOn)]
    refine Finset.sum_congr rfl fun C _ => ?_
    change μ.real (K C) * _ = _
    rw [hZ]
    by_cases hp : μ.real (K C) = 0
    · have hNull : μ (K C) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hp
      simp [Measure.restrict_eq_zero.mpr hNull, hp]
    · rw [mul_comm, div_mul_cancel₀ _ hp]
  · rw [← setIntegral_univ, ← cluster_partition (R := R) A z,
      integral_iUnion_fintype hK (cluster_partition_disjoint A z) (fun _ => hY₂.integrableOn)]
    refine Finset.sum_le_sum fun C _ => ?_
    change μ.real (K C) * sliceMean R m W z C.val ^ 2 ≤ ∫ ω in K C, Y ω ^ 2 ∂μ
    rw [hZ, ← measureReal_restrict_apply_univ (K C)]
    exact mean_square_le hY.integrableOn hY₂.integrableOn

private theorem first_moment_window {U : Finset (Site d)} {c C Γ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hd : (2 : ℝ) ≤ d) {m : U → ℝ} (hm : ∀ u, 0 ≤ m u)
    (hΓ : 0 < Γ) (hMass : (∑ u : U, m u) = Γ)
    (hLow : ∀ x y : Site d, c * k 2 (x - y) ≤ connectionProb R univ x y)
    (hHigh : ∀ x y : Site d, connectionProb R univ x y ≤ C * k 2 (x - y))
    {z : Site d} (hz : z ∉ U) (hzFar : 2 * U.sup rad ≤ rad z) :
    ∃ W : Finset (Site d), z ∈ W \ U ∧
      (c * (2 : ℝ) ^ (2 - (d : ℝ)) / 2) * Γ * k 2 z ≤
        (∫ ω, weightedCount R m W z ω ∂spreadLaw d R) ∧
      (∫ ω, weightedCount R m W z ω ∂spreadLaw d R) ≤
        (C * separationFactor d) * Γ * k 2 z := by
  let a := c * (2 : ℝ) ^ (2 - (d : ℝ))
  have ha : 0 < a := by dsimp [a]; positivity
  have hBulk : a * Γ * k 2 z ≤ bulkPotential R m z := calc
    _ = ∑ u : U, m u * (c * ((2 : ℝ) ^ (2 - (d : ℝ)) * k 2 z)) := by
      rw [← Finset.sum_mul, hMass]
      dsimp [a]
      ring
    _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (kernel_shift hd hzFar u).1 hc.le).trans (hLow _ _)) (hm u)
  let B (n : ℕ) := finiteBox (0 : Site d) n
  have hInt (V : Finset (Site d)) :
      (∫ ω, weightedCount R m V z ω ∂spreadLaw d R) =
        ∑ u : U, m u * connectionProb R V z u.val := by
    rw [← setIntegral_univ, setIntegral_weightedCount]
    simp only [univ_inter]
  have hLim : Tendsto (fun n => ∫ ω, weightedCount R m (B n) z ω ∂spreadLaw d R) atTop
      (𝓝 (bulkPotential R m z)) := by
    simp only [hInt]
    exact tendsto_finsetSum _ fun u _ => tendsto_const_nhds.mul (box_connection_tendsto z u.val)
  have hHalf : (a / 2) * Γ * k 2 z < bulkPotential R m z := by
    apply lt_of_lt_of_le _ hBulk
    have hP := mul_pos (mul_pos ha hΓ) (kernel_pos z)
    linarith only [hP]
  obtain ⟨n, hn, hLo⟩ := ((eventually_ge_atTop (rad z)).and (hLim.eventually_const_lt hHalf)).exists
  refine ⟨B n, Finset.mem_sdiff.mpr ⟨(mem_finiteBox ..).mpr (by
    change rad (z - 0) ≤ n
    simpa only [sub_zero] using hn), hz⟩,
    hLo.le, ?_⟩
  rw [hInt]
  calc
    _ ≤ ∑ u : U, m u * (C * (separationFactor d * k 2 z)) := by
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hm u)
      exact (measureReal_mono (connection_event_mono (subset_univ _) z u.val)).trans
        ((hHigh _ _).trans (mul_le_mul_of_nonneg_left (kernel_shift hd hzFar u).2 hC.le))
    _ = _ := by rw [← Finset.sum_mul, hMass]; ring

private theorem second_moment_window (hd : 6 < d) {U : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) (hP : ∀ w, potential m w ≤ 1)
    {Γ : ℝ} (hΓ : 0 < Γ) (hMass : (∑ u : U, m u) = Γ)
    {C : ℝ} (hC : 0 < C)
    (hHigh : ∀ x y : Site d, connectionProb R univ x y ≤ C * k 2 (x - y)) :
    ∃ N : ℕ, ∀ z : Site d, N ≤ rad z → ∀ W : Finset (Site d),
      (∫ ω, weightedCount R m W z ω ^ 2 ∂spreadLaw d R) ≤
        (C ^ 3 * (separationFactor d * potentialSquareConstant d + 1)) *
          Γ ^ squareExponent d * k 2 z := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((normalized_remainder_tendsto hd Γ).eventually_lt_const
    (Real.rpow_pos_of_pos hΓ (squareExponent d)))
  refine ⟨max n (4 * U.sup rad), fun z hz W => ?_⟩
  have hRem : convolutionRemainder d Γ * radius z ^ (6 - 2 * (d : ℝ)) ≤
      Γ ^ squareExponent d * k 2 z := by
    rw [show (6 : ℝ) - 2 * d = (4 - d) + (2 - d) by ring,
      Real.rpow_add (by positivity : 0 < radius z), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hn (rad z) ((le_max_left ..).trans hz)).le (kernel_pos z).le
  calc
    _ ≤ C ^ 3 * ∑' w : Site d, k 2 (z - w) * potential m w ^ 2 :=
      weightedCount_square_bound hd hm hC hHigh W z
    _ ≤ C ^ 3 * ((separationFactor d * potentialSquareConstant d) * Γ ^ squareExponent d * k 2 z +
          Γ ^ squareExponent d * k 2 z) :=
      mul_le_mul_of_nonneg_left
        ((potential_convolution hd hm hP hΓ hMass ((le_max_right ..).trans hz)).trans
          (add_le_add (le_refl _) hRem)) (by positivity)
    _ = _ := by ring

/-- Given a cluster, the boundary mark events use independent labels (line 1489). -/
private theorem marked_cluster_sum_le {W U : Finset (Site d)} {z : Site d}
    (hz : z ∈ W \ U) (b : unitInterval) :
    let A := W \ U
    (∑ C : A.powerset, clusterMass R A z C *
      (1 - (1 - (b : ℝ)) ^ (contactPairs R C.val U).card)) ≤ markedHitProb R U b z := by
  let A := W \ U
  let μ := spreadLaw d R
  let K (C : A.powerset) := clusterEvent R A C.val z
  let I (C : A.powerset) := contactBonds R C.val U
  have hSub (C : A.powerset) : C.val ⊆ A := Finset.mem_powerset.mp C.property
  have hCards (C : A.powerset) : (I C).card = (contactPairs R C.val U).card :=
    contactBonds_card (Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hSub C hx)).2)
  have hInd (C : A.powerset) :
      Disjoint (clusterLabels R A C.val) ((I C : Finset _) : Set _) := by
    refine Set.disjoint_left.mpr fun e he hi => ?_
    obtain ⟨v, hv, hvU⟩ := (contactBond_across hi).2
    exact (Finset.mem_sdiff.mp (he.1 v hv)).2 hvU
  have hCell (C : A.powerset) : μ.real (K C ∩ markEvent (I C) b) =
      clusterMass R A z C * (1 - (1 - (b : ℝ)) ^ (contactPairs R C.val U).card) := by
    rw [spreadLaw_real_inter (hInd C) (cluster_info hz) (markEvent_info (I C) b),
      markEvent_real, hCards]
  have hCover : (⋃ C : A.powerset, K C ∩ markEvent (I C) b) ⊆
      {ω | ∃ u ∉ U, ∃ v ∈ U, spreadAdj R u v ∧ spreadWeight ω u v ≤ (b : ℝ) ∧
        connectedIn (U : Set (Site d))ᶜ (spreadOpened ω (spreadPc d R : ℝ)) z u} := by
    intro ω hω
    obtain ⟨C, hK, hMark⟩ := mem_iUnion.mp hω
    obtain ⟨e, he, hb⟩ := hMark
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hu, hv, ha⟩ := mem_contactPairs.mp f.property
    have hu' : f.val.1 ∈ exteriorCriticalCluster ω (A : Set (Site d)) z := hK.symm ▸ hu
    refine ⟨f.val.1, (Finset.mem_sdiff.mp (hSub C hu)).2, f.val.2, hv, ha, ?_, ?_⟩
    · exact (spreadWeight_eq_label ω ha).symm ▸ hb
    · exact connection_event_mono (fun x hx => (Finset.mem_sdiff.mp hx).2) _ _ hu'
  have hDis : Pairwise (fun C D : A.powerset =>
      Disjoint (K C ∩ markEvent (I C) b) (K D ∩ markEvent (I D) b)) :=
    fun _ _ h => (cluster_partition_disjoint (R := R) A z h).mono inter_subset_left inter_subset_left
  calc
    _ = μ.real (⋃ C : A.powerset, K C ∩ markEvent (I C) b) := by
      rw [measureReal_iUnion_fintype hDis (fun C => (measurableSet_exteriorCluster_eq ..).inter
        (labelInfo_le _ _ (markEvent_info (I C) b)))]
      exact Finset.sum_congr rfl fun C _ => (hCell C).symm
    _ ≤ _ := measureReal_mono hCover

/-- Bernoulli's inequality gives the rational mark bound of lines 1490–1495. -/
private theorem mark_count_lower {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1) (n : ℕ) :
    b * (n : ℝ) / (1 + b * (n : ℝ)) ≤ 1 - (1 - b) ^ n := by
  have hInv : 1 - b ≤ (1 + b)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg b])
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hb₁) hInv n
  rw [inv_pow] at hp
  have hPow : (1 - b) ^ n ≤ (1 + (n : ℝ) * b)⁻¹ :=
    hp.trans (inv_anti₀ (by positivity) (one_add_mul_le_pow (by linarith : -2 ≤ b) n))
  calc
    _ = 1 - (1 + (n : ℝ) * b)⁻¹ := by
      have h : 0 < 1 + (n : ℝ) * b := by positivity
      rw [mul_comm b]
      field_simp
      ring
    _ ≤ _ := sub_le_sub_left hPow 1

private theorem mark_slice_lower {b L Z : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hL : 1 ≤ L) (hZ : 0 ≤ Z) {n : ℕ} (hZN : Z ≤ L * n) :
    (b / L) * (Z / (1 + b * Z)) ≤ 1 - (1 - b) ^ n := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hNum : 0 ≤ b * Z / L := by positivity
  have hNum_le : b * Z / L ≤ b * (n : ℝ) := by
    apply (div_le_iff₀ hLp).mpr
    calc
      _ ≤ b * (L * n) := mul_le_mul_of_nonneg_left hZN hb
      _ = _ := by ring
  calc
    _ = (b * Z / L) / (1 + b * Z) := by ring
    _ ≤ (b * Z / L) / (1 + b * Z / L) :=
      div_le_div_of_nonneg_left hNum (by positivity)
        (add_le_add (le_refl _) (div_le_self (by positivity) hL))
    _ ≤ b * (n : ℝ) / (1 + b * (n : ℝ)) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hNum_le])
    _ ≤ _ := mark_count_lower hb hb₁ n

/-- The two weighted factors in the Cauchy–Schwarz step (lines 1496–1501). -/
private theorem moment_cauchy_schwarz {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 ≤ b)
    (p Z : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hZ : ∀ i, 0 ≤ Z i) :
    (∑ i, p i * Z i) ^ 2 ≤
      (∑ i, p i * (Z i / (1 + b * Z i))) *
        ((∑ i, p i * Z i) + b * ∑ i, p i * Z i ^ 2) := by
  have hSum : (∑ i, p i * (Z i * (1 + b * Z i))) =
      (∑ i, p i * Z i) + b * ∑ i, p i * Z i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← hSum]
  have hPos (i : ι) : 0 < 1 + b * Z i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hb (hZ i))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (hp i) (div_nonneg (hZ i) (hPos i).le))
    (fun i _ => mul_nonneg (hp i) (mul_nonneg (hZ i) (hPos i).le)) (fun i _ => ?_)
  apply le_of_eq
  calc
    _ = (p i * Z i) ^ 2 * ((1 + b * Z i) / (1 + b * Z i)) :=
      by rw [div_self (hPos i).ne', mul_one]
    _ = _ := by ring

/-- The marked probability controls the moment ratio in a finite window (lines 1487–1505). -/
private theorem moments_to_marked {U W : Finset (Site d)} {m : U → ℝ}
    (hm : ∀ u, 0 ≤ m u) (hP : ∀ w, potential m w ≤ 1) {C₀ : ℝ} (h₀ : 0 ≤ C₀)
    (hHigh : ∀ x y : Site d, connectionProb R univ x y ≤ C₀ * k 2 (x - y))
    {z : Site d} (hz : z ∈ W \ U) (b : unitInterval) :
    let E₁ := ∫ ω, weightedCount R m W z ω ∂spreadLaw d R
    let E₂ := ∫ ω, weightedCount R m W z ω ^ 2 ∂spreadLaw d R
    ((b : ℝ) / max C₀ 1) * E₁ ^ 2 ≤ markedHitProb R U b z * (E₁ + (b : ℝ) * E₂) := by
  let A := W \ U
  let L := max C₀ 1
  let p (C : A.powerset) := clusterMass R A z C
  let Z (C : A.powerset) := sliceMean R m W z C.val
  let F := ∑ C, p C * (Z C / (1 + (b : ℝ) * Z C))
  let M₁ := ∑ C, p C * Z C
  let M₂ := ∑ C, p C * Z C ^ 2
  have hp (C : A.powerset) : 0 ≤ p C := measureReal_nonneg
  have hZ (C : A.powerset) : 0 ≤ Z C := sliceMean_nonneg m hm z
  have hL : 1 ≤ L := le_max_right ..
  have hb : 0 ≤ (b : ℝ) := b.property.1
  have hMark : ((b : ℝ) / L) * F ≤ markedHitProb R U b z := by
    refine le_trans ?_ (marked_cluster_sum_le hz b)
    dsimp only [F]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun C _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hp C)
    refine mark_slice_lower hb b.property.2 hL (hZ C) ?_
    exact (sliceMean_le hm hP h₀ hHigh hz (Finset.mem_powerset.mp C.property)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
  have hNonneg : 0 ≤ M₁ + (b : ℝ) * M₂ :=
    add_nonneg (Finset.sum_nonneg fun C _ => mul_nonneg (hp C) (hZ C))
      (mul_nonneg hb (Finset.sum_nonneg fun C _ => mul_nonneg (hp C) (sq_nonneg _)))
  have hCS : M₁ ^ 2 ≤ F * (M₁ + (b : ℝ) * M₂) := moment_cauchy_schwarz hb p Z hp hZ
  obtain ⟨hFirst, hSecond⟩ := slice_moments (R := R) (W := W) m z
  dsimp only
  rw [← hFirst]
  calc
    _ ≤ ((b : ℝ) / L) * (F * (M₁ + (b : ℝ) * M₂)) :=
      mul_le_mul_of_nonneg_left hCS (div_nonneg hb (zero_le_one.trans hL))
    _ = (((b : ℝ) / L) * F) * (M₁ + (b : ℝ) * M₂) := by ring
    _ ≤ markedHitProb R U b z * (M₁ + (b : ℝ) * M₂) :=
      mul_le_mul_of_nonneg_right hMark hNonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hSecond hb)) measureReal_nonneg

private theorem markedHit_bounded (hd : (2 : ℝ) ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hHigh : ∀ x y : Site d, connectionProb R univ x y ≤ C * k 2 (x - y))
    (U : Finset (Site d)) (b : ℝ) :
    ∃ M : ℝ, ∃ N : ℕ, ∀ z : Site d, N ≤ rad z → markedHitProb R U b z / k 2 z ≤ M := by
  let F := ports R U (U : Set (Site d))ᶜ
  let T := F.image Prod.snd
  refine ⟨(F.card : ℝ) * (C * separationFactor d), 2 * T.sup rad, fun z hz => ?_⟩
  apply (div_le_iff₀ (kernel_pos z)).mpr
  have hCover : {ω : SpreadWgt d R | ∃ u ∉ U, ∃ v ∈ U, spreadAdj R u v ∧ spreadWeight ω u v ≤ b ∧
      connectedIn (U : Set (Site d))ᶜ (spreadOpened ω (spreadPc d R : ℝ)) z u} ⊆
      ⋃ e : F, connectionEvent univ z e.val.2 := by
    rintro ω ⟨u, hu, v, hv, ha, _, hp⟩
    let e : F := ⟨(v, u), mem_ports.mpr ⟨hv, hu, SimpleGraph.Adj.symm (G := spreadGraph d R) ha⟩⟩
    exact mem_iUnion.mpr ⟨e, connection_event_mono (subset_univ _) _ _ hp⟩
  calc
    _ ≤ ∑ e : F, connectionProb R univ z e.val.2 :=
      (measureReal_mono hCover).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _e : F, (C * separationFactor d) * k 2 z := by
      refine Finset.sum_le_sum fun e _ => (hHigh _ _).trans ?_
      let u : T := ⟨e.val.2, Finset.mem_image.mpr ⟨e.val, e.property, rfl⟩⟩
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (kernel_shift hd hz u).2 hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring

private theorem far_filter_neBot (hd : 0 < d) (U : Finset (Site d)) :
    NeBot (Filter.comap (fun z : {z : Site d // z ∉ U} => rad z.val) atTop) := by
  apply comap_neBot
  intro S hS
  obtain ⟨N, hN⟩ := eventually_atTop.mp hS
  let r := max N (U.sup rad + 1)
  let z : Site d := fun _ => (r : ℤ)
  let i : Fin d := ⟨0, hd⟩
  have hz : rad z = r := by
    apply le_antisymm ((WP2.ModelChecks.rad_le_iff z r).mpr fun i => by simp [z])
    have h := Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i)
    simpa only [WP2.rad, z, Int.natAbs_natCast] using h
  have hzU : z ∉ U := by
    intro hu
    have h := Finset.le_sup (f := rad) hu
    have h' : U.sup rad + 1 ≤ r := le_max_right ..
    omega
  exact ⟨⟨z, hzU⟩, hz ▸ hN r (le_max_left ..)⟩

/-- Result 11 needs no external input: the mean-field comparison it uses is part of
MeanField, and the moment bound of result 22 is not needed. -/
theorem softFarHit_proved : paperLemSoftFarHit := by
  intro d R mf
  obtain ⟨c, C, hc, hC, hLow, hHigh⟩ := bulk_bounds mf
  have hd' : (6 : ℝ) < d := by exact_mod_cast mf.dim_gt_six
  have hs : 0 < separationFactor d := by unfold separationFactor; positivity
  let a := c * (2 : ℝ) ^ (2 - (d : ℝ)) / 2
  let L := max C 1
  let B := C ^ 3 * (separationFactor d * potentialSquareConstant d + 1)
  let M := max (C * separationFactor d) B
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right ..)
  have hM : 0 < M := (mul_pos hC hs).trans_le (le_max_left ..)
  refine ⟨a ^ 2 / (L * M), by positivity, fun U hU δ hδ hδ₁ => ?_⟩
  let b : unitInterval := ⟨δ, hδ.le, hδ₁⟩
  let Γ := Cap U
  obtain ⟨m, hm, hP, hMass⟩ := equilibrium U
  have hΓ : 0 < Γ := cap_positive mf U hU
  have hγ : squareExponent d = 1 + capExponent d := by
    unfold squareExponent capExponent
    field_simp [show (d : ℝ) - 2 ≠ 0 by linarith]
    ring
  have hΓp : Γ ^ squareExponent d = Γ * Γ ^ capExponent d := by
    rw [hγ, Real.rpow_add hΓ, Real.rpow_one]
  obtain ⟨N₂, h₂⟩ := second_moment_window mf.dim_gt_six hm hP hΓ hMass hC hHigh
  obtain ⟨Q, N₀, h₀⟩ := markedHit_bounded (by linarith) hC.le hHigh U δ
  let l := Filter.comap (fun z : {z : Site d // z ∉ U} => rad z.val) atTop
  have : NeBot l := far_filter_neBot (by have := mf.dim_gt_six; omega) U
  have hrad : Tendsto (fun z : {z : Site d // z ∉ U} => rad z.val) l atTop := tendsto_comap
  apply le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le l
    ((hrad.eventually (eventually_ge_atTop N₀)).mono fun z hz => h₀ z.val hz))
  filter_upwards [hrad.eventually (eventually_ge_atTop N₂),
    hrad.eventually (eventually_ge_atTop (2 * U.sup rad))] with z hz₂ hz₁
  obtain ⟨W, hzW, hFirst, hFirst'⟩ :=
    first_moment_window hc hC (by linarith) hm hΓ hMass hLow hHigh z.property hz₁
  let E₁ := ∫ ω, weightedCount R m W z.val ω ∂spreadLaw d R
  let E₂ := ∫ ω, weightedCount R m W z.val ω ^ 2 ∂spreadLaw d R
  let K := k 2 z.val
  let P := markedHitProb R U δ z.val
  let D := 1 + δ * Γ ^ capExponent d
  have hK : 0 < K := kernel_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hBound : E₁ + δ * E₂ ≤ M * Γ * K * D := by
    have h₁M : E₁ ≤ M * Γ * K := hFirst'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hΓ.le) hK.le)
    have h₂M : E₂ ≤ M * Γ ^ squareExponent d * K := (h₂ z.val hz₂ W).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
        (Real.rpow_nonneg hΓ.le _)) hK.le)
    refine (add_le_add h₁M (mul_le_mul_of_nonneg_left h₂M hδ.le)).trans_eq ?_
    rw [hΓp]
    dsimp [D]
    ring
  have hRatio : (δ / L) * (a * Γ * K) ^ 2 ≤ P * (M * Γ * K * D) := calc
    _ ≤ (δ / L) * E₁ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hFirst 2) (div_nonneg hδ.le hL.le)
    _ ≤ P * (E₁ + δ * E₂) := moments_to_marked hm hP hC.le hHigh hzW b
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound measureReal_nonneg
  change (a ^ 2 / (L * M)) * (δ * Γ / D) ≤ P / K
  apply (le_div_iff₀ hK).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < M * Γ * K * D by positivity)).mp
  convert hRatio using 1
  field_simp
  ring

/-- Compatibility form: result 22 is a redundant premise of this lemma. -/
theorem softFarHit_of_exactMoment : paperPropExactMoment → paperLemSoftFarHit :=
  fun _ => softFarHit_proved

end MSF.Highdim
