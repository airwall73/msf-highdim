import MSF.Highdim.StatementsB
import MSF.Highdim.Vocabulary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Few flagged cubes along a connected set, Lemma 20 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory ProbabilityTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox card_finiteBox)
open WP2.ModelChecks (rad_le_iff rad_eq_norm)
open scoped BigOperators Classical Topology

open private gridCube gridOrigin labelsInBox pathInSet from MSF.Highdim.StatementsB

variable {d R : ℕ}

private def gridIndex (r : ℕ) (z : Site d) : Site d := fun j => z j / (r : ℤ)

private theorem gridIndex_eq_of_mem_cube {r : ℕ} (hr : 0 < r) {i z : Site d}
    (hz : z ∈ gridCube r i) : gridIndex r z = i := by
  funext j
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  obtain ⟨hl, hu⟩ := hz j
  change (r : ℤ) * i j ≤ z j at hl
  change z j < (r : ℤ) * i j + (r : ℤ) at hu
  exact le_antisymm ((Int.ediv_le_iff_le_mul hr').mpr (by rwa [mul_comm]))
    (Int.le_ediv_of_mul_le hr' (by rwa [mul_comm]))

private theorem rad_triangle (x y z : Site d) : rad (x - z) ≤ rad (x - y) + rad (y - z) := by
  exact_mod_cast (show (rad (x - z) : ℝ) ≤ (rad (x - y) : ℝ) + (rad (y - z) : ℝ) by
    simpa only [rad_eq_norm, dist_eq_norm] using dist_triangle x y z)

private theorem rad_grid_rounding {s : ℕ} (hs : 0 < s) (z : Site d) :
    rad (z - gridOrigin s (gridIndex s z)) ≤ s := by
  rw [rad_le_iff]
  intro j
  change (z j - (s : ℤ) * (z j / (s : ℤ))).natAbs ≤ s
  rw [← Int.emod_def]
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hNonneg := Int.emod_nonneg (z j) hs'.ne'
  have hLt := Int.emod_lt_of_pos (z j) hs'
  omega

private theorem rad_gridIndex_le {s L : ℕ} (hs : 0 < s) {x y : Site d}
    (h : rad (x - y) ≤ s * L) : rad (gridIndex s x - gridIndex s y) ≤ L := by
  rw [rad_le_iff] at h ⊢
  intro j
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hj := h j
  change (x j - y j).natAbs ≤ s * L at hj
  have hj' : ((x j - y j).natAbs : ℤ) ≤ (L : ℤ) * (s : ℤ) := by
    rw [mul_comm, ← Nat.cast_mul, Nat.cast_le]
    exact hj
  have hxy := Int.ediv_le_ediv hs' (show x j ≤ y j + (L : ℤ) * (s : ℤ) by omega)
  have hyx := Int.ediv_le_ediv hs' (show y j ≤ x j + (L : ℤ) * (s : ℤ) by omega)
  rw [Int.add_mul_ediv_right _ _ hs'.ne'] at hxy hyx
  change (x j / (s : ℤ) - y j / (s : ℤ)).natAbs ≤ L
  omega

private theorem rad_le_of_adj {x y : Site d} (h : (spreadGraph d R).Adj x y) :
    rad (x - y) ≤ R := by
  rw [rad_le_iff]
  intro j
  change (x j - y j).natAbs ≤ R
  exact (Finset.single_le_sum (f := fun i => (x i - y i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h.2

/- A walk through the connected set, as in manuscript lines 1975–1976. -/

private theorem exists_short_walk (U : Finset (Site d)) {o : Site d} (ho : o ∈ U)
    (hConnected : ∀ z ∈ U, pathInSet (U : Set (Site d)) (spreadAdj R) o z) :
    ∃ p : (spreadGraph d R).Walk o o, p.length + 2 ≤ 2 * U.card ∧ ∀ z ∈ U, z ∈ p.support := by
  let G := spreadGraph d R
  have extend (m : ℕ) : ∀ (V : Finset (Site d)) (p : G.Walk o o),
      (U \ V).card = m → V ⊆ U → o ∈ V →
      p.length + 2 ≤ 2 * V.card → (∀ z ∈ V, z ∈ p.support) →
      ∃ q : G.Walk o o, q.length + 2 ≤ 2 * U.card ∧ ∀ z ∈ U, z ∈ q.support := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro V p hm hVU hoV hLength hVisit
      by_cases hUV : U ⊆ V
      · exact ⟨p, hLength.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hVU)),
          fun z hz => hVisit z (hUV hz)⟩
      obtain ⟨z, hzU, hzV⟩ := Finset.not_subset.mp hUV
      have boundary {z : Site d} (hp : Relation.ReflTransGen
          (fun x y => x ∈ (U : Set (Site d)) ∧ y ∈ (U : Set (Site d)) ∧ spreadAdj R x y) o z)
          (hzV : z ∉ V) : ∃ x ∈ V, ∃ y ∈ U, y ∉ V ∧ G.Adj x y := by
        induction hp with
        | refl => exact (hzV hoV).elim
        | @tail x y _ hxy ih =>
          by_cases hxV : x ∈ V
          · exact ⟨x, hxV, y, hxy.2.1, hzV, hxy.2.2⟩
          · exact ih hxV
      obtain ⟨x, hxV, y, hyU, hyV, hxy⟩ := boundary (hConnected z hzU).2.2 hzV
      let V' := insert y V
      have hV'U : V' ⊆ U := Finset.insert_subset hyU hVU
      have hCard : V'.card = V.card + 1 := Finset.card_insert_of_notMem hyV
      have hLess : (U \ V').card < m := by
        rw [← hm, Finset.card_sdiff_of_subset hV'U, Finset.card_sdiff_of_subset hVU, hCard]
        have := Finset.card_le_card hV'U
        omega
      have hx := hVisit x hxV
      let q := (p.takeUntil x hx).append (.cons hxy (.cons hxy.symm (p.dropUntil x hx)))
      have hSplit := congrArg SimpleGraph.Walk.length (p.take_spec hx)
      simp only [SimpleGraph.Walk.length_append] at hSplit
      have hq : q.length = p.length + 2 := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
        omega
      refine ih _ hLess V' q rfl hV'U (Finset.mem_insert_of_mem hoV) (by omega) ?_
      intro w hw
      rw [Finset.mem_insert] at hw
      change w ∈ ((p.takeUntil x hx).append
        (.cons hxy (.cons hxy.symm (p.dropUntil x hx)))).support
      rw [SimpleGraph.Walk.mem_support_append_iff]
      rcases hw with rfl | hw
      · exact Or.inr (by simp)
      · have hwOld := hVisit w hw
        rw [← p.take_spec hx, SimpleGraph.Walk.mem_support_append_iff] at hwOld
        rcases hwOld with hwOld | hwOld
        · exact Or.inl hwOld
        · exact Or.inr (by simp [hwOld])
  exact extend _ {o} .nil rfl (Finset.singleton_subset_iff.mpr ho) (by simp)
    (by simp) (by simp)

private theorem walk_displacement {x y : Site d} (p : (spreadGraph d R).Walk x y)
    {s t : ℕ} (hst : s ≤ t) : rad (p.getVert t - p.getVert s) ≤ (t - s) * R := by
  induction t, hst using Nat.le_induction with
  | base => simp [rad]
  | succ t hst ih =>
    have hStep : rad (p.getVert (t + 1) - p.getVert t) ≤ R := by
      by_cases ht : t < p.length
      · exact rad_le_of_adj (p.adj_getVert_succ ht).symm
      · rw [p.getVert_of_length_le (by omega : p.length ≤ t + 1),
          p.getVert_of_length_le (Nat.le_of_not_gt ht)]
        simp [rad]
    refine (rad_triangle ..).trans ((Nat.add_le_add hStep ih).trans_eq ?_)
    rw [show t + 1 - s = (t - s) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/- Divide the walk into time blocks. Their coarser grid locations have bounded increments,
and each location gives a finite box of candidate cube indices. -/

private abbrev BlockSteps (d k : ℕ) := Fin k → ↥(finiteBox (0 : Site d) 1)

private def blockLocation {k : ℕ} (start : Site d) (steps : BlockSteps d k) (j : ℕ) : Site d :=
  start + ∑ t ∈ Finset.range j, if ht : t < k then (steps ⟨t, ht⟩).val else 0

private def coveredIndices (r s : ℕ) (start : Site d) {k : ℕ} (steps : BlockSteps d k) :
    Finset (Site d) :=
  Finset.univ.biUnion fun j : Fin k =>
    finiteBox (gridIndex r (gridOrigin s (blockLocation start steps j))) (2 * s)

private theorem card_coveredIndices (r s : ℕ) (o : Site d) {k : ℕ} (steps : BlockSteps d k) :
    (coveredIndices r s o steps).card ≤ k * (4 * s + 1) ^ d := by
  refine (Finset.card_biUnion_le).trans_eq ?_
  simp only [card_finiteBox, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  ring

private theorem exists_cover (U : Finset (Site d)) {o : Site d} (ho : o ∈ U)
    (hConnected : ∀ z ∈ U, pathInSet (U : Set (Site d)) (spreadAdj R) o z)
    {r b k : ℕ} (hr : 0 < r) (hb : 0 < b) (hTime : 2 * U.card ≤ k * b) :
    let s := b * (R + 1)
    ∃ steps : BlockSteps d k, ∀ z ∈ U,
      gridIndex r z ∈ coveredIndices r s (gridIndex s o) steps := by
  dsimp only
  let s := b * (R + 1)
  change ∃ steps : BlockSteps d k, ∀ z ∈ U,
    gridIndex r z ∈ coveredIndices r s (gridIndex s o) steps
  have hs : 0 < s := Nat.mul_pos hb (Nat.succ_pos _)
  obtain ⟨p, hpLength, hpVisit⟩ := exists_short_walk U ho hConnected
  let loc (j : ℕ) := gridIndex s (p.getVert (j * b))
  have hLen : ∀ j : ℕ, rad (loc (j + 1) - loc j) ≤ 1 := by
    intro j
    apply rad_gridIndex_le hs
    have hEq : (j + 1) * b = j * b + b := by rw [Nat.add_mul, Nat.one_mul]
    have h := walk_displacement p (show j * b ≤ (j + 1) * b by rw [hEq]; omega)
    rw [hEq, Nat.add_sub_cancel_left] at h
    simpa only [hEq, mul_one, s] using h.trans (Nat.mul_le_mul_left b (Nat.le_succ R))
  let steps : BlockSteps d k := fun j => ⟨loc (j + 1) - loc j,
    (mem_finiteBox ..).mpr (by simpa [box] using hLen j)⟩
  have hLoc (j : ℕ) (hj : j ≤ k) : blockLocation (gridIndex s o) steps j = loc j := by
    induction j with
    | zero => simp [blockLocation, loc]
    | succ j ih =>
      have hj' : j < k := by omega
      simp only [blockLocation, Finset.sum_range_succ, dite_eq_left hj', ← add_assoc]
      change blockLocation (gridIndex s o) steps j + (loc (j + 1) - loc j) = _
      rw [ih (by omega)]
      abel
  refine ⟨steps, fun z hz => ?_⟩
  obtain ⟨t, ht, htLength⟩ := p.mem_support_iff_exists_getVert.mp (hpVisit z hz)
  let j := t / b
  have hj : j < k := (Nat.div_lt_iff_lt_mul hb).mpr (by omega : t < k * b)
  have hStart : j * b ≤ t := Nat.div_mul_le_self ..
  have hOffset : t - j * b ≤ b := by
    change t - t / b * b ≤ b
    have h := Nat.mod_add_div t b
    rw [Nat.mul_comm b] at h
    have := Nat.mod_lt t hb
    omega
  let x := p.getVert (j * b)
  have hDist : rad (z - x) ≤ s := by
    rw [← ht]
    exact (walk_displacement p hStart).trans
      (Nat.mul_le_mul hOffset (Nat.le_succ R))
  have hRound := rad_grid_rounding hs x
  have hBox : rad (z - gridOrigin s (loc j)) ≤ 2 * s :=
    (rad_triangle z x _).trans (by rw [two_mul]; exact Nat.add_le_add hDist hRound)
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨j, hj⟩, Finset.mem_univ _, (mem_finiteBox ..).mpr ?_⟩
  rw [hLoc j hj.le]
  exact rad_gridIndex_le hr (hBox.trans (Nat.le_mul_of_pos_left _ hr))

/- Same-colour flags use disjoint bond coordinates, as in manuscript lines 1969–1972. -/

private def colorModulus (C : ℝ) (d r : ℕ) : ℕ := ⌈3 * C * (r : ℝ) ^ (d - 1)⌉₊ + 1

private def cubeColor {m : ℕ} (hm : 0 < m) (i : Site d) : Fin d → Fin m := fun j =>
  ⟨(i j % (m : ℤ)).toNat, by
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have := Int.emod_lt_of_pos (i j) hm'
    omega⟩

private theorem disjoint_boxes_of_color_eq {m r L : ℕ} (hm : 0 < m) (hSep : 2 * L < r * m)
    {i j : Site d} (hij : i ≠ j) (hColor : cubeColor hm i = cubeColor hm j) :
    Disjoint (box (gridOrigin r i) L) (box (gridOrigin r j) L) := by
  obtain ⟨q, hq⟩ : ∃ q : Fin d, i q ≠ j q := by
    by_contra! h
    exact hij (funext h)
  have hResidues := congrArg (fun color : Fin d → Fin m => (color q).val) hColor
  change (i q % (m : ℤ)).toNat = (j q % (m : ℤ)).toNat at hResidues
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hMod : i q ≡ j q [ZMOD (m : ℤ)] := by
    change i q % (m : ℤ) = j q % (m : ℤ)
    have := Int.emod_nonneg (i q) hm'.ne'
    have := Int.emod_nonneg (j q) hm'.ne'
    omega
  have hDvd : m ∣ (j q - i q).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hMod.dvd
  have hLower := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hq.symm)) hDvd
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  have hRev : rad (gridOrigin r j - z) = rad (z - gridOrigin r j) := by
    apply Nat.cast_injective (R := ℝ)
    rw [rad_eq_norm, rad_eq_norm, norm_sub_rev]
  have hUpper := rad_triangle (gridOrigin r j) z (gridOrigin r i)
  rw [hRev] at hUpper
  have hCoord := (rad_le_iff _ _).mp (hUpper.trans (Nat.add_le_add hj hi)) q
  change ((r : ℤ) * j q - (r : ℤ) * i q).natAbs ≤ L + L at hCoord
  rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast] at hCoord
  exact (not_le_of_gt hSep) ((Nat.mul_le_mul_left r hLower).trans (by rwa [two_mul]))

private theorem color_scale {C : ℝ} (hC : 0 < C) {r : ℕ} (hr : 1 ≤ (r : ℝ))
    (hd : 1 ≤ d) :
    let m := colorModulus C d r
    2 * ⌊C * (r : ℝ) ^ d⌋₊ < r * m ∧
      (m : ℝ) ^ d ≤ (3 * C + 2) ^ d * (r : ℝ) ^ ((d : ℝ) * ((d : ℝ) - 1)) := by
  let m := colorModulus C d r
  change 2 * ⌊C * (r : ℝ) ^ d⌋₊ < r * m ∧ _
  have hScale : (r : ℝ) ^ (d - 1) * r = (r : ℝ) ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hRadius := Nat.floor_le (show 0 ≤ C * (r : ℝ) ^ d by positivity)
  have hCeil := Nat.le_ceil (3 * C * (r : ℝ) ^ (d - 1))
  have hM : 3 * C * (r : ℝ) ^ (d - 1) ≤ (m : ℝ) := by
    simp only [m, colorModulus, Nat.cast_add, Nat.cast_one]
    linarith
  constructor
  · apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    calc
      _ ≤ 2 * (C * (r : ℝ) ^ d) := by linarith
      _ < 3 * (C * (r : ℝ) ^ d) := by
        have : 0 < C * (r : ℝ) ^ d := by positivity
        linarith
      _ = (r : ℝ) * (3 * C * (r : ℝ) ^ (d - 1)) := by rw [← hScale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)
  · have hCeilUpper := Nat.ceil_lt_add_one (show 0 ≤ 3 * C * (r : ℝ) ^ (d - 1) by positivity)
    have hOne : 1 ≤ (r : ℝ) ^ (d - 1) := one_le_pow₀ hr
    have hMUpper : (m : ℝ) ≤ (3 * C + 2) * (r : ℝ) ^ (d - 1) := by
      simp only [m, colorModulus, Nat.cast_add, Nat.cast_one]
      linarith
    have hdCast : (((d - 1) * d : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one, mul_comm]
    calc
      _ ≤ ((3 * C + 2) * (r : ℝ) ^ (d - 1)) ^ d := pow_le_pow_left₀ (by positivity) hMUpper _
      _ = (3 * C + 2) ^ d * (r : ℝ) ^ ((d - 1) * d : ℕ) := by rw [mul_pow, ← pow_mul]
      _ = _ := by rw [← Real.rpow_natCast (r : ℝ) ((d - 1) * d), hdCast]

private abbrev bondsIn (R : ℕ) (B : Set (Site d)) : Set (SpreadBond d R) :=
  {e | ∀ z ∈ e.val, z ∈ B}

private abbrev bondInfo (e : SpreadBond d R) : MeasurableSpace (SpreadWgt d R) :=
  MeasurableSpace.comap (fun ω : SpreadWgt d R => ω e) inferInstance

private abbrev labelsOn (E : Set (SpreadBond d R)) : MeasurableSpace (SpreadWgt d R) :=
  ⨆ e ∈ E, bondInfo e

private theorem flag_inter_probability (marginal : SpreadBond d R → ProbabilityMeasure unitInterval)
    (B : Site d → Set (Site d)) (flag : Site d → Set (SpreadWgt d R))
    (hMeas : ∀ i, MeasurableSet[labelsInBox R (B i)] (flag i)) (I : Finset (Site d))
    (hDisjoint : (I : Set (Site d)).PairwiseDisjoint B) :
    let μ := Measure.infinitePi (fun e => (marginal e : Measure unitInterval))
    μ.real (⋂ i ∈ I, flag i) = ∏ i ∈ I, μ.real (flag i) := by
  let μ := Measure.infinitePi (fun e => (marginal e : Measure unitInterval))
  change μ.real (⋂ i ∈ I, flag i) = ∏ i ∈ I, μ.real (flag i)
  have hLocal (i : Site d) : MeasurableSet[labelsOn (bondsIn R (B i))] (flag i) := by
    let : MeasurableSpace (SpreadWgt d R) := labelsOn (bondsIn R (B i))
    have hRestrict : Measurable (fun (ω : SpreadWgt d R) (e : ↥(bondsIn R (B i))) => ω e.val) :=
      Measurable.of_eval fun e => Measurable.of_comap_le
        (le_iSup_of_le e.val (le_iSup_of_le e.property le_rfl))
    exact hRestrict.comap_le _ (hMeas i)
  have hCoord : iIndep bondInfo μ :=
    (iIndepFun_infinitePi (P := fun e => (marginal e : Measure unitInterval))
      (X := fun _ u => u) (fun _ => measurable_id)).iIndep
  induction I using Finset.induction_on with
  | empty => simp [μ]
  | @insert i I hi ih =>
    let E := ⋃ j ∈ I, bondsIn R (B j)
    have hDis : Disjoint (bondsIn R (B i)) E := by
      refine Set.disjoint_left.mpr fun e hei heE => ?_
      obtain ⟨j, hj, hej⟩ := Set.mem_iUnion₂.mp heE
      have hij : i ≠ j := fun heq => hi (heq ▸ hj)
      obtain ⟨z, hz⟩ : ∃ z, z ∈ e.val :=
        e.val.inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
      exact Set.disjoint_left.mp (hDisjoint (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem hj) hij) (hei z hz) (hej z hz)
    have hRest : MeasurableSet[labelsOn E] (⋂ j ∈ I, flag j) := by
      let : MeasurableSpace (SpreadWgt d R) := labelsOn E
      refine I.measurableSet_biInter fun j hj => ?_
      have hLe : labelsOn (bondsIn R (B j)) ≤ labelsOn E :=
        iSup_le fun e => iSup_le fun he =>
          le_iSup_of_le e (le_iSup_of_le (Set.mem_iUnion₂.mpr ⟨j, hj, he⟩) le_rfl)
      exact hLe _ (hLocal j)
    have hInd := indep_iSup_of_disjoint (fun e => (measurable_pi_apply e).comap_le) hCoord hDis
    have hMul := (Indep_iff ..).mp hInd (flag i) (⋂ j ∈ I, flag j) (hLocal i) hRest
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, ← ih]
    · exact (congrArg ENNReal.toReal hMul).trans (ENNReal.toReal_mul ..)
    · exact fun j hj l hl hjl => hDisjoint (Finset.mem_insert_of_mem hj)
        (Finset.mem_insert_of_mem hl) hjl

/- Binomial counting for the union bound at manuscript lines 1984–1990. -/

private theorem choose_le_exp_mul_pow {M k L : ℕ} (hM : M ≤ k * L) :
    (M.choose k : ℝ) ≤ (Real.exp 1 * (L : ℝ)) ^ k := by
  have hM' : (M : ℝ) ≤ (k : ℝ) * (L : ℝ) := by exact_mod_cast hM
  calc
    _ ≤ (M : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k M
    _ ≤ ((k : ℝ) * (L : ℝ)) ^ k / k.factorial := by gcongr
    _ = ((k : ℝ) ^ k / k.factorial) * (L : ℝ) ^ k := by rw [mul_pow, div_mul_eq_mul_div]
    _ ≤ Real.exp (k : ℝ) * (L : ℝ) ^ k := by
      exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k)
        (by positivity)
    _ = _ := by rw [← mul_one (k : ℝ), Real.exp_nat_mul, mul_pow]

private def monochromaticSubsets {ι κ : Type*} [DecidableEq ι] (color : ι → κ)
    (S : Finset ι) (k : ℕ) : Finset (Finset ι) :=
  (S.powersetCard k).filter (fun I => ∀ i ∈ I, ∀ j ∈ I, color i = color j)

private theorem measure_flagged_subsets_le {ι κ Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (color : ι → κ) (flag : ι → Set Ω)
    (S : Finset ι) {k L : ℕ} {p : ℝ} (hS : S.card ≤ k * L) (hp : 0 ≤ p)
    (hInter : ∀ I : Finset ι, (∀ i ∈ I, ∀ j ∈ I, color i = color j) →
      μ.real (⋂ i ∈ I, flag i) ≤ p ^ I.card) :
    μ.real (⋃ I ∈ monochromaticSubsets color S k, ⋂ i ∈ I, flag i) ≤
      (Real.exp 1 * (L : ℝ) * p) ^ k := by
  let T := monochromaticSubsets color S k
  calc
    _ ≤ ∑ I ∈ T, μ.real (⋂ i ∈ I, flag i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _I ∈ T, p ^ k := Finset.sum_le_sum fun I hI => by
      obtain ⟨hPowerset, hColor⟩ := Finset.mem_filter.mp hI
      have hCard := (Finset.mem_powersetCard.mp hPowerset).2
      rw [← hCard]
      exact hInter I hColor
    _ = (T.card : ℝ) * p ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S.card.choose k : ℝ) * p ^ k := by
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (pow_nonneg hp _)
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard ..)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (choose_le_exp_mul_pow hS) (pow_nonneg hp _)

private theorem eventually_small_flag_bound (A a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop,
      A * (r : ℝ) ^ a * Real.exp (-c * (r : ℝ) ^ (1 / 4 : ℝ)) ≤ Real.exp (-1) := by
  have hTop : Tendsto (fun r : ℕ => (r : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp tendsto_natCast_atTop_atTop
  have hZero := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 * a) c hc).comp hTop).const_mul A
  rw [mul_zero] at hZero
  filter_upwards [hZero.eventually (eventually_lt_nhds (Real.exp_pos (-1)))] with r hr
  have hPow : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * a) = (r : ℝ) ^ a := by
    rw [← Real.rpow_mul (Nat.cast_nonneg r), show (1 / 4 : ℝ) * (4 * a) = a by ring]
  simpa only [Function.comp_apply, hPow, mul_assoc] using hr.le

/-- The coloured-index bound for local flags under independent bond labels. -/
theorem flaggedCubes_proved : paperLemFlaggedCubes := by
  intro d R mf C cStar hC hc ν ξ hν hξ
  have hd : 1 ≤ d := by have := mf.dim_gt_six; omega
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let ρ : ℝ := (d : ℝ) * ((d : ℝ) - 1)
  have hρ : 0 ≤ ρ := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hdReal)
  have hξ' : ν + ρ + 3 < ξ := hξ
  have hξNonneg : 0 ≤ ξ := by linarith only [hdReal, hρ, hν, hξ']
  let B : ℝ := 32 * ((R : ℝ) + 1) + 1
  let A : ℝ := (3 : ℝ) ^ d * Real.exp 1 * B ^ d * C
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.mp (eventually_small_flag_bound A (ξ * (d : ℝ) + d) hc)
  let r₀ := max (max 1 r₁) ⌈(3 * C + 2) ^ d⌉₊
  refine ⟨r₀, (le_max_left _ _).trans (le_max_left _ _), 1 / 2, by norm_num, ?_⟩
  intro r n hr hn o marginal flag
  dsimp only
  intro hMeas hProb
  have hrMax : max 1 r₁ ≤ r := (le_max_left _ _).trans hr
  have hrNat : 1 ≤ r := (le_max_left _ _).trans hrMax
  have hrReal : (1 : ℝ) ≤ r := by exact_mod_cast hrNat
  have hrPos : (0 : ℝ) < r := zero_lt_one.trans_le hrReal
  have hColorConstant : (3 * C + 2) ^ d ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hr))
  let X := (r : ℝ) ^ ξ
  have hX : 1 ≤ X := Real.one_le_rpow hrReal hξNonneg
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hAvg : Real.sqrt n ≤ (n : ℝ) / X := by
    apply (le_div_iff₀ hXPos).mpr
    exact (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg n))
  let k := ⌊(n : ℝ) / X⌋₊
  have hk : 0 < k := by
    apply Nat.le_floor
    simpa using hX.trans (hn.trans hAvg)
  have hKUpper : (k : ℝ) ≤ (n : ℝ) / X := Nat.floor_le (by positivity)
  have hKLower : (n : ℝ) / X ≤ 2 * (k : ℝ) := by
    have hFloor : (n : ℝ) / X < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hFloor, hOne]
  have hKSqrt : Real.sqrt n / 2 ≤ (k : ℝ) := by linarith only [hKLower, hAvg]
  let b := 4 * ⌈X⌉₊
  have hb : 0 < b := by
    have hCeil : (1 : ℝ) ≤ (⌈X⌉₊ : ℝ) := hX.trans (Nat.le_ceil X)
    have : 0 < ⌈X⌉₊ := by exact_mod_cast hCeil
    exact Nat.mul_pos (by decide) this
  have hTime : 2 * n ≤ k * b := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    calc
      (2 : ℝ) * n ≤ 2 * (2 * (k : ℝ) * X) := by
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hXPos).mp hKLower) (by norm_num)
      _ = (k : ℝ) * (4 * X) := by ring
      _ ≤ (k : ℝ) * (b : ℝ) := by
        have hB : 4 * X ≤ (b : ℝ) := by
          simpa only [b, Nat.cast_mul, Nat.cast_ofNat] using
            mul_le_mul_of_nonneg_left (Nat.le_ceil X) (by norm_num : (0 : ℝ) ≤ 4)
        exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  let s := b * (R + 1)
  let L := (4 * s + 1) ^ d
  have hL : (L : ℝ) ≤ B ^ d * (r : ℝ) ^ (ξ * (d : ℝ)) := by
    have hCeil := Nat.ceil_lt_add_one hXPos.le
    have hB : (b : ℝ) ≤ 8 * X := by
      simp only [b, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hCeil, hX]
    have hS : (s : ℝ) ≤ 8 * ((R : ℝ) + 1) * X := by
      simp only [s, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ (8 * X) * ((R : ℝ) + 1) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = _ := by ring
    have hBase : (4 : ℝ) * s + 1 ≤ B * X := by
      dsimp only [B]
      linarith only [hS, hX]
    simp only [L, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    refine (pow_le_pow_left₀ (by positivity) hBase _).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast X d]
    dsimp only [X]
    rw [← Real.rpow_mul hrPos.le]

  let m := colorModulus C d r
  have hm : 0 < m := Nat.succ_pos _
  let color : Site d → Fin d → Fin m := cubeColor hm
  let boxes (i : Site d) := box (gridOrigin r i) ⌊C * (r : ℝ) ^ d⌋₊
  obtain ⟨hSep, hColorCount⟩ := color_scale hC hrReal hd
  have hColorCount' : (m : ℝ) ^ d ≤ (r : ℝ) ^ (ξ - ν) := calc
    _ ≤ (3 * C + 2) ^ d * (r : ℝ) ^ ρ := hColorCount
    _ ≤ (r : ℝ) * (r : ℝ) ^ ρ := mul_le_mul_of_nonneg_right hColorConstant (by positivity)
    _ = (r : ℝ) ^ (1 + ρ) := by rw [Real.rpow_add hrPos, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hrReal (by linarith only [hξ'])
  have hEnough : ((Fintype.card (Fin d → Fin m) * k : ℕ) : ℝ) ≤ (n : ℝ) * (r : ℝ) ^ (-ν) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (r : ℝ) ^ (ξ - ν) * ((n : ℝ) / X) :=
        mul_le_mul hColorCount' hKUpper (by positivity) (by positivity)
      _ = _ := by
        dsimp only [X]
        rw [div_eq_mul_inv, ← Real.rpow_neg hrPos.le, mul_left_comm, ← Real.rpow_add hrPos,
          show ξ - ν + -ξ = -ν by ring]
  let μ := Measure.infinitePi (fun e => (marginal e : Measure unitInterval))
  let : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (fun e => (marginal e : Measure unitInterval))))
  let p := C * (r : ℝ) ^ d * Real.exp (-cStar * (r : ℝ) ^ (1 / 4 : ℝ))
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hInter (I : Finset (Site d)) (hColor : ∀ i ∈ I, ∀ j ∈ I, color i = color j) :
      μ.real (⋂ i ∈ I, flag i) ≤ p ^ I.card := by
    have hDisjoint : (I : Set (Site d)).PairwiseDisjoint boxes :=
      fun i hi j hj hne => disjoint_boxes_of_color_eq hm hSep hne (hColor i hi j hj)
    rw [flag_inter_probability marginal boxes flag hMeas I hDisjoint]
    exact (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun i _ => hProb i)).trans_eq
      (Finset.prod_const p)

  let candidates (steps : BlockSteps d k) := coveredIndices r s (gridIndex s o) steps
  let E (steps : BlockSteps d k) :=
    ⋃ I ∈ monochromaticSubsets color (candidates steps) k, ⋂ i ∈ I, flag i
  let bad : Set (SpreadWgt d R) := {ω | ∃ U : Finset (Site d), U.card = n ∧ o ∈ U ∧
    (∀ z ∈ U, pathInSet (U : Set (Site d)) (spreadAdj R) o z) ∧
    (n : ℝ) * (r : ℝ) ^ (-ν) <
      ({i | ω ∈ flag i ∧ ∃ z ∈ U, z ∈ gridCube r i}.ncard : ℝ)}
  change μ.real bad ≤ Real.exp (-(1 / 2 : ℝ) * Real.sqrt n)
  have hCover : bad ⊆ ⋃ steps, E steps := by
    intro ω hω
    obtain ⟨U, hCard, ho, hConnected, hFlagged⟩ := hω
    obtain ⟨steps, hTrace⟩ := exists_cover U ho hConnected hrNat hb (by rwa [hCard])
    let F := (U.image (gridIndex r)).filter (fun i => ω ∈ flag i)
    have hSub : {i | ω ∈ flag i ∧ ∃ z ∈ U, z ∈ gridCube r i} ⊆ (F : Set (Site d)) := by
      rintro i ⟨hi, z, hz, hCube⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hz, gridIndex_eq_of_mem_cube hrNat hCube⟩, hi⟩
    have hCards := Set.ncard_le_ncard hSub F.finite_toSet
    rw [Set.ncard_coe_finset] at hCards
    have hMany : Fintype.card (Fin d → Fin m) * k < F.card := by
      apply (Nat.cast_lt (α := ℝ)).mp
      exact hEnough.trans_lt (hFlagged.trans_le (Nat.cast_le.mpr hCards))
    obtain ⟨col, -, hCol⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := F) (t := Finset.univ) (f := color) (fun _ _ => Finset.mem_univ _)
      (by simpa only [Finset.card_univ] using hMany)
    obtain ⟨I, hIF, hICard⟩ := Finset.exists_subset_card_eq hCol.le
    refine Set.mem_iUnion.mpr ⟨steps, Set.mem_iUnion₂.mpr ⟨I, ?_, ?_⟩⟩
    · simp only [monochromaticSubsets, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, hICard⟩, ?_⟩
      · intro i hi
        have hF : i ∈ F := (Finset.mem_filter.mp (hIF hi)).1
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hF).1
        exact hTrace z hz
      · intro i hi j hj
        exact ((Finset.mem_filter.mp (hIF hi)).2).trans ((Finset.mem_filter.mp (hIF hj)).2).symm
    · exact Set.mem_biInter fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp (hIF hi)).1).2
  have hBase : (3 : ℝ) ^ d * (Real.exp 1 * (L : ℝ) * p) ≤ Real.exp (-1) := calc
    _ ≤ (3 : ℝ) ^ d * (Real.exp 1 * (B ^ d * (r : ℝ) ^ (ξ * (d : ℝ))) * p) := by gcongr
    _ = A * ((r : ℝ) ^ (ξ * (d : ℝ)) * (r : ℝ) ^ d) *
        Real.exp (-cStar * (r : ℝ) ^ (1 / 4 : ℝ)) := by dsimp only [A, p]; ring
    _ = A * (r : ℝ) ^ (ξ * (d : ℝ) + d) * Real.exp (-cStar * (r : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast (r : ℝ) d, ← Real.rpow_add hrPos]
    _ ≤ _ := hr₁ r ((le_max_right _ _).trans hrMax)
  calc
    _ ≤ μ.real (⋃ steps, E steps) := measureReal_mono hCover
    _ ≤ ∑ steps, μ.real (E steps) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _steps : BlockSteps d k, (Real.exp 1 * (L : ℝ) * p) ^ k :=
      Finset.sum_le_sum fun steps _ =>
        measure_flagged_subsets_le μ color flag (candidates steps)
          (card_coveredIndices r s (gridIndex s o) steps) hp hInter
    _ = ((3 : ℝ) ^ d * (Real.exp 1 * (L : ℝ) * p)) ^ k := by
      simp only [BlockSteps, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, card_finiteBox, nsmul_eq_mul, Nat.cast_pow, mul_pow]
      norm_num
    _ ≤ (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by positivity) hBase _
    _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hKSqrt])

end MSF.Highdim
