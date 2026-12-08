import MSF10.CriticalFiniteness
import MSF10.LadderMass
import MSF10.Bins

/-! The weighted `F3` bounds give the critical diagrams needed to construct the classical
coefficient. The bounds use the subcritical moments and the approach to criticality. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (SpreadBond spreadAdj spreadLaw spreadPc)
open Subcritical (UnitStep)
open WP2 (Site)
open scoped Classical ENNReal Topology

open private spreadLaw_probability spreadLaw_real_inter from MSF.Highdim.ProofForestLower
open private pTwo_pos from MSF10.Bins
open private tau_nonneg unitStep_iff_signed from MSF10.Subcritical
open private adj_sub connection_eq_tau deletedBondSet econv reach_add_bond
  summable_conv_term conv_delta_left from MSF10.OdeBlock
open private connectionOn connectionOn_info connection_eq_connectionOn_univ
  openBondEvent openBond_info openBond_real reaches_mono singleton_disjoint_deleted volumeOpen_split
  volumeOpen_forced_iff from MSF10.PivotalIdentity
open private coord_sq_le_normsq normsq_nonneg moment_of_nonneg tau_moment V_zero_left V_one_zero
  W_nonneg W_summable w2_nonneg from MSF10.Continuation
open private approachCritical approachCritical_mem approachCritical_mono approachCritical_tendsto
  tau_tendsto_critical from MSF10.Summability
open private line weightedLine from MSF10.InputDefinitions
open private criticalSquareSup from MSF10.Statements

attribute [local instance] spreadLaw_probability

local notation "Sites" => Site dd

/-- [PROVED] Forcing a single edge open makes connectivity to either endpoint depend
only on the other labels. Intersecting with the edge-open event costs a factor of `p`. -/
private theorem tau_mul_le_of_adj {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {y z : Sites}
    (hyz : spreadAdj 1 y z) : p * tau p y ≤ tau p z := by
  let bond : SpreadBond dd 1 := ⟨s(y, z), hyz⟩
  let deleted := deletedBondSet y z
  let forced := connectionOn deleted p 0 y ∪ connectionOn deleted p 0 z
  have hy : connectionOn univ p 0 y ⊆ forced := by
    intro ω hω
    have h := hω.mono (fun a b hab => (volumeOpen_forced_iff hyz p ω a b).mp (by
      obtain ⟨i, hi, he, ho⟩ := hab
      exact ⟨i, hi, he, Or.inl (ho.resolve_right (Option.some_ne_none i))⟩)) 0 y
    rcases reach_add_bond h with hy | ⟨hy, _⟩ | ⟨hz, _⟩
    · exact Or.inl hy
    · exact Or.inl hy
    · exact Or.inr hz
  have hz : openBondEvent p bond ∩ forced ⊆ connectionOn univ p 0 z := by
    rintro ω ⟨hopen, hy | hz⟩
    · have hstep := (volumeOpen_split hyz p ω (Or.inl rfl) y z).mpr
          (Or.inr ⟨rfl, Or.inl hopen⟩)
      exact (reaches_mono (subset_univ deleted) hy).tail hstep
    · exact reaches_mono (subset_univ deleted) hz
  have hindep := spreadLaw_real_inter (singleton_disjoint_deleted hyz) (openBond_info p bond)
    ((connectionOn_info deleted p 0 y).union (connectionOn_info deleted p 0 z))
  rw [openBond_real hp] at hindep
  calc
    p * tau p y = p * (spreadLaw dd 1).real (connectionOn univ p 0 y) := by
      rw [← connection_eq_connectionOn_univ, connection_eq_tau, sub_zero]
    _ ≤ p * (spreadLaw dd 1).real forced := mul_le_mul_of_nonneg_left (measureReal_mono hy) hp.1
    _ = (spreadLaw dd 1).real (openBondEvent p bond ∩ forced) := hindep.symm
    _ ≤ (spreadLaw dd 1).real (connectionOn univ p 0 z) := measureReal_mono hz
    _ = tau p z := by rw [← connection_eq_connectionOn_univ, connection_eq_tau, sub_zero]

/-- [PROVED] A signed coordinate step toward zero decreases the lattice length by one. -/
private theorem exists_unitStep_sub {v : Sites} (hv : v ≠ 0) :
    ∃ step : Sites, UnitStep step ∧ latticeL1 (v - step) + 1 = latticeL1 v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin dd, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let sign : ℤ := if 0 < v i then 1 else -1
  let step : Sites := Pi.single i sign
  refine ⟨step, unitStep_iff_signed.mpr ⟨i, sign, ?_, rfl⟩, ?_⟩
  · unfold sign
    split <;> simp
  · have hcoord : (v i - sign).natAbs + 1 = (v i).natAbs := by
      dsimp [sign]
      split <;> omega
    unfold latticeL1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => (v j).natAbs) (Finset.mem_univ i), add_assoc]
    have hsum : ∑ j ∈ (Finset.univ.erase i), ((v - step) j).natAbs =
        ∑ j ∈ (Finset.univ.erase i), (v j).natAbs := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [step, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]
    simpa [step] using congrArg (fun n => (∑ j ∈ Finset.univ.erase i, (v j).natAbs) + n) hcoord

/-- [PROVED] The shift bound follows by iterating the single-edge estimate along
coordinate steps of total length `latticeL1 v`. -/
theorem tau_mul_le_shift {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (y v : Sites) :
    p ^ latticeL1 v * tau p y ≤ tau p (y + v) := by
  induction hlen : latticeL1 v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v = 0
    · subst v
      simp [latticeL1] at hlen
      simp [← hlen]
    · obtain ⟨step, hstep, hdist⟩ := exists_unitStep_sub hv
      have hadj : spreadAdj 1 (y + (v - step)) (y + v) := by
        apply (adj_sub _ _).mpr
        rw [show y + v - (y + (v - step)) = step by abel]
        exact hstep
      calc
        p ^ n * tau p y = p * (p ^ latticeL1 (v - step) * tau p y) := by
          rw [← hlen, ← hdist, pow_succ]
          ac_rfl
        _ ≤ p * tau p (y + (v - step)) :=
          mul_le_mul_of_nonneg_left (ih _ (by omega) _ rfl) hp.1
        _ ≤ tau p (y + v) := tau_mul_le_of_adj hp hadj

/-- [PROVED] A common upper bound on `F3 p c` bounds the two weighted slots
on the far sites. The subcritical moments justify the spatial suprema. -/
private theorem F3_far_bounds {p M : ℝ} {c : Fin 6 → ℝ}
    (hp : p ∈ Ico pTwo pc) (hc : ∀ i, 0 < c i) (hM : F3 p c ≤ M)
    (a : Sites) (ha : 1 < normsq a) : W p 0 0 a ≤ M * c 1 ∧ W p 1 0 a ≤ M * c 2 := by
  let far (f : Sites → ℝ) := sSup (f '' {x | 1 < normsq x})
  let slots : Fin 6 → ℝ := ![W p 1 6 0, far (W p 0 0), far (W p 1 0),
    far (W p 1 1), far (W p 1 2), far (W p 1 3)]
  have hslot (i : Fin 6) : slots i ≤ M * c i := by
    apply (div_le_iff₀ (hc i)).mp
    refine le_trans ?_ hM
    change _ ≤ sSup (range fun i => slots i / c i)
    exact le_csSup (finite_range _).bddAbove (mem_range_self i)
  have hfar (n : ℕ) : W p n 0 a ≤ far (W p n 0) := by
    have hp' : p ∈ Ico (0 : ℝ) pc := ⟨pTwo_pos.le.trans hp.1, hp.2⟩
    have hsum : Summable (W p n 0) := by
      simpa only [abs_of_nonneg (W_nonneg p n 0 _)] using W_summable hp' n 0
    have hb : BddAbove (W p n 0 '' {x | 1 < normsq x}) := by
      refine ⟨∑' x, W p n 0 x, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      exact hsum.le_tsum x fun y _ => W_nonneg p n 0 y
    exact le_csSup hb (mem_image_of_mem _ ha)
  exact ⟨(hfar 0).trans (hslot 1), (hfar 1).trans (hslot 2)⟩

private theorem W_zero_zero (p : ℝ) : W p 0 0 = w2 p := by
  rw [W, V_zero_left, conv_delta_left]

private theorem W_one_zero (p : ℝ) (a : Sites) :
    W p 1 0 a = ∑' x, tau p (a - x) * w2 p x := by
  rw [W, V_one_zero, conv]

private theorem summable_bubble_term {p : ℝ} (hp : p ∈ Ico pTwo pc) (a : Sites) :
    Summable (fun x => tau p (a - x) * w2 p x) := by
  have hp' : p ∈ Ico (0 : ℝ) pc := ⟨pTwo_pos.le.trans hp.1, hp.2⟩
  obtain ⟨ht, hw⟩ := moment_of_nonneg (tau_moment hp') (tau_nonneg p)
  exact summable_conv_term ht hw (tau_nonneg p) (w2_nonneg p) a

private theorem W_one_zero_mul_le_shift {p : ℝ} (hp : p ∈ Ico pTwo pc) (a v : Sites) :
    p ^ latticeL1 v * W p 1 0 a ≤ W p 1 0 (a + v) := by
  have hp' : p ∈ Icc (0 : ℝ) 1 :=
    ⟨pTwo_pos.le.trans hp.1, hp.2.le.trans (spreadPc dd 1).2.2⟩
  simp only [W_one_zero, ← tsum_mul_left]
  refine ((summable_bubble_term hp a).mul_left _).tsum_le_tsum (fun x => ?_)
    (summable_bubble_term hp (a + v))
  rw [← mul_assoc, show a + v - x = (a - x) + v by abel]
  exact mul_le_mul_of_nonneg_right (tau_mul_le_shift hp' (a - x) v) (w2_nonneg p x)

/-- [PROVED] A displacement of three along the first coordinate takes each near site
to a far site. Its cost in the bubble bound is uniform for `p ≥ pTwo`. -/
private theorem W_one_zero_uniform {p C : ℝ} (hp : p ∈ Ico pTwo pc)
    (hfar : ∀ a : Sites, 1 < normsq a → W p 1 0 a ≤ C) (a : Sites) :
    W p 1 0 a ≤ max C ((pTwo ^ 3)⁻¹ * C) := by
  by_cases ha : 1 < normsq a
  · exact (hfar a ha).trans (le_max_left _ _)
  · let v : Sites := Pi.single (0 : Fin dd) 3
    have hv : latticeL1 v = 3 := by
      simp [latticeL1, v, Pi.single_apply, apply_ite Int.natAbs]
    have ha₀ : -1 ≤ (a (0 : Fin dd) : ℝ) := by
      have h := (coord_sq_le_normsq a 0).trans (le_of_not_gt ha)
      nlinarith
    have hshift : 1 < normsq (a + v) := by
      have h := coord_sq_le_normsq (a + v) 0
      simp only [Pi.add_apply, v, Pi.single_eq_same, Int.cast_add, Int.cast_ofNat] at h
      nlinarith
    have hpow : pTwo ^ 3 ≤ p ^ latticeL1 v := by
      rw [hv]
      exact pow_le_pow_left₀ pTwo_pos.le hp.1 3
    have h : pTwo ^ 3 * W p 1 0 a ≤ C :=
      ((mul_le_mul_of_nonneg_right hpow (W_nonneg p 1 0 a)).trans
        (W_one_zero_mul_le_shift hp a v)).trans (hfar _ hshift)
    apply le_trans _ (le_max_right _ _)
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (pow_pos pTwo_pos 3)).mpr (by simpa only [mul_comm] using h)

private theorem weightedLine_two (x : Sites) : weightedLine 2 x = ENNReal.ofReal (w2 pc x) := by
  rw [weightedLine, w2, Real.rpow_two]
  change ENNReal.ofReal (Real.sqrt (normsq x) ^ 2 * tau pc x) = _
  rw [Real.sq_sqrt (normsq_nonneg x)]

/-- [PROVED] The near sites are bounded by the plain triangle. The other sites inherit
the subcritical weighted-line bound by pointwise convergence. -/
private theorem lineSup_two_lt_top {C : ℝ} (hpc : pTwo < pc)
    (hplain : BCHSS.plainTriangle pc < ⊤)
    (hfar : ∀ p ∈ Ico pTwo pc, ∀ x : Sites, 1 < normsq x → w2 p x ≤ C) :
    Hara.lineSup 2 < ⊤ := by
  have hmem := approachCritical_mem hpc
  have hτ := tau_tendsto_critical (approachCritical_mono hpc.le)
    (fun n => (hmem n).2.le) (approachCritical_tendsto pTwo)
  refine (iSup_le (fun x : Sites => ?_)).trans_lt (max_lt (ENNReal.ofReal_lt_top (r := C)) hplain)
  rw [weightedLine_two]
  by_cases hx : 1 < normsq x
  · have h : w2 pc x ≤ C := le_of_tendsto ((hτ x).const_mul (normsq x))
      (Eventually.of_forall fun n => hfar _ (hmem n) x hx)
    exact (ENNReal.ofReal_le_ofReal h).trans (le_max_left _ _)
  · have h : w2 pc x ≤ tau pc x :=
      mul_le_of_le_one_left (tau_nonneg pc x) (le_of_not_gt hx)
    exact ((ENNReal.ofReal_le_ofReal h).trans (ofReal_tau_le_plainTriangle x)).trans (le_max_right _ _)

/-- [PROVED] Each finite partial sum at criticality inherits the same bound from the
subcritical bubbles. Taking the supremum of finite sums bounds the critical bubble. -/
private theorem bubble_two_zero_lt_top {C : ℝ} (hpc : pTwo < pc)
    (hbound : ∀ p ∈ Ico pTwo pc, ∀ a : Sites, W p 1 0 a ≤ C) : Hara.bubble 2 0 < ⊤ := by
  have hmem := approachCritical_mem hpc
  have hτ := tau_tendsto_critical (approachCritical_mono hpc.le)
    (fun n => (hmem n).2.le) (approachCritical_tendsto pTwo)
  rw [Hara.bubble, haraWeightedLine_zero]
  refine (iSup_le (fun a : Sites => ?_)).trans_lt (ENNReal.ofReal_lt_top (r := C))
  simp only [weightedLine_two, line, ← ENNReal.ofReal_mul (w2_nonneg pc _)]
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (w2_nonneg pc x) (tau_nonneg pc _))]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_tendsto (tendsto_finsetSum s fun x _ => ((hτ x).const_mul (normsq x)).mul (hτ (a - x)))
    (Eventually.of_forall fun n => ?_)
  have hs := (summable_bubble_term (hmem n) a).sum_le_tsum s
    (fun x _ => mul_nonneg (tau_nonneg _ _) (w2_nonneg _ x))
  rw [← W_one_zero] at hs
  change (∑ x ∈ s, w2 (approachCritical pTwo n) x * tau (approachCritical pTwo n) (a - x)) ≤ C
  simp only [mul_comm (w2 _ _) (tau _ _)]
  exact hs.trans (hbound _ (hmem n) a)

private theorem line_neg (x : Sites) : line (-x) = line x := by
  rw [line, tau_even]
  rfl

private theorem triangle_chain (t u : Sites) :
    (∑' x : Sites, ∑' y : Sites, line (x - u) * line (y - x) * line (t - y)) =
      econv (econv line line) line (t - u) := by
  rw [← show (∑' x : Sites, ∑' y : Sites, line x * line (y - x) * line (t - u - y))
      = econv (econv line line) line (t - u) from triangle_inner_eq pc line (t - u)]
  rw [← tsum_add_right_eq (g := fun x => ∑' y : Sites,
    line (x - u) * line (y - x) * line (t - y)) u]
  refine tsum_congr fun x => ?_
  rw [← tsum_add_right_eq (g := fun y => line (x + u - u) * line (y - (x + u)) * line (t - y)) u]
  refine tsum_congr fun y => ?_
  rw [add_sub_cancel_right, show y + u - (x + u) = y - x by abel,
    show t - (y + u) = t - u - y by abel]

private theorem square_chain_le (a : Sites) :
    (∑' u : Sites, ∑' v : Sites, line u * line (v - u) * econv line line (a - v)) ≤
      criticalSquareSup := by
  unfold criticalSquareSup
  apply le_iSup_of_le a
  refine le_of_eq (tsum_congr fun u => tsum_congr fun v => ?_)
  rw [econv, ← ENNReal.tsum_mul_left]
  rw [← tsum_sub_right_eq (g := fun z => line u * line (v - u) *
    (line (a - v - z) * line z)) v]
  refine tsum_congr fun z => ?_
  rw [show a - v - (z - v) = a - z by abel]
  ac_rfl

private theorem tsum_diagram_swap (F : Sites → Sites → Sites → Sites → Sites → ℝ≥0∞) :
    (∑' x, ∑' y, ∑' z, ∑' u, ∑' v, F x y z u v) =
      ∑' u, ∑' v, ∑' x, ∑' y, ∑' z, F x y z u v := by
  calc
    _ = ∑' i : Sites × Sites × Sites, ∑' j : Sites × Sites, F i.1 i.2.1 i.2.2 j.1 j.2 := by
      simp only [ENNReal.tsum_prod']
    _ = ∑' j : Sites × Sites, ∑' i : Sites × Sites × Sites, F i.1 i.2.1 i.2.2 j.1 j.2 :=
      ENNReal.tsum_comm
    _ = _ := by simp only [ENNReal.tsum_prod']

private theorem hDiagram_slice (a b u v : Sites) :
    (∑' x : Sites, ∑' y : Sites, ∑' z : Sites,
      line z * line u * line (x - u) * line (y - x) * line (v - u) *
        line (z + a - v) * line (y + b - v)) =
      line u * line (v - u) * econv line line (a - v) *
        econv (econv line line) line (v - b - u) := by
  have hz : (∑' z : Sites, line z * line (z + a - v)) = econv line line (a - v) := by
    rw [← (Equiv.neg Sites).tsum_eq (fun z => line z * line (z + a - v)), econv]
    refine tsum_congr fun z => ?_
    change line (-z) * line (-z + a - v) = _
    rw [line_neg, show -z + a - v = a - v - z by abel, mul_comm]
  calc
    _ = ∑' x : Sites, ∑' y : Sites, (∑' z : Sites, line z * line (z + a - v)) *
        (line u * line (v - u) * (line (x - u) * line (y - x) * line (v - b - y))) := by
      refine tsum_congr fun x => tsum_congr fun y => ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun z => ?_
      rw [show y + b - v = -(v - b - y) by abel, line_neg]
      ac_rfl
    _ = ∑' x : Sites, ∑' y : Sites, (line u * line (v - u) * econv line line (a - v)) *
        (line (x - u) * line (y - x) * line (v - b - y)) := by
      rw [hz]
      exact tsum_congr fun x => tsum_congr fun y => by ac_rfl
    _ = _ := by simp_rw [ENNReal.tsum_mul_left, triangle_chain]

/-- [PROVED] Replacing the weighted line in Hara v3, (1.17), by its supremum leaves a
three-leg chain bounded by the plain triangle and a four-leg chain bounded by the square. -/
theorem hDiagram_two_le :
    Hara.hDiagram 2 ≤ Hara.lineSup 2 * BCHSS.plainTriangle pc * criticalSquareSup := by
  unfold Hara.hDiagram
  refine iSup_le fun a => iSup_le fun b => ?_
  let F (x y z u v : Sites) := line z * line u * line (x - u) * line (y - x) * line (v - u) *
    line (z + a - v) * line (y + b - v)
  let L := Hara.lineSup 2
  let T := BCHSS.plainTriangle pc
  have htriangle (t : Sites) : econv (econv line line) line t ≤ T := by
    change _ ≤ BCHSS.plainTriangle pc
    rw [plainTriangle_eq_iSup_econv]
    exact le_iSup (fun s => econv (econv line line) line s) t
  have hproduct : (∑' u : Sites, ∑' v : Sites, line u * line (v - u) * econv line line (a - v) *
      econv (econv line line) line (v - b - u)) ≤ criticalSquareSup * T := by
    calc
      _ ≤ ∑' u : Sites, ∑' v : Sites, line u * line (v - u) * econv line line (a - v) * T :=
        ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v =>
          mul_le_mul_right (htriangle (v - b - u)) _
      _ = (∑' u : Sites, ∑' v : Sites, line u * line (v - u) * econv line line (a - v)) * T := by
        simp_rw [ENNReal.tsum_mul_right]
      _ ≤ criticalSquareSup * T := mul_le_mul_left (square_chain_le a) _
  calc
    _ ≤ ∑' x, ∑' y, ∑' z, ∑' u, ∑' v, L * F x y z u v := by
      refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y =>
        ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v => ?_
      calc
        _ = weightedLine 2 x * F x y z u v := by dsimp [F]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_iSup (weightedLine 2) x) _
    _ = L * (∑' u, ∑' v, ∑' x, ∑' y, ∑' z, F x y z u v) := by
      simp_rw [ENNReal.tsum_mul_left]
      rw [tsum_diagram_swap F]
    _ ≤ L * (criticalSquareSup * T) := by
      apply mul_le_mul_right _ L
      simpa only [F, hDiagram_slice] using hproduct
    _ = _ := by
      change L * (criticalSquareSup * T) = L * T * criticalSquareSup
      ac_rfl

/-- [PROVED] All conclusions of the closing block of `claim20` follow from the finite
plain triangle and the subcritical `F3` bound. -/
theorem claim20_closing (hplain : BCHSS.plainTriangle pc < ⊤)
    (c : Fin 6 → ℝ) (hc : ∀ i, 0 < c i) (hpc : pTwo < pc)
    (hF3 : BddAbove (range fun p : Ico pTwo pc => F3 p.val c)) :
    (∀ y v, tau pc y ≤ (pc ^ latticeL1 v)⁻¹ * tau pc (y + v)) ∧
    Hara.lineSup 2 < ⊤ ∧ Hara.bubble 2 0 < ⊤ ∧
    Hara.hDiagram 2 ≤ Hara.lineSup 2 * BCHSS.plainTriangle pc * criticalSquareSup ∧
    (criticalSquareSup < ⊤ → Hara.hDiagram 2 < ⊤) := by
  obtain ⟨M, hM⟩ := hF3
  have hfar (p : ℝ) (hp : p ∈ Ico pTwo pc) (a : Sites) (ha : 1 < normsq a) :=
    F3_far_bounds hp hc (hM (mem_range_self (⟨p, hp⟩ : Ico pTwo pc))) a ha
  have hline := lineSup_two_lt_top hpc hplain fun p hp a ha => by
    rw [← W_zero_zero]
    exact (hfar p hp a ha).1
  have hbubble := bubble_two_zero_lt_top hpc fun p hp a =>
    W_one_zero_uniform hp (fun x hx => (hfar p hp x hx).2) a
  refine ⟨fun y v => ?_, hline, hbubble, hDiagram_two_le, hDiagram_lt_top_of_le hline hplain hDiagram_two_le⟩
  have hpos := pTwo_pos.trans hpc
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (pow_pos hpos _)).mpr (by
    rw [mul_comm]
    exact tau_mul_le_shift ⟨hpos.le, (spreadPc dd 1).2.2⟩ y v)

/-- [PROVED] The marked-diagram claim follows from the numerical ceilings, the
per-type ladder estimates of `BCHSSInput`, and the critical weighted bounds. -/
theorem claim20_proved : claim20 := by
  unfold claim20
  intro _ bchss
  dsimp only
  intro hGreen hB hT hPlain hOpen
  have hB₀ := classicalBarTriangle_nonneg
  have hT₀ := classicalOpenTriangle_nonneg
  obtain ⟨hBCap, hTCap, hSmall, hDoubleSmall⟩ := claim20_arithmetic hGreen hB₀ hT₀ hB hT
  have hPlainEq := plainTriangle_eq_ofReal hPlain
  have hOpenEq := openTriangle_eq_ofReal hPlain hOpen
  have hProduct : BCHSS.triangleProduct pc = ENNReal.ofReal
      (classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) := by
    rw [BCHSS.triangleProduct, hOpenEq, hPlainEq, ENNReal.ofReal_mul hT₀]
  have hProduct₀ : 0 ≤ classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3)) :=
    mul_nonneg hT₀ (Real.sSup_nonneg (forall_mem_range.2 (cpow_nonneg_of_nonneg (tau_nonneg pc) 3)))
  have hRatio₀ : 0 ≤ 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) :=
    mul_nonneg (mul_nonneg (by norm_num) hT₀) (add_nonneg zero_le_one hB₀)
  exact ⟨hBCap, hTCap, Tprime_le_one_add_B, hSmall, hDoubleSmall, hPlainEq, hOpenEq,
    triangleProduct_le_ofReal hPlain hOpen Tprime_le_one_add_B, haraTriangle_eq_ofReal hPlain,
    fun reverse a types => criticalLadderMass_some_le bchss hProduct hProduct₀ types reverse a,
    fun reverse a r => by
      simpa only [← mul_assoc] using criticalLadderMass_none_le bchss hProduct hProduct₀ r reverse a,
    claim20_geometric rfl hRatio₀ hDoubleSmall, claim20_closing hPlain⟩

end MSF10
