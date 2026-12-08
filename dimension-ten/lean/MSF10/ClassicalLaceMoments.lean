import MSF10.ClassicalLaceComparison

/-! Weighted estimates at order zero and the absolute-moment implication for the series. -/

noncomputable section

namespace MSF10.ClassicalLace

open Set
open WP2 (Site)
open scoped Classical ENNReal

open private weightedLine from MSF10.InputDefinitions
open private tau_nonneg from MSF10.Subcritical
open private normsq_nonneg from MSF10.Continuation

private abbrev Sites := Site dd

private theorem zeroth_le_tau_sq (p : unitInterval) (hp : (p : ℝ) ≤ pc) (x : Sites) :
    (pivotalCoefficient p 0 x).toReal ≤ tau pc x * tau pc x := by
  have h := pivotalCoefficient_le_diagramMajorant p hp 0 x
  change pivotalCoefficient p 0 x ≤ ENNReal.ofReal (tau pc x) * ENNReal.ofReal (tau pc x) at h
  rw [← ENNReal.ofReal_mul (tau_nonneg pc x)] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (tau_nonneg pc x) (tau_nonneg pc x)))

/-- [PROVED] The square of the two-point function bounds the order-zero marked moment.
Apply the bubble at displacement zero, using the same two weights as in Hara v3,
Lemma 1.8(ii). -/
theorem pivotalCoefficient_zero_moment (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hBubble : Hara.bubble β γ < ∞) :
    Summable (fun x : Sites => latticeNorm x ^ (β + γ) * (pivotalCoefficient p 0 x).toReal) := by
  let F (x : Sites) := weightedLine β x * weightedLine γ (0 - x)
  have hF : (∑' x : Sites, F x) ≤ Hara.bubble β γ :=
    le_iSup (fun a : Sites => ∑' x : Sites, weightedLine β x * weightedLine γ (a - x)) (0 : Sites)
  apply (ENNReal.summable_toReal (hF.trans_lt hBubble).ne).of_nonneg_of_le
    (fun x => mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ENNReal.toReal_nonneg)
  intro x
  have hn : 0 ≤ latticeNorm x := Real.sqrt_nonneg _
  have hneg : latticeNorm (-x) = latticeNorm x := by simp [latticeNorm, Pi.neg_apply]
  calc
    _ ≤ latticeNorm x ^ (β + γ) * (tau pc x * tau pc x) :=
      mul_le_mul_of_nonneg_left (zeroth_le_tau_sq p hp x) (Real.rpow_nonneg hn _)
    _ = (F x).toReal := by
      simp only [F, weightedLine, zero_sub, tau_even, hneg, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hn _) (tau_nonneg pc x)),
        Real.rpow_add_of_nonneg hn hβ hγ]
      ac_rfl

/-- [PROVED] The order-zero coefficient has the pointwise decay in Hara v3, Lemma 1.7,
under its two-point hypothesis. -/
theorem pivotalCoefficient_zero_decay (p : unitInterval) (hp : (p : ℝ) ≤ pc) {a C : ℝ}
    (hτ : ∀ x : Sites, tau pc x ≤ C * max 1 (latticeNorm x) ^ (-a)) (x : Sites) :
    (pivotalCoefficient p 0 x).toReal ≤ C ^ 2 * max 1 (latticeNorm x) ^ (-2 * a) := by
  refine (zeroth_le_tau_sq p hp x).trans ((mul_le_mul (hτ x) (hτ x) (tau_nonneg pc x)
    ((tau_nonneg pc x).trans (hτ x))).trans_eq ?_)
  have hpos : 0 < max 1 (latticeNorm x) := zero_lt_one.trans_le (le_max_left _ _)
  rw [show -2 * a = -a + -a by ring, Real.rpow_add hpos]
  ring

set_option maxHeartbeats 600000 in
/-- [PROVED] A summable weighted bound for the positive orders, together with the
order-zero bubble estimate, transfers to the absolute moment of the signed coefficient. -/
theorem coefficient_moment_of_summed_positiveOrders (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hBubble : Hara.bubble β γ < ∞)
    (hPositive : Summable (fun nx : ℕ × Sites =>
      latticeNorm nx.2 ^ (β + γ) * (pivotalCoefficient p (nx.1 + 1) nx.2).toReal)) :
    Hara.Moment (coefficient p) (β + γ) := by
  let F (x : Sites) (n : ℕ) := latticeNorm x ^ (β + γ) * (pivotalCoefficient p n x).toReal
  have hF₀ (x : Sites) (n : ℕ) : 0 ≤ F x n :=
    mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) ENNReal.toReal_nonneg
  have hSwap : Summable (fun xn : Sites × ℕ => F xn.1 (xn.2 + 1)) :=
    hPositive.comp_injective (i := fun xn : Sites × ℕ => (xn.2, xn.1))
      (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  obtain ⟨hCols, hS⟩ := (summable_prod_of_nonneg (fun xn : Sites × ℕ => hF₀ xn.1 (xn.2 + 1))).mp hSwap
  have hZero : Summable (fun x => F x 0) := pivotalCoefficient_zero_moment p hp hβ hγ hBubble
  have hFull : Summable (fun x : Sites => ∑' n, F x n) :=
    (hZero.add hS).congr (fun x => (tsum_eq_zero_add' (f := F x) (hCols x)).symm)
  unfold Hara.Moment
  apply hFull.of_nonneg_of_le (fun x => mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (abs_nonneg _))
  intro x
  let w := latticeNorm x ^ (β + γ)
  let g (n : ℕ) := w * ((-1 : ℝ) ^ n * (pivotalCoefficient p n x).toReal)
  have hw : 0 ≤ w := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hg (n : ℕ) : ‖g n‖ = F x n := by
    change ‖w * ((-1 : ℝ)^n * (pivotalCoefficient p n x).toReal)‖ = _
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hw]
    rfl
  have hFx : Summable (F x) := (summable_nat_add_iff (f := F x) 1).mp (hCols x)
  have hgsum : Summable (fun n => ‖g n‖) := hFx.congr (fun n => (hg n).symm)
  change w * |coefficient p x| ≤ _
  calc
    w * |coefficient p x| = |w * coefficient p x| := by rw [abs_mul, abs_of_nonneg hw]
    _ = ‖∑' n, g n‖ := by
      rw [Real.norm_eq_abs]
      congr 1
      exact (tsum_mul_left (a := w)).symm
    _ ≤ _ := (norm_tsum_le_tsum_norm hgsum).trans_eq (tsum_congr hg)

/-- [PROVED] For the initial second moment of the critical expansion, the remaining
weighted sum is the sum over strictly positive orders. -/
theorem coefficient_secondMoment_of_summed_positiveOrders (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (hBubble : Hara.bubble 2 0 < ∞)
    (hPositive : Summable (fun nx : ℕ × Sites =>
      normsq nx.2 * (pivotalCoefficient p (nx.1 + 1) nx.2).toReal)) :
    Summable (fun x : Sites => normsq x * |coefficient p x|) := by
  have hNorm (x : Sites) : latticeNorm x ^ ((2 : ℝ) + 0) = normsq x := by
    rw [add_zero, Real.rpow_two]
    exact Real.sq_sqrt (normsq_nonneg x)
  simpa only [Hara.Moment, hNorm] using coefficient_moment_of_summed_positiveOrders p hp
    (by norm_num : (0 : ℝ) ≤ 2) le_rfl hBubble (by simpa only [hNorm] using hPositive)

end MSF10.ClassicalLace
