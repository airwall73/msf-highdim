import MSF10.Continuation

/-! Weighted continuity and the compact subcritical first-exit proposition. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (spreadPc)
open WP2 (Site)
open scoped Classical Topology

open private tau_param_mono from MSF10.Subcritical
open private summable_geometric_lattice from MSF10.PivotalIdentity
open private normsq_nonneg normsq_le_latticeL1_sq Jpow_eq_cpow stepSymbol_cos
  fourierReal_tsum_cos from MSF10.Continuation
open private configProb configWeight from MSF.Highdim.ProofWeakEscape
open private deletedTau_diagonal volumeConfig_prob V_two_one_mono
  J_summable J_nonneg cpow_summable conv_nonneg summable_conv summable_conv_term
  abs_stepSymbol_le_one stepSymbol_le_one from MSF10.OdeBlock

private theorem tau_nonneg (p : ℝ) (x : Site dd) : 0 ≤ tau p x := measureReal_nonneg

private theorem latticeNorm_nonneg (x : Site dd) : 0 ≤ latticeNorm x := Real.sqrt_nonneg _

private theorem latticeNorm_le_latticeL1 (x : Site dd) : latticeNorm x ≤ latticeL1 x :=
  Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, normsq_le_latticeL1_sq x⟩

private theorem latticeL1_le_dim_mul_norm (x : Site dd) :
    (latticeL1 x : ℝ) ≤ dd * latticeNorm x := by
  have h (i : Fin dd) : (↑(x i).natAbs : ℝ) ≤ latticeNorm x := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun j : Fin dd => (x j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hs : ∑ i : Fin dd, (↑(x i).natAbs : ℝ) ≤ ∑ _i : Fin dd, latticeNorm x :=
    Finset.sum_le_sum (fun i _ => h i)
  simpa [latticeL1, nsmul_eq_mul] using hs

/-- [PROVED] The finite-cut exponential decay theorem already in the project
supplies the Euclidean two-point form of the sharpness input. -/
theorem subcriticalSharpnessInput_proved : SubcriticalSharpnessInput := by
  constructor
  intro p hp
  let r := (p + pc) / 2
  have hr : r ∈ Ioo (0 : ℝ) pc := ⟨by dsimp [r]; linarith [hp.1, hp.2],
    by dsimp [r]; linarith [hp.2]⟩
  obtain ⟨C, ρ, hC, hρ, _, hbound⟩ := subcritical_tau_exponential_majorant hr
  have hlog : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
  refine ⟨C, -Real.log ρ, hC, neg_pos.mpr hlog, fun x => (hbound p (by dsimp [r]; linarith [hp.2]) x).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hexp : ρ ^ latticeL1 x = Real.exp ((latticeL1 x : ℝ) * Real.log ρ) := by
    rw [Real.exp_nat_mul, Real.exp_log hρ.1]
  rw [hexp, neg_neg, mul_comm (Real.log ρ)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (latticeNorm_le_latticeL1 x) hlog.le)

private theorem summable_weighted_exponential {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Summable (fun x : Site dd => (1 + latticeNorm x) ^ m * Real.exp (-c * latticeNorm x)) := by
  let ρ := Real.exp (-c / (2 * dd))
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by
    dsimp [dd]; linarith)⟩
  have hpoly := summable_pow_mul_geometric_of_norm_lt_one m
    (r := ρ) (by rw [Real.norm_of_nonneg hρ.1.le]; exact hρ.2)
  have hseq : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ m * ρ ^ n) := by
    apply (((summable_nat_add_iff 1).2 hpoly).div_const ρ).congr
    intro n
    push_cast
    rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hρ.1.ne', add_comm]
  let A := ∑' n : ℕ, (1 + (n : ℝ)) ^ m * ρ ^ n
  have hweight (x : Site dd) : 0 ≤ (1 + latticeNorm x) ^ m :=
    pow_nonneg (add_nonneg zero_le_one (latticeNorm_nonneg x)) _
  refine ((summable_geometric_lattice hρ dd).mul_left A).of_nonneg_of_le
    (fun x => mul_nonneg (hweight x) (Real.exp_pos _).le) ?_
  intro x
  have hdecay : Real.exp (-c * latticeNorm x) ≤ ρ ^ latticeL1 x * ρ ^ latticeL1 x := by
    rw [← pow_add]
    dsimp only [ρ]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have h : 0 ≤ 10 * latticeNorm x - (latticeL1 x : ℝ) := sub_nonneg.mpr (latticeL1_le_dim_mul_norm x)
    norm_num [dd]
    nlinarith only [mul_nonneg hc.le h]
  calc
    _ ≤ (1 + (latticeL1 x : ℝ)) ^ m * (ρ ^ latticeL1 x * ρ ^ latticeL1 x) := by
      exact mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (latticeNorm_nonneg x))
        (add_le_add_right (latticeNorm_le_latticeL1 x) 1) m) hdecay (Real.exp_pos _).le (by positivity)
    _ = ((1 + (latticeL1 x : ℝ)) ^ m * ρ ^ latticeL1 x) * ρ ^ latticeL1 x := by rw [mul_assoc]
    _ ≤ A * ρ ^ latticeL1 x :=
      mul_le_mul_of_nonneg_right
        (hseq.le_tsum _ (fun _ _ => mul_nonneg (by positivity) (pow_nonneg hρ.1.le _))) (pow_nonneg hρ.1.le _)

-- The uniform finite-volume Russo bound also controls the one-sided limit at zero.
private theorem tau_continuousOn {b : ℝ} (hb : b < pc) (hs : Summable (tau b)) (x : Site dd) :
    ContinuousOn (fun p => tau p x) (Icc 0 b) := by
  have hb₁ : b < 1 := hb.trans_le (spreadPc dd 1).property.2
  have hincrement {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
      tau q x ≤ tau p x + (20 * V b 2 1 x) * (q - p) := by
    rcases hpq.eq_or_lt with rfl | hpq
    · simp
    have hfin (F : Finset (MSF.Highdim.SpreadBond dd 1)) :
        finiteConnectivity F 0 x q ≤ finiteConnectivity F 0 x p + (20 * V b 2 1 x) * (q - p) := by
      have hdom {t : ℝ} (ht : t ∈ Icc p q) : t ∈ Icc (0 : ℝ) 1 :=
        ⟨hp.trans ht.1, ht.2.trans (hq.trans hb₁.le)⟩
      have hcont : ContinuousOn (finiteConnectivity F 0 x) (Icc p q) := by
        apply ContinuousOn.congr (f := fun t => configProb (fun _ : F => t) (finiteConnectionEvent F 0 x))
        · unfold configProb configWeight
          apply continuousOn_finsetSum _
          intro σ _
          by_cases hσ : σ ∈ finiteConnectionEvent F 0 x
          · simp only [ite_eq_left hσ]
            apply continuousOn_finsetProd _
            intro i _
            cases σ i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
          · simp only [ite_eq_right hσ]
            exact continuousOn_const
        · exact fun t ht => volumeConfig_prob F (hdom ht) _
      have hder (t : ℝ) (ht : t ∈ Ioo p q) := finiteConnectivity_deriv_le F 0 x
        ⟨hp.trans_lt ht.1, (ht.2.trans_le hq).trans hb₁⟩
        (hs.of_nonneg_of_le (tau_nonneg t) (tau_param_mono (ht.2.le.trans hq)))
      obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (finiteConnectivity F 0 x) hpq hcont
        (fun t ht => (hder t ht).1.differentiableWithinAt)
      have ht' := (hder t ht).2.trans (mul_le_mul_of_nonneg_left
        (V_two_one_mono (ht.2.le.trans hq) hs (x - 0)) (by norm_num : (0 : ℝ) ≤ 20))
      rw [he, sub_zero, div_le_iff₀ (sub_pos.mpr hpq)] at ht'
      linarith only [ht']
    have hlim (t : ℝ) := finiteConnectivity_tendsto_deletedTau 0 0 0 x t
    simp only [deletedTau_diagonal, sub_zero] at hlim
    exact le_of_tendsto_of_tendsto (hlim q) ((hlim p).add_const _) (Eventually.of_forall fun F => hfin _)
  intro p hp
  have hlim : Tendsto (fun q : ℝ => (20 * V b 2 1 x) * |q - p|) (𝓝[Icc 0 b] p) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun q : ℝ => (20 * V b 2 1 x) * |q - p|) (Icc 0 b) p := by
      fun_prop
    simpa only [sub_self, abs_zero, mul_zero] using hc.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with q hq
  rcases le_total p q with hpq | hqp
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (tau_param_mono hpq x)),
      abs_of_nonneg (sub_nonneg.mpr hpq)]
    linarith only [hincrement hp.1 hpq hq.2]
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (tau_param_mono hqp x)),
      abs_of_nonpos (sub_nonpos.mpr hqp), neg_sub]
    linarith only [hincrement hq.1 hqp hp.2]

private theorem tendsto_weighted_difference {S : Set ℝ} {p : ℝ} (hp : p ∈ S)
    {f : ℝ → Site dd → ℝ} {majorant weight : Site dd → ℝ}
    (hs : Summable (fun x => weight x * majorant x)) (hw : ∀ x, 0 ≤ weight x)
    (hb : ∀ q ∈ S, ∀ x, |f q x| ≤ majorant x) (hc : ∀ x, ContinuousOn (fun q => f q x) S) :
    Tendsto (fun q => ∑' x, weight x * |f q x - f p x|) (𝓝[S] p) (𝓝 0) := by
  simpa only [tsum_zero] using
    (tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) (hs.mul_left 2)
      (fun x => by
        have h : ContinuousWithinAt (fun q => weight x * |f q x - f p x|) S p :=
          (((hc x p hp).sub (continuousWithinAt_const (b := f p x))).abs.const_mul (weight x))
        simpa only [sub_self, abs_zero, mul_zero] using h.tendsto)
      (by
        filter_upwards [self_mem_nhdsWithin] with q hq
        intro x
        rw [Real.norm_of_nonneg (mul_nonneg (hw x) (abs_nonneg _))]
        calc
          _ ≤ weight x * (majorant x + majorant x) :=
            mul_le_mul_of_nonneg_left ((by simpa using abs_sub_le (f q x) 0 (f p x) :
              |f q x - f p x| ≤ |f q x| + |f p x|).trans (add_le_add (hb q hq x) (hb p hp x))) (hw x)
          _ = _ := by ring))

private structure DominatedKernel (S : Set ℝ) (f : ℝ → Site dd → ℝ) where
  majorant : Site dd → ℝ
  summable : Summable majorant
  nonneg : ∀ x, 0 ≤ majorant x
  bounds : ∀ p ∈ S, ∀ x, 0 ≤ f p x ∧ f p x ≤ majorant x
  continuous : ∀ x, ContinuousOn (fun p => f p x) S

private def DominatedKernel.const {S : Set ℝ} {f : Site dd → ℝ}
    (hs : Summable f) (hn : ∀ x, 0 ≤ f x) : DominatedKernel S (fun _ => f) :=
  ⟨f, hs, hn, fun _ _ x => ⟨hn x, le_rfl⟩, fun _ => continuousOn_const⟩

private def DominatedKernel.convolve {S : Set ℝ} {f g : ℝ → Site dd → ℝ}
    (F : DominatedKernel S f) (G : DominatedKernel S g) : DominatedKernel S (fun p => conv (f p) (g p)) where
  majorant := conv F.majorant G.majorant
  summable := summable_conv F.summable G.summable F.nonneg G.nonneg
  nonneg := conv_nonneg F.nonneg G.nonneg
  bounds p hp x := by
    have h (y : Site dd) : 0 ≤ f p (x - y) * g p y ∧ f p (x - y) * g p y ≤ F.majorant (x - y) * G.majorant y :=
      ⟨mul_nonneg (F.bounds p hp _).1 (G.bounds p hp _).1,
        mul_le_mul (F.bounds p hp _).2 (G.bounds p hp _).2 (G.bounds p hp _).1 (F.nonneg _)⟩
    have hs := summable_conv_term F.summable G.summable F.nonneg G.nonneg x
    exact ⟨tsum_nonneg fun y => (h y).1,
      (hs.of_nonneg_of_le (fun y => (h y).1) (fun y => (h y).2)).tsum_le_tsum (fun y => (h y).2) hs⟩
  continuous x := continuousOn_tsum (fun y => (F.continuous (x - y)).mul (G.continuous y))
    (summable_conv_term F.summable G.summable F.nonneg G.nonneg x) (fun y p hp => by
      rw [Real.norm_of_nonneg (mul_nonneg (F.bounds p hp _).1 (G.bounds p hp _).1)]
      exact mul_le_mul (F.bounds p hp _).2 (G.bounds p hp _).2 (G.bounds p hp _).1 (F.nonneg _))

private def DominatedKernel.cpow {S : Set ℝ} {f : ℝ → Site dd → ℝ}
    (F : DominatedKernel S f) (n : ℕ) : DominatedKernel S (fun p => cpow (f p) n) := by
  induction n with
  | zero => exact .const (cpow_summable J_summable J_nonneg 0).1 (cpow_summable J_summable J_nonneg 0).2
  | succ n ih => exact ih.convolve F

private theorem continuousOn_sup_of_uniform_difference {ι : Type*} {A : Set ι} {S : Set ℝ} (hn : A.Nonempty)
    {f : ℝ → ι → ℝ} (hb : ∀ p ∈ S, BddAbove (f p '' A))
    (hd : ∀ p ∈ S, ∃ d : ℝ → ℝ, Tendsto d (𝓝[S] p) (𝓝 0) ∧
      ∀ q ∈ S, ∀ i ∈ A, |f q i - f p i| ≤ d q) :
    ContinuousOn (fun p => sSup (f p '' A)) S := by
  intro p hp
  obtain ⟨d, hlim, hdiff⟩ := hd p hp
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Real.dist_eq, abs_le]
  have bound {u v : ℝ} (hv : v ∈ S) (h : ∀ i ∈ A, f u i - f v i ≤ d q) :
      sSup (f u '' A) ≤ sSup (f v '' A) + d q := by
    apply csSup_le (hn.image _)
    rintro _ ⟨i, hi, rfl⟩
    have hle := le_csSup (hb v hv) (mem_image_of_mem (f v) hi)
    linarith only [h i hi, hle]
  have h₁ := bound hp fun i hi => (le_abs_self _).trans (hdiff q hq i hi)
  have h₂ := bound (u := p) hq fun i hi =>
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff q hq i hi)
  constructor <;> linarith only [h₁, h₂]

private theorem DominatedKernel.continuousOn_sup {S : Set ℝ} {f : ℝ → Site dd → ℝ}
    (F : DominatedKernel S f) {A : Set (Site dd)} (hA : A.Nonempty) :
    ContinuousOn (fun p => sSup (f p '' A)) S := by
  apply continuousOn_sup_of_uniform_difference hA
  · intro p hp
    refine ⟨∑' x, F.majorant x, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact (F.bounds p hp x).2.trans (F.summable.le_tsum x fun y _ => F.nonneg y)
  · intro p hp
    refine ⟨fun q => ∑' x, |f q x - f p x|, ?_, ?_⟩
    · simpa only [one_mul] using tendsto_weighted_difference hp (weight := fun _ => 1)
        (by simpa only [one_mul] using F.summable) (fun _ => zero_le_one)
        (fun q hq x => by rw [abs_of_nonneg (F.bounds q hq x).1]; exact (F.bounds q hq x).2) F.continuous
    · intro q hq x _
      have hs (r) (hr : r ∈ S) := F.summable.of_nonneg_of_le
        (fun y => (F.bounds r hr y).1) (fun y => (F.bounds r hr y).2)
      exact ((hs q hq).sub (hs p hp)).abs.le_tsum x (fun _ _ => abs_nonneg _)

private theorem fourier_difference_le {f g : Site dd → ℝ} (hf : Summable (fun x => |f x|))
    (hg : Summable (fun x => |g x|)) (k : Frequency) :
    |fourierReal f k - fourierReal g k| ≤ ∑' x, |f x - g x| := by
  have hs {u : Site dd → ℝ} (hu : Summable (fun x => |u x|)) :
      Summable (fun x => u x * Real.cos (phase k x)) := by
    apply hu.of_norm_bounded
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hdiff := (hf.of_abs.sub hg.of_abs).abs
  rw [fourierReal_tsum_cos hf, fourierReal_tsum_cos hg, ← (hs hf).tsum_sub (hs hg)]
  have hterm (x : Site dd) : |f x * Real.cos (phase k x) - g x * Real.cos (phase k x)| ≤ |f x - g x| := by
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc
    _ ≤ ∑' x, |f x * Real.cos (phase k x) - g x * Real.cos (phase k x)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ((hs hf).sub (hs hg)).norm
    _ ≤ _ := ((hs hf).sub (hs hg)).abs.tsum_le_tsum hterm hdiff

private theorem fourierReal_zero_kernel (k : Frequency) : fourierReal (fun _ => 0) k = 0 := by
  simp [fourierReal, fourier]

private theorem abs_one_sub_step_le (k : Frequency) : |1 - stepSymbol k| ≤ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (stepSymbol_le_one k))]
  linarith [abs_stepSymbol_le_one k, neg_abs_le (stepSymbol k)]

private theorem fourierSup_bddAbove {p : ℝ} (hs : Summable (tau p)) :
    BddAbove ((fun k => (1 - stepSymbol k) * fourierReal (tau p) k) '' torusBox) := by
  refine ⟨2 * chi p, ?_⟩
  rintro _ ⟨k, _, rfl⟩
  have h := fourier_difference_le (f := tau p) (g := fun _ => 0)
    (by simpa only [abs_of_nonneg (tau_nonneg p _)] using hs) (by simp) k
  simp only [fourierReal_zero_kernel, sub_zero, abs_of_nonneg (tau_nonneg p _)] at h
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (abs_one_sub_step_le k) h (abs_nonneg _) (by norm_num)

private theorem zero_mem_torusBox : 0 ∈ torusBox := by
  exact ⟨fun _ => neg_nonpos.mpr Real.pi_nonneg, fun _ => Real.pi_nonneg⟩

private theorem stepSymbol_lt_one_on_torus {k : Frequency} (hk : k ∈ torusBox) (hk₀ : k ≠ 0) :
    stepSymbol k < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk₀ (funext h)
  have habs : |k i| ≤ Real.pi := abs_le.mpr ⟨hk.1 i, hk.2 i⟩
  have hcos : Real.cos (k i) < 1 := by
    rw [← Real.cos_abs, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl habs (abs_pos.mpr hi)
  have hsum : ∑ j : Fin dd, Real.cos (k j) < ∑ _j : Fin dd, (1 : ℝ) :=
    Finset.sum_lt_sum (fun j _ => Real.cos_le_one _) ⟨i, Finset.mem_univ _, hcos⟩
  rw [stepSymbol_cos, div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)]
  simpa [dd] using hsum

/-- [PROVED] A ceiling on the normalized supremum gives the pointwise infrared bound. -/
theorem infraredBound_of_F2_le {p g : ℝ} (hs : Summable (tau p)) (h : F2 p ≤ g) :
    InfraredBound p (alpha * g) := by
  intro k hk hk₀
  have hpoint := le_csSup (fourierSup_bddAbove hs)
    (mem_image_of_mem (fun k => (1 - stepSymbol k) * fourierReal (tau p) k) hk)
  have ha : 0 < alpha := by norm_num [alpha]
  have hsup : sSup ((fun k => (1 - stepSymbol k) * fourierReal (tau p) k) '' torusBox) ≤ alpha * g := by
    rw [F2, ← div_eq_inv_mul, div_le_iff₀ ha] at h
    simpa only [mul_comm] using h
  have hpos := sub_pos.mpr (stepSymbol_lt_one_on_torus hk hk₀)
  rw [greenSymbol, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hpoint.trans hsup

/-- [PROVED] Sharpness at the upper endpoint gives a common envelope, all
weighted ℓ¹ limits, and continuity of the seven bootstrap entries. -/
theorem claim02_proved (sharpness : SubcriticalSharpnessInput) : claim02 := by
  intro a b hsub
  by_cases hab : a ≤ b
  · have hb := hsub (right_mem_Icc.mpr hab)
    obtain ⟨C, c, hC, hc, hbound⟩ := sharpness.exponentialDecay b hb
    let M (x : Site dd) := C * Real.exp (-c * latticeNorm x)
    have hM (p : ℝ) (hp : p ∈ Icc a b) (x : Site dd) : tau p x ≤ M x :=
      (tau_param_mono hp.2 x).trans (hbound x)
    have hn (m : ℕ) : Summable (fun x : Site dd => (1 + latticeNorm x) ^ m * M x) := by
      simpa only [M, mul_left_comm C] using (summable_weighted_exponential hc m).mul_left C
    have hs : Summable M := by simpa only [pow_zero, one_mul] using hn 0
    have hτ : ∀ p ∈ Icc a b, Summable (tau p) :=
      fun p hp => hs.of_nonneg_of_le (tau_nonneg p) (hM p hp)
    have hpoint (x : Site dd) : ContinuousOn (fun p => tau p x) (Icc a b) :=
      (tau_continuousOn hb.2 (hτ b (right_mem_Icc.mpr hab)) x).mono fun p hp => ⟨(hsub hp).1, hp.2⟩
    have hweight (m : ℕ) (x : Site dd) : 0 ≤ (1 + latticeNorm x) ^ m :=
      pow_nonneg (add_nonneg zero_le_one (latticeNorm_nonneg x)) _
    have hdiff (m : ℕ) (p : ℝ) (hp : p ∈ Icc a b) := tendsto_weighted_difference hp (hn m)
      (hweight m) (fun q hq x => by rw [abs_of_nonneg (tau_nonneg q x)]; exact hM q hq x) hpoint
    refine ⟨⟨C, c, hC, hc, hM⟩, fun m p hp => ⟨?_, hdiff m p hp⟩, ?_, ?_⟩
    · exact (hn m).of_nonneg_of_le (fun x => mul_nonneg (hweight m x) (tau_nonneg p x))
        (fun x => mul_le_mul_of_nonneg_left (hM p hp x) (hweight m x))
    · apply ContinuousOn.const_mul _ alpha⁻¹
      apply continuousOn_sup_of_uniform_difference ⟨0, zero_mem_torusBox⟩ (fun p hp => fourierSup_bddAbove (hτ p hp))
      intro p hp
      have h₀ := hdiff 0 p hp
      simp only [pow_zero, one_mul] at h₀
      refine ⟨fun q => 2 * ∑' x, |tau q x - tau p x|, by simpa only [mul_zero] using h₀.const_mul 2, ?_⟩
      intro q hq k _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (abs_one_sub_step_le k) (fourier_difference_le (f := tau q) (g := tau p)
        (by simpa only [abs_of_nonneg (tau_nonneg q _)] using hτ q hq)
        (by simpa only [abs_of_nonneg (tau_nonneg p _)] using hτ p hp) k) (abs_nonneg _) (by norm_num)
    · have hsq (x : Site dd) : normsq x ≤ (1 + latticeNorm x) ^ 2 := by
        have he : latticeNorm x ^ 2 = normsq x := Real.sq_sqrt (normsq_nonneg x)
        nlinarith only [he, latticeNorm_nonneg x]
      let T : DominatedKernel (Icc a b) tau :=
        ⟨M, hs, fun _ => by dsimp [M]; positivity, fun p hp x => ⟨tau_nonneg p x, hM p hp x⟩, hpoint⟩
      let U : DominatedKernel (Icc a b) w2 :=
        ⟨fun x => normsq x * M x, (hn 2).of_nonneg_of_le (fun x => mul_nonneg (normsq_nonneg x) (T.nonneg x))
          (fun x => mul_le_mul_of_nonneg_right (hsq x) (T.nonneg x)),
          fun x => mul_nonneg (normsq_nonneg x) (T.nonneg x),
          fun p hp x => ⟨mul_nonneg (normsq_nonneg x) (tau_nonneg p x),
            mul_le_mul_of_nonneg_left (hM p hp x) (normsq_nonneg x)⟩,
          fun x => (hpoint x).const_mul (normsq x)⟩
      let weights (n l : ℕ) : DominatedKernel (Icc a b) (fun p => W p n l) := by
        unfold W V
        rw [Jpow_eq_cpow l]
        exact ((T.cpow n).convolve (.const (cpow_summable J_summable J_nonneg l).1
          (cpow_summable J_summable J_nonneg l).2)).convolve U
      have hoff (n l : ℕ) : ContinuousOn (fun p => offOriginSup (W p n l)) (Icc a b) :=
        (weights n l).continuousOn_sup ⟨eOne, by
          simp only [mem_compl_iff, mem_singleton_iff]
          intro h
          have he := congrFun h (0 : Fin dd)
          simp [eOne, basisSite] at he⟩
      intro i
      fin_cases i <;> simp [box] <;>
        first | exact (weights 1 6).continuous 0 | apply hoff
  · have hempty : Icc a b = ∅ := Icc_eq_empty hab
    simp only [hempty, notMem_empty, false_implies, implies_true, and_true, continuousOn_empty]
    exact ⟨1, 1, zero_lt_one, zero_lt_one⟩

private theorem first_contact {ι : Type*} [Finite ι] {a p : ℝ} (hap : a ≤ p)
    {f : ι → ℝ → ℝ} {cap improved : ι → ℝ} (hc : ∀ i, ContinuousOn (f i) (Icc a p))
    (hstart : ∀ i, f i a < cap i) (hstrict : ∀ i, improved i < cap i)
    (hstep : ∀ t ∈ Icc a p, (∀ s ∈ Icc a t, ∀ i, f i s ≤ cap i) → ∀ i, f i t ≤ improved i) :
    ∀ i, f i p ≤ improved i := by
  let hit := ⋃ i, Icc a p ∩ (f i) ⁻¹' Ici (cap i)
  have hhit (t : ℝ) : t ∈ hit ↔ t ∈ Icc a p ∧ ∃ i, cap i ≤ f i t := by
    simp only [hit, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici, exists_and_left]
  have hno : ¬hit.Nonempty := by
    intro hne
    have hclosed : IsClosed hit := isClosed_iUnion_of_finite fun i =>
      (hc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcompact := isCompact_Icc.of_isClosed_subset hclosed fun t ht => ((hhit t).mp ht).1
    obtain ⟨t, ht, hmin⟩ := hcompact.exists_isMinOn hne continuousOn_id
    obtain ⟨ht', i, hi⟩ := (hhit t).mp ht
    have hprefix (s : ℝ) (hs : s ∈ Icc a t) (j : ι) : f j s ≤ cap j := by
      by_contra! hexcess
      have hsubset : Icc a s ⊆ Icc a p := Icc_subset_Icc_right (hs.2.trans ht'.2)
      obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.1 ((hc j).mono hsubset)
        (show cap j ∈ Icc (f j a) (f j s) from ⟨(hstart j).le, hexcess.le⟩)
      have hrt : r < t := (hr.2.lt_of_ne (fun h => hexcess.ne (h ▸ he).symm)).trans_le hs.2
      exact hrt.not_ge (hmin ((hhit r).mpr ⟨hsubset hr, j, he.ge⟩))
    exact (hi.trans (hstep t ht' hprefix i)).not_gt (hstrict i)
  exact hstep p (right_mem_Icc.mpr hap) fun s hs i =>
    (lt_of_not_ge fun h => hno ⟨s, (hhit s).mpr ⟨hs, i, h⟩⟩).le

/-- [PROVED] The compact subcritical first-exit proposition in manuscript §1.
It applies at each subcritical right endpoint, even if `b` is above criticality. -/
theorem bootstrap_first_exit (h02 : claim02) {a b g g' : ℝ} {c c' : Fin 6 → ℝ} (ha : 0 ≤ a)
    (hg : F2 a < g) (hc : ∀ i, box a i < c i) (hg' : g' < g) (hc' : ∀ i, c' i < c i)
    (hstep : ∀ t ∈ Icc a b ∩ Ico 0 pc,
      (∀ s ∈ Icc a t, F2 s ≤ g ∧ ∀ i, box s i ≤ c i) → F2 t ≤ g' ∧ ∀ i, box t i ≤ c' i) :
    ∀ p ∈ Icc a b ∩ Ico 0 pc, F2 p ≤ g' ∧ (∀ i, box p i ≤ c' i) ∧ InfraredBound p (alpha * g) := by
  intro p hp
  have hprefix (t : ℝ) (ht : t ∈ Icc a p) : t ∈ Icc a b ∩ Ico 0 pc :=
    ⟨⟨ht.1, ht.2.trans hp.1.2⟩, ha.trans ht.1, ht.2.trans_lt hp.2.2⟩
  obtain ⟨_, hs, hF, hW⟩ := h02 a p fun t ht => (hprefix t ht).2
  let f (i : Option (Fin 6)) : ℝ → ℝ := i.elim F2 fun j t => box t j
  let cap (i : Option (Fin 6)) := i.elim g c
  let imp (i : Option (Fin 6)) := i.elim g' c'
  have h := first_contact hp.1.1 (f := f) (cap := cap) (improved := imp)
    (fun i => by cases i; exact hF; exact hW _)
    (fun i => by cases i; exact hg; exact hc _)
    (fun i => by cases i; exact hg'; exact hc' _)
    (fun t ht hgood i => by
      have himp := hstep t (hprefix t ht) (fun s hs => ⟨hgood s hs none, fun j => hgood s hs (some j)⟩)
      cases i
      · exact himp.1
      · exact himp.2 _)
  have hτ : Summable (tau p) := by
    simpa only [pow_zero, one_mul] using (hs 0 p (right_mem_Icc.mpr hp.1.1)).1
  exact ⟨h none, fun i => h (some i), infraredBound_of_F2_le hτ ((h none : F2 p ≤ g').trans hg'.le)⟩


/-! The theorem that `claim01` (as stated before the R4k repair) is false for the negative starting
parameter `a = -1` was recorded here while the statement still lacked its positivity hypothesis. R4k added
`0 ≤ a` to `claim01`, which excludes that counterexample, so the theorem no longer typechecks and is removed.
The counterexample itself, with the `a = -1`, `b = 0` witness, is recorded in `R4i-report.md` and in the
d10 ledger entry for round 19. -/

/-- [PROVED] The first conjunct of `claim14` with its integrability hypothesis. -/
theorem claim14_orbit_inversion_proved (v : Frequency → ℝ) (f : Site dd → ℝ)
    (hv : Integrable v torusMeasure) (hs : ∀ x σ sign, f (signedPermutation x σ sign) = f x)
    (hinv : ∀ x, (inverseFourier (fun k => (v k : ℂ)) x).re = f x) :
    ∀ x, f x = torusIntegral (fun k => v k * orbitCos x k) :=
  continuation_orbit_inversion v hv f hs hinv

/-- [PROVED] The repaired orbit inversion and the endpoint estimates give `claim14`. -/
theorem claim14_proved : claim14 := by
  refine ⟨claim14_orbit_inversion_proved, fun _ hx => continuation_orbit_card hx,
    continuation_neighbour_orbit, ?_⟩
  intro n hn t
  exact ⟨fun x => ⟨continuation_green_cauchy_schwarz hn t x, continuation_orbit_moment_formula hn x⟩,
    fun x hx => continuation_neighbour_bound hn t x hx, continuation_origin_bound hn t,
    fun i m hm => continuation_axis_bound hn i m hm, fun _ hx => continuation_multiple_coordinates_bound hn hx⟩

end MSF10
