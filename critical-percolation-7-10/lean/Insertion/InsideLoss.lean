module

public import Insertion.Pairing

@[expose] public section


/-! S12, S14, lines 450–456 and 491–498. The two-step term in the
cosine budget inside the bootstrap. Only regular frequencies enter. -/
noncomputable section
namespace C710.HKS.Double
open MeasureTheory Filter Finset Torus Numeric Diagrams Criterion Bootstrap
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem angular_drop_abs (hd : 7 ≤ d) (h : Admissible S) (hn : S.Nonempty)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hi : Inside S p)
    {k l : Frequency d} (hr : regular S k l) :
    |drop (product S p) k l| ≤ Cost.g * comparison S k l := by
  have hm : BddAbove (Set.range (test S p)) := by
    obtain ⟨C,hc,hg⟩ := generated_gap (by omega : 0 < d) h
    let B := (d:ℝ)^2*C*∑' x, bracket x ^ 2 * |line S p x|
    refine ⟨max B 0,?_⟩
    rintro _ ⟨⟨k',l'⟩,rfl⟩
    by_cases hr' : regular S k' l'
    · simp only [test,ite_eq_left hr']
      apply le_max_of_le_left
      exact test_control h hn hc hg hr' (by
        simp only [abs_of_nonneg (line_pos h _ _)]; exact line_second h hb hs)
        (delta_sum h hs k' l')
    · simp [test,hr']
  have ht : test S p (k,l) ≤ 270/100 := (le_csSup hm ⟨(k,l),rfl⟩).trans hi.2.2
  simp only [test,ite_eq_left hr] at ht
  rw [div_le_iff₀ (hr.2.2.1.trans_le (comparison_le h hn hr))] at ht
  rw [show drop (product S p) k l = -delta S p k l by unfold drop delta; ring]
  rw [abs_neg]
  exact ht.trans_eq (by norm_num [Cost.g])

theorem angular_drop (hd : 7 ≤ d) (h : Admissible S) (hn : S.Nonempty)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hi : Inside S p)
    {k l : Frequency d} (hr : regular S k l) :
    drop (product S p) k l ≤ Cost.g * comparison S k l :=
  (le_abs_self _).trans (angular_drop_abs hd h hn hs hb hi hr)

theorem comparison_price (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (k : Frequency d) (hc : Common S) :
    let f := fun l => stepSymbol S l ^ 2 * green S l * comparison S k l
    Integrable f (torusMeasure d) ∧
      (∫ l, f l ∂torusMeasure d) ≤ 5*Cost.e₃*(1-stepSymbol S k) := by
  have h1 := triple_le hd h hu 0 0 k
  have h2 := triple_le hd h hu 0 0 (-k)
  have h3 := triple_le hd h hu 0 k (-k)
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hg : 0 ≤ 1-stepSymbol S k := sub_nonneg.mpr
    (abs_le.mp (Symbol.step_abs_le h.finite hn k)).2
  have he : (fun l => stepSymbol S l ^ 2 * green S l * comparison S k l) =
      fun l => ((triple S 0 0 k l + triple S 0 0 (-k) l)/2 + 4*triple S 0 k (-k) l) *
        (1-stepSymbol S k) := by
    funext l
    simp only [triple,add_zero,← sub_eq_add_neg,comparison]
    ring
  dsimp only
  rw [he]
  have ha : Integrable (fun l => (triple S 0 0 k l + triple S 0 0 (-k) l)/2) (torusMeasure d) :=
    (h1.1.add h2.1).div_const (2:ℝ)
  have hb := h3.1.const_mul (4:ℝ)
  refine ⟨(ha.add hb).mul_const _,?_⟩
  rw [integral_mul_const,integral_add ha hb,integral_div,integral_add h1.1 h2.1,
    integral_const_mul]
  exact mul_le_mul_of_nonneg_right (by unfold Cost.e₃; linarith [h1.2,h2.2,h3.2,hc.e3]) hg

theorem inside_absolute (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hi : Inside S p)
    (k : Frequency d) (hk : k ∈ torusBox d) (hk0 : k ≠ 0) (hc : Common S) :
    (∫ l, |stepSymbol S l ^ 2 * (fourier (tau S p) l).re * drop (product S p) k l|
      ∂torusMeasure d) ≤ Cost.l * Cost.g * (5*Cost.e₃*(1-stepSymbol S k)) := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hl : 0 < Cost.l := by norm_num [Cost.l]
  have hg : 0 < Cost.g := by norm_num [Cost.g]
  have ht := comparison_price hd h hu k hc
  have hp := mul_le_mul_of_nonneg_left ht.2 (mul_pos hl hg).le
  rw [← integral_const_mul] at hp
  apply le_trans _ hp
  have hc' := step_continuous h.finite
  have ht' := Inversion.continuous_fourier hs
  apply integral_mono_ae _ (ht.1.const_mul _)
  · filter_upwards [almost_everywhere_box d (by omega),regular_shift hd h hu k,
      regular_shift hd h hu (-k)] with l h0 h1 h2
    have hr : regular S k l := ⟨hk,h0.1,Symbol.gap_pos h.finite hu hk hk0,
      Symbol.gap_pos h.finite hu h0.1 h0.2,h1,by rwa [sub_eq_add_neg]⟩
    have hm : profile S p l ≤ Cost.l :=
      (le_csSup (profile_bdd h hn p) (show profile S p l ∈ profile S p '' torusBox d from
        ⟨l,h0.1,rfl⟩)).trans hi.2.1
    have hu' : (fourier (tau S p) l).re ≤ Cost.l * green S l := by
      rw [green,← div_eq_mul_inv,le_div_iff₀ hr.2.2.2.1,mul_comm]
      exact hm
    rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg (stepSymbol S l)) (Lace.positive_fourier h hs l))]
    have hd' := angular_drop_abs hd h hn hs hb hi hr
    have hb' := mul_le_mul_of_nonneg_left hd'
      (mul_nonneg (sq_nonneg (stepSymbol S l)) (Lace.positive_fourier h hs l))
    have hs' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu' (sq_nonneg (stepSymbol S l)))
      (mul_pos hg (hr.2.2.1.trans_le (comparison_le h hn hr))).le
    exact hb'.trans (hs'.trans_eq (by ring))
  · apply integrable_continuous
    unfold drop product
    fun_prop

theorem inside_integral (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hi : Inside S p)
    (k : Frequency d) (hk : k ∈ torusBox d) (hk0 : k ≠ 0) (hc : Common S) :
    (∫ l, stepSymbol S l ^ 2 * (fourier (tau S p) l).re * drop (product S p) k l
      ∂torusMeasure d) ≤ Cost.l * Cost.g * (5*Cost.e₃*(1-stepSymbol S k)) := by
  refine (le_abs_self _).trans ?_
  simp_rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs]
  exact inside_absolute hd h hu hs hb hi k hk hk0 hc

theorem line_eq (h : Admissible S) (p : unitInterval) (x : Site d) :
    smeared S p x = ENNReal.ofReal (line S p x) := by
  rw [smeared,line,ENNReal.ofReal_mul (show 0 ≤ z S p from mul_nonneg (Nat.cast_nonneg _) p.property.1),
    conv,Lace.average_sum h.finite,tsum_eq_sum (s := h.finite.toFinset),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg
      (fun y _ => show 0 ≤ tau S p (x-y) from measureReal_nonneg)]
  · congr 1
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [positiveStep,stepKernel,Set.indicator_of_mem (h.finite.mem_toFinset.mp hy)]
    rfl
  · intro y hy
    simp [positiveStep,stepKernel,show y ∉ S from fun hy' => hy (h.finite.mem_toFinset.mpr hy')]

theorem inside_loss (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hi : Inside S p) (hc : Common S) :
    TwoStepLoss S p := by
  intro k hk s
  by_cases hk0 : k = 0
  · simp [hk0,weight,Symbol.phase]
  have hz : 0 ≤ z S p := mul_nonneg (Nat.cast_nonneg _) p.property.1
  have ht := represented h hs (fun x => measureReal_nonneg)
    (v := fun l => (fourier (tau S p) l).re) (fun l => (Inversion.real_tau h p l).symm)
  have hh := pairing (line_sum h hs) (line_pos h p) (line_symbol h hs) ht k s
  have he (x) : pairLine S p x = ENNReal.ofReal (z S p ^ 2) *
      conv (positiveStep S) (conv (positiveStep S) (positiveTau S p)) x := by
    unfold pairLine smeared
    rw [conv_comm,conv_scale,conv_comm _ (positiveStep S),
      ENNReal.ofReal_pow hz,sq,mul_assoc]
  simp only [he,line_eq h,mul_assoc,← mul_sum]
  simp only [mul_assoc] at hh
  apply le_trans (mul_le_mul_right hh _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  have hi' := inside_integral hd h hu hs hb hi k hk hk0 hc
  simp only [mul_assoc] at hi'
  have ht' := (Symbol.gap_pos h.finite hu hk hk0).le
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left hi' (sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hi.1 2)
    (by unfold Cost.l Cost.g Cost.e₃; positivity))
  unfold Cost.k
  exact le_of_eq (by ring)

end C710.HKS.Double
