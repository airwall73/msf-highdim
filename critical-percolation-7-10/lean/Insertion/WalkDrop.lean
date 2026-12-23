module

public import Insertion.InsideLoss

@[expose] public section


/-! S12 and S14 at z = 1 (lines 450–456, 491–501).
A supporting line to each lazy walk polynomial controls its
one-sided angular difference with no percolation bootstrap. -/
noncomputable section
namespace C710.HKS.Double
open MeasureTheory Finset Filter Torus Numeric Criterion Symbol

variable {d : ℕ} {S : Set (Site d)}

theorem poly_mono (h : Admissible S) (hn : S.Nonempty)
    {a b : Frequency d} (ha : 0 < 1-stepSymbol S a)
    (hle : stepSymbol S a ≤ stepSymbol S b) (n : ℕ) :
    approx S n a ≤ approx S n b := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    have hy := (approach h hn a ha).1 n
    have ht := (abs_le.mp (step_abs_le h.finite hn b)).1
    rw [approx,approx]
    linarith [mul_le_mul_of_nonneg_right hle hy,
      mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1+stepSymbol S b)]

theorem support (h : Admissible S) (hn : S.Nonempty)
    (l : Frequency d) (hl : 0 < 1-stepSymbol S l) (n : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ green S l ^ 2 ∧ ∀ a, 0 < 1-stepSymbol S a →
      approx S n l - approx S n a ≤ r * (stepSymbol S l - stepSymbol S a) := by
  induction n with
  | zero => exact ⟨0,le_rfl,sq_nonneg _,by simp [approx]⟩
  | succ n ih =>
    obtain ⟨r,hr,hu,hh⟩ := ih
    obtain ⟨hp,hm,ht⟩ := approach h hn l hl
    have hb := hm.ge_of_tendsto ht n
    have ha : 0 ≤ 1+stepSymbol S l := by linarith [(abs_le.mp (step_abs_le h.finite hn l)).1]
    refine ⟨((1+stepSymbol S l)*r + approx S n l)/2,
      div_nonneg (add_nonneg (mul_nonneg ha hr) (hp n)) (by norm_num),?_,?_⟩
    · have he : (1-stepSymbol S l) * green S l = 1 := mul_inv_cancel₀ hl.ne'
      linarith [mul_le_mul_of_nonneg_left hu ha,congrArg (fun x => x * green S l) he]
    intro a hx
    have he : 0 ≤ (stepSymbol S l-stepSymbol S a)*(approx S n l-approx S n a) := by
      rcases le_total (stepSymbol S a) (stepSymbol S l) with hg|hg
      · exact mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr (poly_mono h hn hx hg n))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hg)
        (sub_nonpos.mpr (poly_mono h hn hl hg n))
    rw [approx,approx]
    linarith [mul_le_mul_of_nonneg_left (hh a hx) ha]

theorem step_drop (h : Admissible S) (hn : S.Nonempty) (k l : Frequency d) :
    drop (stepSymbol S) k l ≤ 1-stepSymbol S k := by
  have hs : Summable (stepKernel S) := by
    apply summable_of_ne_finset_zero (s := h.finite.toFinset)
    intro x hx
    simp [stepKernel,show x ∉ S from fun hy => hx (h.finite.mem_toFinset.mpr hy)]
  have ht (x) : 0 ≤ stepKernel S x := by by_cases hx : x ∈ S <;> simp [stepKernel,hx]
  have hh := ((cosine_sum hs l).sub
    (((cosine_sum hs (l+k)).add (cosine_sum hs (l-k))).div_const 2))
  have he := (Angular.loss_sum hs k).summable.hasSum
  rw [cosine_loss h.finite hn k] at he
  refine hasSum_le (fun x => ?_) hh he
  rw [show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
    show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib],
    Real.cos_add,Real.cos_sub]
  linarith [mul_le_of_le_one_right (mul_nonneg (ht x)
    (sub_nonneg.mpr (Real.cos_le_one (phase k x)))) (Real.cos_le_one (phase l x))]

theorem walk_drop_ae (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (n : ℕ) (k : Frequency d) :
    ∀ᵐ l ∂torusMeasure d, stepSymbol S l ^ 2 * approx S n l * drop (approx S n) k l ≤
      stepSymbol S l ^ 2 * ((1-stepSymbol S l)⁻¹)^3 * (1-stepSymbol S k) := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hg : 0 ≤ 1-stepSymbol S k := sub_nonneg.mpr (abs_le.mp (step_abs_le h.finite hn k)).2
  filter_upwards [regular_shift hd h hu 0,regular_shift hd h hu k,regular_shift hd h hu (-k)]
    with l hl ha hb
  rw [add_zero] at hl
  rw [← sub_eq_add_neg] at hb
  obtain ⟨r,hr,hr',ht⟩ := support h hn l hl n
  obtain ⟨hp,hm,hlim⟩ := approach h hn l hl
  have hx : drop (approx S n) k l ≤ green S l ^ 2 * (1-stepSymbol S k) := by
    have hy := mul_le_mul_of_nonneg_left (step_drop h hn k l) hr
    unfold drop at *
    linarith [ht _ ha,ht _ hb,mul_le_mul_of_nonneg_right hr' hg]
  have h1 := mul_le_mul_of_nonneg_left hx (mul_nonneg (sq_nonneg (stepSymbol S l)) (hp n))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm.ge_of_tendsto hlim n) (sq_nonneg (stepSymbol S l)))
    (mul_nonneg (sq_nonneg (green S l)) hg)
  exact h1.trans (h2.trans_eq (by unfold green; ring))

theorem walk_drop (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (n : ℕ) (k : Frequency d) :
    (∫ l, stepSymbol S l ^ 2 * approx S n l * drop (approx S n) k l ∂torusMeasure d) ≤
      walkIntegral S 3 * (1-stepSymbol S k) := by
  have hc : Continuous (approx S n) := by
    simpa using (Below.one.walk h 0 n).right
  have hs := step_continuous h.finite
  unfold walkIntegral
  rw [← integral_mul_const]
  refine integral_mono_ae (integrable_continuous ?_)
    ((walk_integrable h.finite hu (h := 3) (by omega)).mul_const _) (walk_drop_ae hd h hu n k)
  unfold drop
  fun_prop

end C710.HKS.Double
