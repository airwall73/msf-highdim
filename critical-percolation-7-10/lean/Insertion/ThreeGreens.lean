module

public import Insertion.ShiftPrice

@[expose] public section


/-! S12, S14, lines 454–456, 491–498. Three independently shifted
Green factors with two unshifted steps cost at most e₃. -/
noncomputable section
namespace C710.HKS.Double
open MeasureTheory Filter Topology Torus Numeric Deconvolution.Wrap
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)}

theorem regular_shift (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (a : Frequency d) : ∀ᵐ l ∂torusMeasure d, 0 < 1-stepSymbol S (l+a) := by
  filter_upwards [ae_all_iff.mpr (fun x : Site d => Tails.ae_shift hd (a - shift x))] with l hl
  let x := offset (l+a)
  have ht := Symbol.gap_pos h.finite hu (representative (l+a))
    (by rw [add_sub_assoc]; exact hl x)
  have hh := Angular.periodic (stepKernel S) (l+a-shift x) x
  rw [sub_add_cancel] at hh
  unfold stepSymbol
  rw [hh]
  exact ht

theorem approach (h : Admissible S) (hn : S.Nonempty) (l : Frequency d)
    (hl : 0 < 1-stepSymbol S l) :
    (∀ n, 0 ≤ approx S n l) ∧ Monotone (fun n => approx S n l) ∧
    Tendsto (fun n => approx S n l) atTop (𝓝 (green S l)) := by
  let r := (1 + stepSymbol S l)/2
  have hr : 0 ≤ r := by unfold r; linarith [(abs_le.mp (Symbol.step_abs_le h.finite hn l)).1]
  have ht : r < 1 := by unfold r; linarith
  have he (n) : approx S n l = (1-r^n)*green S l := by
    induction n with
    | zero => simp [approx]
    | succ n ih =>
      rw [approx,ih,pow_succ]
      unfold r green
      field_simp
      ring
  have hg : 0 < green S l := inv_pos.mpr hl
  refine ⟨fun n => ?_,fun n m hnm => ?_,?_⟩
  · rw [he]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr ht.le)) hg.le
  · simp only [he]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_of_le_one hr ht.le hnm) _) hg.le
  · simp_rw [he]
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr ht)).mul_const (green S l)

theorem price_limit {f : ℕ → Frequency d → ℝ} {F : Frequency d → ℝ} {B : ℝ}
    (hc : ∀ n, Continuous (f n)) (hm : AEStronglyMeasurable F (torusMeasure d))
    (hb : ∀ n, (∫ l, f n l ∂torusMeasure d) ≤ B)
    (hp : ∀ᵐ l ∂torusMeasure d, (∀ n, 0 ≤ f n l) ∧ Monotone (fun n => f n l) ∧
      Tendsto (fun n => f n l) atTop (𝓝 (F l))) :
    Integrable F (torusMeasure d) ∧ (∫ l, F l ∂torusMeasure d) ≤ B := by
  have hn : 0 ≤ᵐ[torusMeasure d] F := hp.mono fun l hl =>
    ge_of_tendsto hl.2.2 (Eventually.of_forall hl.1)
  have ht := lintegral_tendsto_of_tendsto_of_monotone
    (f := fun n l => ENNReal.ofReal (f n l)) (F := fun l => ENNReal.ofReal (F l))
    (fun n => (hc n).aemeasurable.ennreal_ofReal)
    (hp.mono fun l hl => ENNReal.ofReal_mono.comp hl.2.1)
    (hp.mono fun l hl => ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl.2.2)
  have hi : (∫⁻ l, ENNReal.ofReal (F l) ∂torusMeasure d) ≤ ENNReal.ofReal B := by
    apply le_of_tendsto' ht
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_continuous (hc n))
      (hp.mono fun l hl => hl.1 n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hF : Integrable F (torusMeasure d) := by
    refine ⟨hm,?_⟩
    unfold HasFiniteIntegral
    refine lt_of_eq_of_lt ?_ (hi.trans_lt ENNReal.ofReal_lt_top)
    apply lintegral_congr_ae
    filter_upwards [hn] with l hl
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hl]
  exact ⟨hF,le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
    (fun n => integrable_continuous (hc n)) hF (hp.mono fun _ hl => hl.2.1)
    (hp.mono fun _ hl => hl.2.2)) hb⟩

def triple (S : Set (Site d)) (a b c l : Frequency d) : ℝ :=
  green S (l+c) * (green S (l+b) * (green S (l+a) * (stepSymbol S l)^2))

theorem triple_le (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (a b c : Frequency d) :
    Integrable (triple S a b c) (torusMeasure d) ∧
      (∫ l, triple S a b c l ∂torusMeasure d) ≤ walkIntegral S 3 := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have h2 : Below (fun l => stepSymbol S l ^ 2) (fun l => stepSymbol S l ^ 2) := by
    simpa only [add_zero,mul_one,sq] using ((Below.one.step h 0).step h 0)
  have H (n : ℕ) := (((h2.walk h a n).walk h b n).walk h c n)
  apply price_limit (fun n => (H n).left)
  · have hc := (step_continuous h.finite).measurable
    unfold triple green
    apply Measurable.aestronglyMeasurable
    fun_prop
  · intro n
    apply (H n).average.trans
    apply integral_mono_ae (integrable_continuous (H n).right)
      (walk_integrable h.finite hu (h := 3) (by omega))
    filter_upwards [regular_shift hd h hu 0] with l hl
    rw [add_zero] at hl
    obtain ⟨hp,hm,ht⟩ := approach h hn l hl
    have hs := hm.ge_of_tendsto ht n
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp n) hs 3) (sq_nonneg (stepSymbol S l))
    simp only [green] at hh
    exact le_trans (le_of_eq (by ring)) (hh.trans_eq (by ring))
  filter_upwards [regular_shift hd h hu a,regular_shift hd h hu b,regular_shift hd h hu c]
    with l ha hb hc
  obtain ⟨pa,ma,ta⟩ := approach h hn _ ha
  obtain ⟨pb,mb,tb⟩ := approach h hn _ hb
  obtain ⟨pc,mc,tc⟩ := approach h hn _ hc
  refine ⟨fun n => mul_nonneg (pc n) (mul_nonneg (pb n) (mul_nonneg (pa n) (sq_nonneg _))),
    fun i j hij => ?_,tc.mul (tb.mul (ta.mul_const _))⟩
  exact mul_le_mul (mc hij) (mul_le_mul (mb hij)
    (mul_le_mul_of_nonneg_right (ma hij) (sq_nonneg _))
    (mul_nonneg (pa i) (sq_nonneg _)) (pb j))
    (mul_nonneg (pb i) (mul_nonneg (pa i) (sq_nonneg _))) (pc j)

end C710.HKS.Double
