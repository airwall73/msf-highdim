module

public import Insertion.LoopEnergy

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Shifted cubic Green integrals with zero or two step factors. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}

open Filter Topology
theorem cube_limit {f : ℕ → Frequency d → ℝ} {F : Frequency d → ℝ} {B : ℝ}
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


def pure (S : Set (Site d)) (a l : Frequency d) := green S (l+a)^3
def charged (S : Set (Site d)) (a l : Frequency d) := stepSymbol S (l+a)^2 * pure S a l

theorem cube_price (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (a : Frequency d) {W Z : Frequency d → ℝ} (hw : Below W Z)
    (hp : ∀ p, 0 ≤ W p) (hz : ∀ p, 0 ≤ Z p)
    (hi : Integrable (fun l => Z l * green S l ^ 3) (torusMeasure d)) :
    Integrable (fun l => W l * pure S a l) (torusMeasure d) ∧
    (∫ l, W l * pure S a l ∂torusMeasure d) ≤ ∫ l, Z l * green S l ^ 3 ∂torusMeasure d := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have H (n) : Below (fun l => W l * approx S n (l+a)^3) (fun l => Z l * approx S n l ^ 3) := by
    simpa only [show ∀ x y : ℝ, x*(x*(x*y)) = y*x^3 from fun _ _ => by ring] using
      (((hw.walk h a n).walk h a n).walk h a n)
  apply cube_limit (fun n => (H n).left)
  · have hc := (step_continuous h.finite).measurable
    have hm := hw.left
    unfold pure green
    apply Measurable.aestronglyMeasurable
    fun_prop
  · intro n
    apply (H n).average.trans
    apply integral_mono_ae (integrable_continuous (H n).right) hi
    filter_upwards [regular_shift hd h hu 0] with l hl
    rw [add_zero] at hl
    obtain ⟨hp',hm,ht⟩ := approach h hn l hl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp' n) (hm.ge_of_tendsto ht n) 3) (hz l)
  filter_upwards [regular_shift hd h hu a] with l ha
  obtain ⟨pa,ma,ta⟩ := approach h hn _ ha
  exact ⟨fun n => mul_nonneg (hp l) (pow_nonneg (pa n) _),fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pa i) (ma hij) _) (hp l),(ta.pow 3).const_mul _⟩

theorem pure_price (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (a : Frequency d) :
    Integrable (pure S a) (torusMeasure d) ∧ (∫ l, pure S a l ∂torusMeasure d) ≤ 1013/1000 := by
  have ht := cube_price hd h hu a Below.one (fun _ => zero_le_one) (fun _ => zero_le_one)
    (by simpa only [one_mul,green] using green_integrable h.finite hu (h := 3) (by omega))
  simp only [one_mul,green,walk_cube_integral h.finite h.nonzero hu hd] at ht
  exact ⟨ht.1,by linarith [ht.2,hc.e1,hc.e2,hc.e3]⟩

theorem charged_price (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (a : Frequency d) :
    Integrable (charged S a) (torusMeasure d) ∧ (∫ l, charged S a l ∂torusMeasure d) ≤ 3885/10^6 := by
  have hw : Below (fun l => stepSymbol S (l+a)^2) (fun l => stepSymbol S l ^ 2) := by
    simpa only [mul_one,sq] using ((Below.one.step h a).step h a)
  have ht := cube_price hd h hu a hw (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (walk_integrable h.finite hu (h := 3) (by omega))
  exact ⟨ht.1,ht.2.trans hc.e3⟩

end C710.HKS.Gap
