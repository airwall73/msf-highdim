module

public import Insertion.LoopYoung

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Rational bounds for the two quadratic sums. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}


theorem energy_le (hd : 7 ≤ d) (hf : Summable f) (hp : ∀ i, 0 ≤ f i)
    (hr : Represents T v) (a : Site d) {L H : ℝ} (hL : Control v L)
    (hM : ShiftControl f) (hh : 0 ≤ H) (hl : L^2*linePrice^2 ≤ H^3) :
    energy (fun i => ENNReal.ofReal (f i)) T a ≤ ENNReal.ofReal H := by
  apply (mode_bound hf hp hr a).trans
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨A,ha,pa,ia,ua⟩ := hL.cert
  obtain ⟨B,hb,pb,eb,ib,ub⟩ := hM.cert
  have hc := hr.continuous
  have hm := continuous_fourier hf
  let Y := fun p : Frequency d × Frequency d => (A p.1*A p.2+A p.1*B (p.2-p.1)+A p.2*B (p.2-p.1))/3
  apply le_trans (b := ∫ p, H*Y p ∂pairμ d)
  · apply integral_mono (pair_integrable hd (by unfold moment; fun_prop))
      (pair_integrable hd (by unfold Y; fun_prop))
    exact fun p => young_point (pa _) (pa _) (pb _) (ua _) (ua _) (ub _)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hh hl
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hh (triple_average hd ha pa ia hb eb ib)

theorem control_of_sqrt {L N : ℝ} (hv : Continuous v) (hn : 0 < N)
    (hl : N^2 ≤ L)
    (hp : (∫ p, Real.sqrt (‖v p‖^3) ∂torusMeasure d) ≤ N) :
    Control v L := by
  refine ⟨fun p => Real.sqrt (‖v p‖^3)/N,by fun_prop,fun _ => by positivity,?_,fun p => ?_⟩
  · rw [integral_div,div_le_iff₀ hn,one_mul]; exact hp
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  rw [div_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by field_simp)

def pairPrice := cost (18/10^5)
def markPrice (G : ℝ≥0∞) := cost (58/10)*G^2

theorem return_energy (hd : 7 ≤ d) (hf : Summable f) (hp : ∀ i, 0 ≤ f i)
    (hr : Represents T v) (hL : Control v ((21/1000)^2))
    (hM : ShiftControl f) (a : Site d) :
    energy (fun i => ENNReal.ofReal (f i)) T a ≤ pairPrice :=
  energy_le hd hf hp hr a hL hM (by norm_num : (0:ℝ) ≤ 18/10^5) (by norm_num [linePrice])

theorem mark_energy (hd : 7 ≤ d) (hf : Summable f) (hp : ∀ i, 0 ≤ f i)
    (hr : Represents T v) {g : ℝ} (hg : 0 ≤ g)
    (hL : Control v (2601*g^3)) (hM : ShiftControl f) :
    energy (fun i => ENNReal.ofReal (f i)) T 0 ≤ markPrice (ENNReal.ofReal g) := by
  unfold markPrice cost
  rw [← ENNReal.ofReal_pow hg,← ENNReal.ofReal_mul (by norm_num)]
  apply energy_le hd hf hp hr 0 hL hM (by positivity)
  unfold linePrice
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  norm_num
  nlinarith [pow_nonneg hg 6]

end C710.HKS.Gap
