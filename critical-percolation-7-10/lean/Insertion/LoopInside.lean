module

public import Insertion.LoopMark

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Specialization to the ordinary subcritical Fourier transforms. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}


open Deconvolution.Wrap Criterion Bootstrap
variable {p : unitInterval}

theorem real_bound (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hi : Inside S p) (l : Frequency d)
    (hl : 0 < 1-stepSymbol S l) : ‖fourier (tau S p) l‖ ≤ 109/100 * green S l := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have he (f : Site d → ℝ) : fourier f l = fourier f (l-shift (offset l)) := by
    simpa using Angular.periodic f (l-shift (offset l)) (offset l)
  have ht : stepSymbol S l = stepSymbol S (l-shift (offset l)) := congrArg Complex.re (he _)
  rw [he,← real_tau h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Lace.positive_fourier h hs _)]
  have hm := (le_csSup (profile_bdd h hn p) (show Bootstrap.profile S p (l-shift (offset l)) ∈
    Bootstrap.profile S p '' torusBox d from ⟨_,representative l,rfl⟩)).trans hi.2.1
  unfold green
  rw [← div_eq_mul_inv,le_div_iff₀ hl,mul_comm,ht]
  exact hm

theorem line_bound (hp : 1 ≤ z S p) (hi : Inside S p)
    (h : Admissible S) (hs : Summable (tau S p)) (l : Frequency d)
    (hl : 0 < 1-stepSymbol S l) (ht : ‖fourier (tau S p) l‖ ≤ 109/100 * green S l) :
    ‖fourier (line S p) l‖ ≤ 1101/1000 * |stepSymbol S l| * green S l := by
  have hg : 0 ≤ green S l := inv_nonneg.mpr hl.le
  rw [← real_tau h,Complex.norm_real,Real.norm_eq_abs] at ht
  rw [complex_line h hs,Complex.norm_real,Real.norm_eq_abs,product,abs_mul,abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ z S p)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hi.1 (abs_nonneg _)) ht
    (abs_nonneg _) (by positivity)).trans
  linarith only [mul_nonneg (abs_nonneg (stepSymbol S l)) hg]

theorem inside_envelope (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hi : Inside S p)
    (l : Frequency d) (hr : regular S k l) :
    ‖fourier (fun x => line S p x * weight k x) l‖ ≤ envelope S k l := by
  rw [weighted_mode (line_sum h hs) (complex_line h hs),Complex.norm_real,Real.norm_eq_abs]
  apply (angular_drop_abs hd h ⟨_,hu ⟨0,by omega⟩⟩ hs hb hi hr).trans
  unfold Cost.g comparison envelope mix
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hr.2.2.1.le
  linarith only [sq_nonneg (green S l-green S (l+k)),sq_nonneg (green S l-green S (l-k)),
    sq_nonneg (green S (l+k)-green S (l-k))]

theorem single_rep (hf : Summable f) (hp : ∀ i, 0 ≤ f i) :
    Represents (fun i => ENNReal.ofReal (f i)) (fourier f) := by
  simpa only [Spread.conv_atom_right,mul_one] using constant_represents.convolve hf hp

theorem combined_bound {t : Site d → ℝ} (l : Frequency d) (hl : 0 < 1-stepSymbol S l)
    (hm : ‖fourier f l‖ ≤ 1101/1000 * |stepSymbol S l| * green S l)
    (ht : ‖fourier t l‖ ≤ 109/100 * green S l) :
    ‖fourier t l * fourier f l‖ ≤ 121/100 * |stepSymbol S l| * green S l^2 := by
  have hg : 0 ≤ green S l := inv_nonneg.mpr hl.le
  rw [norm_mul]
  apply (mul_le_mul ht hm (norm_nonneg _) (by positivity)).trans
  linarith only [mul_nonneg (abs_nonneg (stepSymbol S l)) (sq_nonneg (green S l))]

abbrev pos (f : Site d → ℝ) : PositiveKernel d := fun i => ENNReal.ofReal (f i)

structure Quadratic (X R B : PositiveKernel d) (G : ℝ≥0∞) : Prop where
  ret : ∀ a, energy X R a ≤ pairPrice
  mark : energy X B 0 ≤ markPrice G

theorem quadratic (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) {t m : Site d → ℝ} {g : ℝ} (hg : 0 ≤ g)
    (hf : Summable f) (fp : ∀ i, 0 ≤ f i)
    (ht : Summable t) (tp : ∀ i, 0 ≤ t i)
    (hm : Summable m) (mp : ∀ i, 0 ≤ m i)
    (hs : ∀ l, 0 < 1-stepSymbol S l →
      ‖fourier f l‖ ≤ 1101/1000 * |stepSymbol S l| * green S l)
    (hb : ∀ l, 0 < 1-stepSymbol S l → ‖fourier t l‖ ≤ 109/100 * green S l)
    (hw : Control (fourier m) (2601*g^3)) :
    Quadratic (pos f) (conv (pos t) (pos f)) (pos m) (ENNReal.ofReal g) := by
  have hx := shift_of_bound hd h hu hc hf hs
  have hr := (single_rep hf fp).convolve ht tp
  exact ⟨return_energy hd hf fp hr (control_return hd h hu hc hr.continuous
    (fun l hl => combined_bound l hl (hs l hl) (hb l hl))) hx,
    mark_energy hd hf fp (single_rep hm mp) hg hw hx⟩

theorem inside_quad (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p)
    (hp : 1 ≤ z S p) (hi : Inside S p) (hk : k ∈ torusBox d) (hk0 : k ≠ 0) :
    Quadratic (smeared S p) (conv (positiveTau S p) (smeared S p))
      (lost k (smeared S p)) (ENNReal.ofReal (1-stepSymbol S k)) := by
  have hm := (Angular.loss_sum (line_sum h hs) k).summable
  have hx : smeared S p = pos (line S p) := funext (line_eq h p)
  have hw : lost k (smeared S p) = pos (fun i => line S p i * weight k i) := by
    funext i
    simp only [lost,pos,line_eq h,ENNReal.ofReal_mul (line_pos h _ _)]
  rw [hw,hx]
  have ht := real_bound hd h hu hs hi
  exact quadratic hd h hu hc (Symbol.gap_pos h.finite hu hk hk0).le
    (line_sum h hs) (line_pos h p) hs (fun _ => measureReal_nonneg)
    hm (fun i => mul_nonneg (line_pos h p i) (weight_nonneg k i))
    (fun l hl => line_bound hp hi h hs l hl (ht l hl)) ht
    (control_mark hd h hu hc (continuous_fourier hm) hk hk0 (inside_envelope hd h hu hs hb hi))

end C710.HKS.Gap
