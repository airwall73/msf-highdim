module

public import Insertion.WalkAngle

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. A uniform second-difference estimate for the lazy polynomials. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}

theorem green_id {a : Frequency d} (ha : 0 < 1-stepSymbol S a) :
    (1-stepSymbol S a)*green S a = 1 := mul_inv_cancel₀ ha.ne'

theorem lazy_lip (h : Admissible S) (hn : S.Nonempty)
    (a b : Frequency d) (ha : 0 < 1-stepSymbol S a) (hb : 0 < 1-stepSymbol S b) (n : ℕ) :
    |approx S n a - approx S n b| ≤
      |stepSymbol S a-stepSymbol S b| * green S b*green S a := by
  have ga : 0 ≤ green S a := inv_nonneg.mpr ha.le
  have gb : 0 ≤ green S b := inv_nonneg.mpr hb.le
  induction n with
  | zero => simp only [approx,sub_zero,abs_zero]; positivity
  | succ n ih =>
    have he : approx S (n+1) a-approx S (n+1) b =
        ((1+stepSymbol S a)*(approx S n a-approx S n b) +
          (stepSymbol S a-stepSymbol S b)*approx S n b)/2 := by
      rw [approx,approx]; ring
    have hp : 0 ≤ 1+stepSymbol S a := by linarith [(abs_le.mp (Symbol.step_abs_le h.finite hn a)).1]
    obtain ⟨h0,hm,ht⟩ := approach h hn b hb
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (h0 n)]
    apply (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ih hp)
      (mul_le_mul_of_nonneg_left (hm.ge_of_tendsto ht n) (abs_nonneg _))) (by norm_num)).trans
    linarith only [congrArg (fun t => |stepSymbol S a-stepSymbol S b| * green S b*t) (green_id ha)]

theorem lazy_term (h : Admissible S) (hn : S.Nonempty)
    (a b : Frequency d) (ha : 0 < 1-stepSymbol S a) (hb : 0 < 1-stepSymbol S b) (n : ℕ)
    (hg : 0 < 1-stepSymbol S (a-b)) :
    |(stepSymbol S a-stepSymbol S b)*(approx S n a-approx S n b)| ≤
    2*(1-stepSymbol S (a-b))*(green S a+green S b) := by
  have ga : 0 ≤ green S a := inv_nonneg.mpr ha.le
  have gb : 0 ≤ green S b := inv_nonneg.mpr hb.le
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (lazy_lip h hn a b ha hb n) (abs_nonneg _)).trans
  rw [← mul_assoc,← mul_assoc,← sq,sq_abs]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (symbol_sq h hn a b hg) gb) ga).trans
  linarith only [congrArg (fun t => (1-stepSymbol S (a-b))*green S b*t) (green_id ha),
    congrArg (fun t => (1-stepSymbol S (a-b))*green S a*t) (green_id hb)]

set_option maxHeartbeats 700000 in
theorem lazy_bound (h : Admissible S) (hn : S.Nonempty) (l : Frequency d)
    (hr : regular S k l) (n : ℕ) :
    |drop (approx S n) k l| ≤ (1-stepSymbol S k)*
      (3*green S l+green S (l+k)+green S (l-k))*green S l := by
  obtain ⟨_,_,hg,hl,ha,hb⟩ := hr
  have g0 : 0 ≤ green S l := inv_nonneg.mpr hl.le
  have ga : 0 ≤ green S (l+k) := inv_nonneg.mpr ha.le
  have gb : 0 ≤ green S (l-k) := inv_nonneg.mpr hb.le
  induction n with
  | zero => simp only [drop,approx,add_zero,zero_div,sub_zero,abs_zero]; positivity
  | succ n ih =>
    have hp : 0 ≤ 1+stepSymbol S l := by linarith [(abs_le.mp (Symbol.step_abs_le h.finite hn l)).1]
    obtain ⟨h0,hm,ht⟩ := approach h hn l hl
    have ha' := lazy_term h hn (l+k) l ha hl n (by simpa using hg)
    have hb' := lazy_term h hn l (l-k) hl hb n (by simpa using hg)
    rw [add_sub_cancel_left] at ha'
    rw [sub_sub_cancel] at hb'
    have he := mul_le_mul_of_nonneg_left ih hp
    have hj := mul_le_mul (symbol_drop h hn k l) (hm.ge_of_tendsto ht n) (h0 n) hg.le
    rw [← abs_of_nonneg hp,← abs_mul,abs_of_nonneg hp] at he
    rw [← abs_of_nonneg (h0 n),← abs_mul] at hj
    have eq := congrArg (fun t => (1-stepSymbol S k)*
      (3*green S l+green S (l+k)+green S (l-k))*t) (green_id hl)
    rw [abs_le] at he hj ha' hb' ⊢
    simp only [drop,approx] at he hj ⊢
    constructor <;> linarith only [he.1,he.2,hj.1,hj.2,ha'.1,ha'.2,hb'.1,hb'.2,eq]

end C710.HKS.Gap
