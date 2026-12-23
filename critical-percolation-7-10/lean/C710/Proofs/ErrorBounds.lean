module

public import C710.Proofs.InnerError
public import C710.Proofs.QuotientTail

@[expose] public section


/-! Bounds on the two terms of the cutoff error in §2.4. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

open Criterion
variable {T N F : Site d → ℝ} {c : ℝ}

/-- D03, lines 341–346. The estimates work for measurable weights,
including both sharp indicators. Endpoints may be included on either side. -/
structure ErrorWeight (d : ℕ) where
  χ : ℝ → Frequency d → ℝ
  meas : ∀ L, Measurable (χ L)
  bound : ∀ L ≥ 1, ∀ k ∈ torusBox d, |χ L k| ≤ 1
  inner : ∀ L ≥ 1, ∀ k ∈ torusBox d, frequencyNorm k < 1/L → χ L k = 0
  outer : ∀ L ≥ 1, ∀ k ∈ torusBox d, 2/L < frequencyNorm k → χ L k = 1

/-- D03, lines 341–346. Any continuous cutoff meets these conditions. -/
def window (b : Cutoff d) : TailError.ErrorWeight d :=
  ⟨b.χ,fun L => (b.cont L).measurable,b.bound,
    fun L hL k hk hr => b.inner L hL k hk hr.le,
    fun L hL k hk hr => b.outer L hL k hk hr.le⟩

def inside (N F : Site d → ℝ) (b : ErrorWeight d) (L : ℝ) (k : Frequency d) :=
  (1 - (b.χ L k : ℂ)) * Deconvolution.ratio N F k

def beyond (N F : Site d → ℝ) (b : ErrorWeight d) (L : ℝ) (k : Frequency d) :=
  (b.χ L k : ℂ) * (Deconvolution.ratio N F k - truncated N L k / truncated F L k)

/-- D03, lines 342–346. Split the weighted moment into its two summands. -/
theorem masses (h : Data T N F c s) : Summable N ∧ Moment F (9/4) 1 := by
  refine ⟨finite_mass (moment_one.mpr (h.mass.of_nonneg_of_le
    (fun _ => mul_nonneg (weight_nonneg _ _) (abs_nonneg _)) ?_)),
    moment_one.mpr (h.mass.of_nonneg_of_le
      (fun _ => mul_nonneg (weight_nonneg _ _) (abs_nonneg _)) ?_)⟩
  · exact fun x => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (weight_nonneg _ _)
  exact fun x => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
    (weight_nonneg _ _)

/-- D03, lines 341–346. The two pieces have respectively a scaled
inner majorant and a fourth-order weight on the two exterior tails. -/
theorem error_bounds (h : Data T N F c s) (b : ErrorWeight d) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ k ∈ torusBox d, k ≠ 0 →
        ‖inside N F b L k‖ ≤ A * inner L k ∧
        (1/L ≤ frequencyNorm k → ‖beyond N F b L k‖ ≤
          B * (‖fourier N k - truncated N L k‖ * (‖k‖^4)⁻¹) +
          C * (‖fourier F k - truncated F L k‖ * (‖k‖^4)⁻¹)) := by
  obtain ⟨hn,hf⟩ := masses h
  obtain ⟨a,ha,hg⟩ := h.ir.2.1
  let M := ∑' y, |N y|
  have hm : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
  let U := M * a⁻¹
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨8*U,16*(a/2)⁻¹,U*(a/2)⁻¹,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,truncated_gap hf ha (fun k hk => (hg k hk).2)]
    with L hL hgap k hk hk'
  obtain ⟨hne,hinv⟩ := inverse_bound ha hk' (hg k hk).2
  have hb : ‖fourier N k / fourier F k‖ ≤ U * (‖k‖^2)⁻¹ := by
    rw [div_eq_mul_inv,norm_mul,show U = M*a⁻¹ from rfl,mul_assoc]
    exact mul_le_mul (Lace.multiplier_le hn k) hinv (norm_nonneg _) hm
  have hχ : ‖(b.χ L k : ℂ)‖ ≤ 1 := by simpa using b.bound L hL k hk
  constructor
  · by_cases hr : frequencyNorm k ≤ 2/L
    · have hχ' : ‖1-(b.χ L k : ℂ)‖ ≤ 2 := by
        apply (norm_sub_le _ _).trans
        rw [norm_one]
        linarith
      rw [inside,norm_mul]
      apply (mul_le_mul hχ' hb (norm_nonneg _) (by norm_num)).trans
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (inner_le hL hk' hr) hu) (by norm_num : (0:ℝ) ≤ 2)).trans
      exact le_of_eq (by ring)
    rw [inside,b.outer L hL k hk (not_le.mp hr),Complex.ofReal_one,sub_self,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (inner_pos _ _)
  intro hr
  obtain ⟨hz,hz'⟩ := inverse_bound (half_pos ha) hk' (hgap k hk hr)
  have h4 : ‖k‖ ≤ 4 := le_trans ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
    fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hk.1 i,hk.2 i⟩) Real.pi_lt_four.le
  rw [beyond,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
    (perturb (norm_pos_iff.mpr hk') h4 hne hz hb hz')

end C710.TailError
