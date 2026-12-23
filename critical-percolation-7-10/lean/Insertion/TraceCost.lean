module

public import Insertion.Reflection14

@[expose] public section


/-! N18–N21, lines 668–689. Signed transforms controlled by absolute second moments. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Finset Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol

variable {f : Point → ℝ} {B : ℝ}

def lap (f : Point → ℝ) (k : Wave) := ∑ i, raw f i k 2
def weighted (f : Point → ℝ) (x : Point) := euclidean x^2*f x

theorem lap_transform (hf : Spectral.Finite f) (k : Wave) :
    lap f k = -fourier (weighted f) k := by
  have ha := hasSum_sum (s := univ) (fun i _ => (hf.series (by decide : 2 ≤ 2) k i).hasSum)
  rw [lap,fourier,← tsum_neg]
  refine (ha.congr_fun (g := fun x => -((weighted f x:ℂ)*character k x)) (fun x => ?_)).tsum_eq.symm
  simp only [multiplier,mul_pow,Complex.I_sq,weighted,euclidean,
    Real.sq_sqrt (by positivity : 0 ≤ ∑ i, (x i:ℝ)^2),Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_intCast,sum_mul]
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

def TraceCost (f : Point → ℝ) (B : ℝ) :=
  ∀ t : Finset Point, ∑ x ∈ t, |f x| * euclidean x^2 ≤ B

theorem TraceCost.moment (h : TraceCost f B) :
    Summable (fun x => |f x| * euclidean x^2) :=
  summable_of_sum_le (fun _ => by positivity) h

theorem TraceCost.diagonal (h : TraceCost f B) (hf : Spectral.Finite f) (hi : Isotropic f) :
    NoBLE.Negative (fun x => |f x|) B := by
  have hs : Summable fun x => |f x| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x =>
      le_mul_of_one_le_left (abs_nonneg (f x)) (one_le_pow₀
        (show 1 ≤ bracket x from le_add_of_nonneg_right (norm_nonneg _)))) hf
  exact NoBLE.Negative.of_trace (fun _ => abs_nonneg _) hs
    (fun σ ε x => congrArg abs (hi σ ε x)) h.moment (h.moment.tsum_le_of_sum_le h)

theorem TraceCost.lap_le (h : TraceCost f B) (hf : Spectral.Finite f) (k : Wave) :
    ‖lap f k‖ ≤ B := by
  rw [lap_transform hf,norm_neg,fourier]
  have he (x : Point) : ‖(weighted f x:ℂ)*character k x‖ = |f x| *euclidean x^2 := by
    rw [norm_mul,HY.unit_mode,mul_one,Complex.norm_real,Real.norm_eq_abs,
      weighted,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  have hs := h.moment.congr (fun x => (he x).symm)
  apply (norm_tsum_le_tsum_norm hs).trans
  simp only [he]
  exact h.moment.tsum_le_of_sum_le h

abbrev walk := stepKernel nnSteps

theorem walk_nonneg (x : Point) : 0 ≤ walk x := by
  by_cases hx : x ∈ nnSteps
  · simp only [walk,stepKernel,Set.indicator_of_mem hx]; positivity
  simp [walk,stepKernel,hx]

theorem walk_iso : Isotropic walk := by
  intro σ ε x
  by_cases hx : x ∈ nnSteps <;> simp [walk,stepKernel,Set.indicator,nn.invariant σ ε x,hx]

theorem walk_finite : Spectral.Finite walk := by
  apply summable_of_ne_finset_zero (s := nn.finite.toFinset)
  intro x hx
  have h := mt nn.finite.mem_toFinset.mpr hx
  simp [walk,stepKernel,h]

theorem weighted_walk : weighted walk = walk := by
  ext x
  by_cases h : x ∈ nnSteps
  · rw [nnSteps,← Returns.step_image] at h
    obtain ⟨⟨i,b⟩,_,rfl⟩ := h
    have he : euclidean (Returns.step (i,b)) ^ 2 = 1 := by
      cases b <;> simp [euclidean,Returns.step,Pi.single_apply]
    rw [weighted,he,one_mul]
  simp [weighted,walk,stepKernel,h]

theorem walk_cost : TraceCost walk 1 := by
  have ht : HasSum walk 1 := by
    have h : HasSum walk (∑ x ∈ nn.finite.toFinset, walk x) := hasSum_sum_of_ne_finset_zero (s := nn.finite.toFinset) (f := walk)
      (fun x hx => Set.indicator_of_notMem (mt nn.finite.mem_toFinset.mpr hx) _)
    have he : (∑ x ∈ nn.finite.toFinset, walk x) = 1 := by
      rw [sum_congr rfl (fun x hx => show walk x = (C710.degree nnSteps : ℝ)⁻¹ from
        Set.indicator_of_mem (nn.finite.mem_toFinset.mp hx) _),sum_const,nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card _ nn.finite]
      exact mul_inv_cancel₀ (card_pos nn.finite ⟨_,unit_mem 0⟩).ne'
    exact he ▸ h
  intro t
  have he (x) : |walk x| * euclidean x^2 = walk x := by
    rw [abs_of_nonneg (walk_nonneg x),mul_comm]
    exact congrFun weighted_walk x
  simp_rw [he]
  exact (ht.summable.sum_le_tsum t (fun _ _ => walk_nonneg _)).trans_eq ht.tsum_eq

theorem walk_lap (k : Wave) : ‖lap walk k‖ = |stepSymbol nnSteps k| := by
  rw [lap_transform walk_finite,weighted_walk,norm_neg,← Walk.real_step nn,
    Complex.norm_real,Real.norm_eq_abs]

theorem walk_first (k : Wave) (i : Axis) : ‖raw walk i k 1‖ ≤ slope i k := by
  simpa only [one_mul] using gradient walk_finite walk_iso
    (walk_cost.diagonal walk_finite walk_iso) k i

end C710.Continuation.Derivative
