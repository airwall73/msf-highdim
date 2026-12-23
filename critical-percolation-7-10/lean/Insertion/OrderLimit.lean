module

public import Insertion.CoefficientSeries

@[expose] public section


/-! INIT, N29 and P04 (lines 576, 749–755, 784–795, 1577–1592).
A test on positive finite subsums controls the whole spatial coefficient,
uniformly in frequency. The remainder estimate is needed only for the
truncated identity. -/
noncomputable section
namespace C710.NoBLE

open Finset Filter Topology Orbit Lace Criterion Spectral Continuation

abbrev Orders := ℕ → Point → ℝ

def total (u : Orders) (x : Point) := ∑' i, u i x

structure Absolute (u : Orders) (B : ℝ) : Prop where
  symmetry : ∀ n, Isotropic (u n)
  test : ∀ t : Finset (ℕ × Point), ∑ a ∈ t, bracket a.2^2 * |u a.1 a.2| ≤ B

variable {u v : Orders} {B : ℝ} {p : unitInterval}

theorem Absolute.sum (h : Absolute u B) : Summable (fun a : ℕ × Point => u a.1 a.2) := by
  apply Summable.of_abs
  refine summable_of_sum_le (c := B) (fun _ => abs_nonneg _) fun t => ?_
  apply le_trans _ (h.test t)
  apply sum_le_sum
  intro a _
  have he : 1 ≤ bracket a.2 := le_add_of_nonneg_right (norm_nonneg _)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ he)

theorem Absolute.control (h : Absolute u B) : Controlled (total u) B := by
  let w := fun a : ℕ × Point => bracket a.2^2 * |u a.1 a.2|
  have hs : Summable w := summable_of_sum_le
    (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) h.test
  have ht : ∑' a, w a ≤ B := hs.tsum_le_of_sum_le h.test
  have hu : (∑' x, ∑' n, w (n,x)) ≤ B := by
    change (∑' x : Point, ∑' n : ℕ, w (x,n).swap) ≤ B
    rw [← hs.prod_symm.tsum_prod]
    exact (Equiv.tsum_eq (Equiv.prodComm Point ℕ) w).trans_le ht
  have hle (x) : bracket x^2 * |total u x| ≤ ∑' n, w (n,x) := by
    simp only [w,tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa [Real.norm_eq_abs,total] using norm_tsum_le_tsum_norm (h.sum.prod_symm.prod_factor x).norm
  have hf : Finite (total u) := hs.prod_symm.prod.of_nonneg_of_le
    (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) hle
  exact ⟨hf,fun x => tsum_congr (fun i => (h.symmetry i).even x),
    (Summable.tsum_le_tsum hle hf hs.prod_symm.prod).trans hu⟩

theorem Absolute.modes (h : Absolute u B) (k : Frequency 10) :
    HasSum (fun n => fourier (u n) k) (fourier (total u) k) := by
  let g := fun n x => (u n x : ℂ) * character k x
  have hg : Summable (Function.uncurry g) := by
    refine Summable.of_norm_bounded h.sum.norm fun a => ?_
    simp [Function.uncurry,g,character,Complex.norm_exp]
  have he (x : Point) : ∑' n, g n x = (total u x : ℂ)*character k x := by
    rw [show (∑' n, g n x) = (∑' n, (u n x : ℂ))*character k x from tsum_mul_right]
    rw [total,Complex.ofReal_tsum]
  have ht : fourier (total u) k = ∑' n, fourier (u n) k := by
    unfold fourier
    simp_rw [← he]
    exact hg.tsum_comm
  rw [ht]
  exact hg.prod.hasSum

/-- N29, lines 749–750, 793–795 and 1577. A residual bound on
the finite expansion with the absolute tail prices. -/
def Residual (p : unitInterval) (u v : Orders) : Prop :=
  ∀ k, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ n, ‖fourier (tau nnSteps p) k * (∑ i ∈ range n, fourier (v i) k) -
      ∑ i ∈ range n, fourier (u i) k‖ ≤ e n

theorem Residual.limit (h : Residual p u v) (hu : Absolute u B) (hv : Absolute v B)
    (k : Frequency 10) : fourier (tau nnSteps p) k * fourier (total v) k = fourier (total u) k := by
  obtain ⟨e,he,hh⟩ := h k
  have ht := (((hv.modes k).tendsto_sum_nat.const_mul (fourier (tau nnSteps p) k)).sub
    (hu.modes k).tendsto_sum_nat).norm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto ht he (Eventually.of_forall hh)))

end C710.NoBLE
