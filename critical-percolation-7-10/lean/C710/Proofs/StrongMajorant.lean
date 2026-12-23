module

public import C710.Proofs.DerivativeBound
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section


/-! Extracting simultaneous pointwise convergence with a common
integrable bound on the high powers. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}

def speed (n : ℕ) := ENNReal.ofReal ((1/2:ℝ)^n)

/-- D12, lines 399–401. Geometrically small L^q errors have a
pointwise summable majorant in L^q. -/
theorem majorant {q : ℝ} (hq : 2 < q) {v : ℕ → Frequency d → ℂ} {u : Frequency d → ℂ}
    (hv : ∀ n, MemLp (v n) (ENNReal.ofReal q) (torusMeasure d))
    (hu : MemLp u (ENNReal.ofReal q) (torusMeasure d))
    (h : ∀ n, eLpNorm (v n - u) (ENNReal.ofReal q) (torusMeasure d) ≤ speed n) :
    ∃ W : Frequency d → ℝ, (∀ k, 0 ≤ W k) ∧ Integrable W (torusMeasure d) ∧
      ∀ᵐ k ∂torusMeasure d, Tendsto (fun n => v n k) atTop (𝓝 (u k)) ∧
        ∀ n, ‖v n k‖ ^ q ≤ W k := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let E n := (hv n).sub hu
  let a (n) : Lp ℝ p (torusMeasure d) := (E n).norm.toLp _
  have hsum : ∑' n, ‖a n‖ₑ ≠ ∞ := by
    have hs : ∑' n, speed n ≠ ∞ := by
      unfold speed
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    apply ne_top_of_le_ne_top hs
    apply ENNReal.tsum_le_tsum
    intro n
    unfold a
    rw [Lp.enorm_toLp,eLpNorm_norm _ (E n).aestronglyMeasurable]
    exact h n
  let b := ∑' n, a n
  let w := fun k => ‖u k‖ + b k
  have hw : MemLp w p (torusMeasure d) := hu.norm.add (Lp.memLp b)
  have hq' : 0 < q := by linarith
  have hi := hw.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq').ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq'.le] at hi
  refine ⟨fun k => ‖w k‖ ^ q,fun _ => by positivity,hi,?_⟩
  have hae : ∀ᵐ k ∂torusMeasure d, ∀ n, a n k = ‖v n k - u k‖ :=
    ae_all_iff.2 fun n => (E n).norm.coeFn_toLp
  filter_upwards [Lp.hasSum_coeFn_tsum hsum,hae] with k hk hke
  simp_rw [hke] at hk
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hk.summable.tendsto_atTop_zero,?_⟩
  intro n
  have hh := hk.summable.le_tsum n (fun _ _ => norm_nonneg _)
  rw [hk.tsum_eq] at hh
  apply Real.rpow_le_rpow (norm_nonneg _) _ hq'.le
  rw [Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  exact (norm_le_norm_sub_add (v n k) (u k)).trans
    ((add_le_add_left hh _).trans (le_of_eq (add_comm ..)))

end C710.Deconvolution.Endpt
