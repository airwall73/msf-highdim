module

public import C710.Proofs.DifferenceTests
public import C710.Proofs.AnnularEstimate

@[expose] public section


/-! The same representatives supply the punctured tests and the annular bounds. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}
variable {N' F' : Site d → ℝ} {L' : ℕ → ℝ} {W' : Frequency d → ℝ} {b' : ℝ}

theorem coeff_ae {u v : Frequency d → ℂ} (h : u =ᵐ[torusMeasure d] v)
    (φ : Frequency d → ℝ) (x : Site d) :
    inverseCoeff (weight φ u) x = inverseCoeff (weight φ v) x := by
  apply integral_congr_ae
  filter_upwards [h] with k hk
  simp [weight,hk]

/-- D12–D13, lines 395–405. Rebase order zero at the literal
difference without imposing a value on any derivative at the origin. -/
theorem shells (hd : 7 ≤ d) (h : Input N F a c) (h' : Input N' F' a c) :
    Nonempty (ShellData (ratio N F - ratio N' F')) := by
  choose b L W ht using select hd h
  choose e R Z ht' using select hd h'
  let D (i : Fin d) := delta N F N' F' i (L i) (R i)
  let U (i : Fin d) (j : ℕ) := if j = 0 then ratio N F - ratio N' F' else D i j
  have he (i j) : U i j =ᵐ[torusMeasure d] D i j := by
    by_cases hj : j = 0
    · subst j
      filter_upwards [(ht i).points,(ht' i).points] with k hk hk'
      obtain ⟨_,_,hp⟩ := hk
      obtain ⟨_,_,hp'⟩ := hk'
      simp only [U,↓reduceIte,D,delta,Pi.sub_apply,hp.zero (ht i),hp'.zero (ht' i)]
    · simp [U,hj]
  have hu (i j) (hj : j ≤ d-2) : AEStronglyMeasurable (U i j) (torusMeasure d) :=
    ((meas (ht i) hj).sub (meas (ht' i) hj)).congr (he i j).symm
  have hw (i j) (hj : j ≤ d-2) :
      ∃ Y : Frequency d → ℝ, Integrable Y (torusMeasure d) ∧
        ∀ᵐ k ∂torusMeasure d, ‖U i j k‖ ≤ frequencyNorm k ^ (d-2-j) * Y k := by
    obtain ⟨Y,hY,hy⟩ := weighted hd h h' (ht i) (ht' i) hj
    refine ⟨Y,hY,?_⟩
    filter_upwards [he i j,hy] with k he' hk
    rw [he']
    exact hk
  refine ⟨⟨U,fun i => by simp [U],?_,?_,?_⟩⟩
  · intro i j hj
    obtain ⟨Y,hY,hy⟩ := hw i j hj
    exact unweight hd (hu i j hj) hY hy
  · intro i j hj φ ψ hφ hψ hf hd' hz x
    rw [coeff_ae (he i (j+1)),coeff_ae (he i j),coeff_ae (he i j)]
    exact delta_test hd h h' (ht i) (ht' i) hj φ ψ hφ hψ hf hd' hz x
  · intro i j hj
    obtain ⟨Y,hY,hy⟩ := hw i j hj.le
    exact annular hd (hu i j hj.le) hY hy

end C710.Deconvolution.Endpt
