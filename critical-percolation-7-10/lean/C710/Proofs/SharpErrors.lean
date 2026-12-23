module

public import C710.Proofs.ErrorIntegral

@[expose] public section


/-! Sharp-domain versions of the two D03 estimates. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Criterion Asymptotics

variable {d : ℕ} {T N F : Site d → ℝ} {c s : ℝ}

theorem radius_measurable (d : ℕ) : Measurable (frequencyNorm (d := d)) := by
  unfold frequencyNorm
  fun_prop

/-- D03, lines 342–343. Remove the entire closed ball of radius 2/L. -/
def removeBall (d : ℕ) : ErrorWeight d where
  χ L k := if frequencyNorm k ≤ 2/L then 0 else 1
  meas L := Measurable.ite (measurableSet_le (radius_measurable _) measurable_const)
    measurable_const measurable_const
  bound _ _ _ _ := by split <;> norm_num
  inner L hL _ _ h := ite_eq_left (h.le.trans (by gcongr; linarith))
  outer _ _ _ _ h := ite_eq_right (not_le.mpr h)

/-- D03, lines 343–346. Retain the entire region at radius at least 1/L. -/
def keepOuter (d : ℕ) : ErrorWeight d where
  χ L k := if 1/L ≤ frequencyNorm k then 1 else 0
  meas L := Measurable.ite (measurableSet_le measurable_const (radius_measurable _))
    measurable_const measurable_const
  bound _ _ _ _ := by split <;> norm_num
  inner _ _ _ _ h := ite_eq_right (not_le.mpr h)
  outer L hL _ _ h := ite_eq_left (le_trans (by gcongr; linarith) h.le)

/-- D03, lines 342–343. Inner L¹ norm of the original multiplier
on the closed ball, including the whole transition region. -/
theorem ball_error (hd : 7 ≤ d) (h : Data T N F c s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      (∫ k in {k : Frequency d | frequencyNorm k ≤ 2/L},
        ‖Deconvolution.ratio N F k‖ ∂torusMeasure d) ≤ A * L^(2-(d:ℝ)) := by
  obtain ⟨A,ha,he⟩ := inner_error hd h (removeBall d)
  refine ⟨A,ha,?_⟩
  filter_upwards [he] with L hL
  rw [← integral_indicator (measurableSet_le (radius_measurable _) measurable_const)]
  apply le_trans _ hL.2
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with k
  by_cases ht : frequencyNorm k ≤ 2/L <;> simp [Set.indicator,inside,removeBall,ht]

/-- D03, lines 343–346. Unweighted difference of the two quotients
on the entire outer region, down to and including radius 1/L. -/
theorem exterior_error (hd : 7 ≤ d) (hs : 0 ≤ s) (h : Data T N F c s) :
    IsLittleO atTop (fun L : ℝ =>
      ∫ k in {k : Frequency d | 1/L ≤ frequencyNorm k},
        ‖Deconvolution.ratio N F k - Deconvolution.truncated N L k /
          Deconvolution.truncated F L k‖ ∂torusMeasure d) (fun L => L^(-s)) := by
  apply (outer_little hd hs h (keepOuter d)).congr_left
  intro L
  rw [← integral_indicator (measurableSet_le measurable_const (radius_measurable _))]
  apply integral_congr_ae
  filter_upwards with k
  by_cases ht : L⁻¹ ≤ frequencyNorm k <;> simp [Set.indicator,beyond,keepOuter,ht]

end C710.TailError
