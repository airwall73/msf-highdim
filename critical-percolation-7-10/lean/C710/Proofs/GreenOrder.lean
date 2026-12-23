module

public import C710.Proofs.LazyKernel

@[expose] public section


/-! Spatial order for the inverse powers used in the critical diagrams. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

theorem recur (hn : 2*(n+1) < 10) {u v : Wave → ℝ} (hu : Integrable u (torusMeasure 10))
    (he : ∀ k ∈ torusBox 10, k ≠ 0 →
      v k = (density n k + (u k + u k * stepSymbol nnSteps k))/2) (x : Point) :
    integralMode v x = (coeff n 0 x + blend (integralMode u) x)/2 := by
  have hc : Continuous fun k => Real.cos (phase k x) := by unfold phase; fun_prop
  have hi : Integrable (fun k => u k * Real.cos (phase k x)) (torusMeasure 10) := by
    apply hu.norm.mono' (hu.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    filter_upwards with k
    simp only [Pi.mul_apply]
    rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have hj : Integrable (fun k => u k * stepSymbol nnSteps k * Real.cos (phase k x))
      (torusMeasure 10) := by
    apply hu.norm.mono' ((hu.aestronglyMeasurable.mul
      (Torus.step_continuous nn.finite).aestronglyMeasurable).mul hc.aestronglyMeasurable)
    filter_upwards with k
    simp only [Pi.mul_apply]
    rw [norm_mul,norm_mul,Real.norm_eq_abs (Real.cos _),Real.norm_eq_abs (stepSymbol _ _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (step_abs_le nn.finite ⟨_,unit_mem 0⟩ k))
  rw [blend,average_mode hu,← integral_density]
  unfold integralMode
  have hs : Integrable (fun k => u k * Real.cos (phase k x) +
      u k * stepSymbol nnSteps k * Real.cos (phase k x)) (torusMeasure 10) := hi.add hj
  rw [← integral_add hi hj,← integral_add (density_mul (n := n) (by omega) hc) hs,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  rw [he k hk.1 hk.2]
  ring

theorem recurrence (hn : 2*(n+1) < 10) (m : ℕ) (x : Point) :
    part (n+1) (m+1) x = (coeff n 0 x + blend (part (n+1) m) x)/2 := by
  refine recur hn (cut_integrable hn m) ?_ x
  intro k hk hk0
  have hh := (gap_pos nn.finite unit_mem hk hk0).ne'
  simp only [cut,density,hold,pow_succ]
  field_simp
  ring

theorem equation (hn : 2*(n+1) < 10) (x : Point) :
    coeff (n+1) 0 x = coeff n 0 x + Lace.average nnSteps (coeff (n+1) 0) x := by
  have ht : ∀ k ∈ torusBox 10, k ≠ 0 → density (n+1) k =
      (density n k + (density (n+1) k + density (n+1) k * stepSymbol nnSteps k))/2 := by
    intro k hk hk0
    have hh := (gap_pos nn.finite unit_mem hk hk0).ne'
    simp only [density,pow_succ]
    field_simp
    ring
  have hh := recur hn (integrable hn) ht x
  rw [integral_density,blend] at hh
  linarith

theorem delta (x : Point) : coeff 0 0 x = if x = 0 then 1 else 0 := by
  simp only [coeff,density,pow_zero,one_mul]
  by_cases hx : x = 0
  · simp [hx,phase]
  have hc : Continuous fun k => character k x := by unfold character; fun_prop
  have h := integral_re (Torus.integrable_continuous hc)
  change (∫ k, (character k x).re ∂torusMeasure 10) = _ at h
  rw [Torus.integral_character hx] at h
  simpa [character,phase,Complex.exp_re,hx] using h

/-- AUX2, lines 566 and 838–842. Induct first on the Green power, then
on the number of lazy iterations. Positivity and shape pass to the limit. -/
theorem order (hn : 2*n < 10) : Shape (coeff n 0) ∧ ∀ x, 0 ≤ coeff n 0 x := by
  induction n with
  | zero =>
    refine ⟨shape_zero, fun x => ?_⟩
    rw [delta]
    split <;> norm_num
  | succ n ih =>
    obtain ⟨hs,hp⟩ := ih (by omega)
    have hh (m : ℕ) : Shape (part (n+1) m) ∧ ∀ x, 0 ≤ part (n+1) m x := by
      induction m with
      | zero =>
        have he : part (n+1) 0 = fun _ => 0 := by funext x; simp [part,integralMode,cut]
        rw [he]
        exact ⟨⟨fun _ _ _ => rfl,fun _ _ _ => le_rfl⟩,fun _ => le_rfl⟩
      | succ m ih' =>
        obtain ⟨ht,hq⟩ := ih'
        refine ⟨⟨fun σ ε x => ?_,fun x y hxy => ?_⟩,fun x => ?_⟩
        · rw [recurrence hn,recurrence hn,hs.invariant,symm_blend ht]
        · rw [recurrence hn,recurrence hn]
          exact div_le_div_of_nonneg_right (add_le_add (hs.decreasing x y hxy)
            ((blend_shape ht).decreasing x y hxy)) (by norm_num)
        rw [recurrence hn]
        exact div_nonneg (add_nonneg (hp x) (blend_pos hq x)) (by norm_num)
    refine ⟨⟨fun σ ε x => ?_,fun x y hxy => ?_⟩,fun x => ?_⟩
    · exact tendsto_nhds_unique (part_limit hn _) ((part_limit hn x).congr'
        (Eventually.of_forall fun m => ((hh m).1.invariant σ ε x).symm))
    · exact le_of_tendsto_of_tendsto (part_limit hn y) (part_limit hn x)
        (Eventually.of_forall fun m => (hh m).1.decreasing x y hxy)
    exact ge_of_tendsto (part_limit hn x) (Eventually.of_forall fun m => (hh m).2 x)

/-- NB3, lines 838–842. Both spatial hypotheses now hold for the actual integrals. -/
theorem green_input : GreenInput :=
  ⟨(order (by decide)).1, fun x _ => (order (by decide)).2 x⟩

end C710.Triangle
