module

public import C710.Proofs.ChargeIntegral

@[expose] public section


/-! Integrals of the Fourier part of the D08 charge. -/
noncomputable section
namespace C710.Deconvolution.Jet

open MeasureTheory Finset Filter Lace

variable {d j : ℕ} {s L : ℝ} {f : Site d → ℝ}

def density (s : ℝ) (j : ℕ) (L : ℝ) (z : ℂ) :=
  if (j:ℝ) ≤ s then ‖z‖ ^ exponent s j
  else (‖z‖ / L ^ ((j:ℝ)-s)) ^ (5/2:ℝ)

def energy (s : ℝ) (f : Site d → ℝ) (L : ℝ) (i : Fin d) (j : ℕ) (k : Frequency d) :=
  density s j L (series (box d L) (multiplier i j f) k)

theorem density_pos (s : ℝ) (j : ℕ) (hL : 1 ≤ L) (z : ℂ) :
    0 ≤ density s j L z := by unfold density; split <;> positivity

/-- D04 and D05, lines 348–355. Integrating the qth power of a
derivative, with the exceptional top derivative divided by L^(j−s). -/
theorem energy_bound (hs : 9/2 ≤ s) (hm : Moment f (9/4) 1) (hw : weightedLp f s)
    (i : Fin d) (hj : 3 ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      Integrable (energy s f L i j) (torusMeasure d) ∧
      (∫ k, energy s f L i j k ∂torusMeasure d) ≤ C := by
  by_cases hu : (j:ℝ) ≤ s
  · obtain ⟨_,_,hq,_,_,_⟩ := cost_bounds hj hu
    let b := (∑' x, ‖multiplier i j f x‖ ^ inputPower s j) ^ (1-(exponent s j)⁻¹)
    have hp : 0 < exponent s j := by linarith
    have hb : 0 ≤ b := Real.rpow_nonneg (tsum_nonneg fun _ => by positivity) _
    refine ⟨b ^ exponent s j,by positivity,?_⟩
    intro L _
    unfold energy density
    simp only [hu,↓reduceIte]
    refine ⟨HY.mass_int (HY.series_cont _ _) hp.le,?_⟩
    have h := (multiplier_limit hj hu hm hw i).1 L
    have hn : 0 ≤ HY.mass (exponent s j) (series (box d L) (multiplier i j f)) :=
      integral_nonneg fun _ => by positivity
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h hp.le
    rw [Real.rpow_inv_rpow hn hp.ne'] at hh
    exact hh
  · let b := (∑' x, |bracket x ^ s * f x| ^ (5/3:ℝ)) ^ (3/5:ℝ)
    have hb : 0 ≤ b := Real.rpow_nonneg (tsum_nonneg fun _ => by positivity) _
    refine ⟨b ^ (5/2:ℝ),by positivity,?_⟩
    intro L hL
    let v := series (box d L) (multiplier i j f)
    have h := top_bound (by linarith : 0 ≤ s) (lt_of_not_ge hu) (zero_le_one.trans hL) i hw
    have hh : (HY.mass (5/2) v) ^ (2/5:ℝ) ≤ L ^ ((j:ℝ)-s) * b := h
    have hn : 0 ≤ HY.mass (5/2) v := integral_nonneg fun _ => by positivity
    have ht := Real.rpow_le_rpow (Real.rpow_nonneg hn _) hh (by norm_num : (0:ℝ) ≤ 5/2)
    rw [← Real.rpow_mul hn,show (2/5:ℝ)*(5/2) = 1 by norm_num,Real.rpow_one,
      Real.mul_rpow (by positivity) hb] at ht
    unfold energy density
    simp only [hu,↓reduceIte,Real.div_rpow (norm_nonneg _) (by positivity :
      0 ≤ L ^ ((j:ℝ)-s))]
    refine ⟨(HY.mass_int (HY.series_cont _ _) (by norm_num : (0:ℝ) ≤ 5/2)).div_const _,?_⟩
    rw [integral_div,div_le_iff₀ (by positivity),mul_comm]
    exact ht

end C710.Deconvolution.Jet
