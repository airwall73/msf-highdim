module

public import C710.Proofs.CubeAccumulation

@[expose] public section


/-! Evaluation of the tails and the twelve exact cube comparisons. -/
noncomputable section
namespace C710.Cube.Certificate

open MeasureTheory Finset
open scoped ENNReal

variable {d n : ℕ}

variable {j : ℕ}

def factor (d j : ℕ) :=
  if d = 7 then (1-a 7)⁻¹ else (1-a d)^((j:ℤ)-2)

def remainder (d j : ℕ) :=
  tailConstant d j * ((64^(d - 2*j):ℝ)⁻¹ / ((d:ℝ)/2-j))

theorem tail_eq (hd : 7 ≤ d) (hu : j ≤ 3) : tail d j = remainder d j := by
  have he : 2*(exponent d j + 1) = -((d-2*j:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega)]
    unfold exponent
    push_cast
    ring
  rw [tail,remainder,show (4096:ℝ) = 64^(2:ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num),he,Real.rpow_neg (by norm_num),Real.rpow_natCast,
    show exponent d j + 1 = -((d:ℝ)/2-j) by unfold exponent; ring,neg_div_neg_eq]

def result (d j : ℕ) : ℝ :=
  factor d j * (total j (run d 4097) / denom d + remainder d j)

/-- A21, line 916. Combine upper rounding in the partial sum and
the explicit integral tail with the indicated prefactor. -/
theorem price_le (hd : 7 ≤ d) (hl : 1 ≤ j) (hu : j ≤ 3) :
    price d j ≤ ENNReal.ofReal (result d j) := by
  have ha := puncture_pos hd
  have ha' := puncture_pos (le_refl 7)
  have hf : 0 ≤ factor d j := by unfold factor; split <;> positivity
  have he : 0 ≤ (d:ℝ)/2-j := by
    have h1 : (7:ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (j:ℝ) ≤ 3 := by exact_mod_cast hu
    linarith
  have hb : 0 < binomialFactor j := by unfold binomialFactor; split_ifs <;> norm_num
  have hr : 0 ≤ remainder d j := by unfold remainder tailConstant; positivity
  have hs := scale_pos
  have hd' : 0 < denom d := by unfold denom; positivity
  have hv : 0 ≤ total j (run d 4097) := by unfold total; split_ifs <;> positivity
  rw [price,truncatedCost,tail_eq hd hu,result,ENNReal.ofReal_mul hf,
    ENNReal.ofReal_add (div_nonneg hv hd'.le) hr,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => major_nonneg d j i)]
  rw [factor,apply_ite ENNReal.ofReal]
  exact mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal
    ((le_div_iff₀ hd').mpr (accumulated hl hu d 4097))) le_rfl)

theorem compare (hd : 7 ≤ d) {x y w : ℝ}
    (h1 : result d 1 ≤ x / 10 ^ 6) (h2 : result d 2 ≤ y / 10 ^ 6)
    (h3 : result d 3 ≤ w / 10 ^ 6) : prices d x y w :=
  ⟨(price_le hd (by decide) (by decide)).trans (ENNReal.ofReal_le_ofReal h1),
    (price_le hd (by decide) (by decide)).trans (ENNReal.ofReal_le_ofReal h2),
    (price_le hd (by decide) (by decide)).trans (ENNReal.ofReal_le_ofReal h3)⟩

/-- U07 and A21, lines 434 and 916. All three ceilings, in millionths. -/
theorem row7 : prices 7 625 1071 3601 := by
  obtain ⟨h1,h2,h3⟩ := values7
  apply compare (by decide)
  all_goals norm_num [result,factor,total,h1,h2,h3,denom,scale,remainder,
    tailConstant,binomialFactor,a]

/-- U08 and A21, lines 435 and 916. All three ceilings, in millionths. -/
theorem row8 : prices 8 192 276 543 := by
  obtain ⟨h1,h2,h3⟩ := values8
  apply compare (by decide)
  all_goals norm_num [result,factor,total,h1,h2,h3,denom,scale,remainder,
    tailConstant,binomialFactor,a]

/-- U09 and A21, lines 436 and 916. All three ceilings, in millionths. -/
theorem row9 : prices 9 60 78 119 := by
  obtain ⟨h1,h2,h3⟩ := values9
  apply compare (by decide)
  all_goals norm_num [result,factor,total,h1,h2,h3,denom,scale,remainder,
    tailConstant,binomialFactor,a]

/-- U10 and A21, lines 437 and 916. All three ceilings, in millionths. -/
theorem row10 : prices 10 20 23 31 := by
  obtain ⟨h1,h2,h3⟩ := values10
  apply compare (by decide)
  all_goals norm_num [result,factor,total,h1,h2,h3,denom,scale,remainder,
    tailConstant,binomialFactor,a]

/-- A17–A22, lines 906–916. All cube inputs, including the dimension-uniform estimates. -/
theorem inputs : Inputs :=
  ⟨fun _ hd _ hl hu => expansion hd hl (by omega),decay,row7,row8,row9,row10⟩

end C710.Cube.Certificate
