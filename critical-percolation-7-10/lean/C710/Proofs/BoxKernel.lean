module

public import C710.Proofs.Differences

@[expose] public section


/-! An autocorrelation majorant for the spatial box in equation (4). -/

noncomputable section
namespace C710.Tails

open Finset Lace MeasureTheory

variable {d : ℕ} {L : ℝ}

/-- T02, lines 132–135. The centered lattice cube of radius m. -/
def box (d m : ℕ) : Finset (Site d) := Icc (fun _ => -(m : ℤ)) (fun _ => m)

/-- T02, lines 132–135. A finite box indicator. -/
def window (m : ℕ) (x : Site d) : ℝ := if x ∈ box d m then 1 else 0

/-- T02, lines 132–135. The convolution of two box indicators. -/
def tent (m : ℕ) : Site d → ℝ := convolution (window m) (window m)

/-- T02, lines 132–135. Exact volume of the discrete cube. -/
theorem box_card (d m : ℕ) : ((box d m).card : ℝ) = (2*(m : ℝ)+1)^d := by
  have he : ((m : ℤ)+1 - -(m : ℤ)).toNat = 2*m+1 := by omega
  simp only [box, Pi.card_Icc, Int.card_Icc, he, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- T02, lines 132–135. Absolute summability of each box indicator. -/
theorem window_sum (d m : ℕ) : Summable (window (d := d) m) :=
  summable_of_ne_finset_zero (s := box d m) fun x hx => by simp [window,hx]

/-- T02, lines 132–135. Pointwise Fourier ceiling from the box volume. -/
theorem window_max (m : ℕ) (k : Frequency d) :
    ‖fourier (window m) k‖ ≤ (2*(m : ℝ)+1)^d := by
  refine (multiplier_le (window_sum d m) k).trans ?_
  rw [← box_card, tsum_eq_sum (s := box d m) (fun x hx => by simp [window,hx])]
  rw [sum_congr rfl (show ∀ y ∈ box d m, |window m y| = 1 from fun y hy => by simp [window,hy])]
  simp

/-- T02, lines 132–135. Parseval gives the exact squared norm. -/
theorem window_energy (d m : ℕ) :
    (∫ k, ‖fourier (window m) k‖^2 ∂torusMeasure d) = (2*(m : ℝ)+1)^d := by
  rw [← (parseval (window_sum d m)).tsum_eq, ← box_card,
    tsum_eq_sum (s := box d m) (fun x hx => by simp [window,hx])]
  simp [window, sum_ite_mem]

/-- T02, lines 132–135. The convolution majorant is everywhere nonnegative. -/
theorem tent_nonneg (m : ℕ) (x : Site d) : 0 ≤ tent m x := by
  have hh (y : Site d) : 0 ≤ window m y := by unfold window; split <;> simp
  exact tsum_nonneg fun _ => mul_nonneg (hh _) (hh _)

/-- T02, lines 132–135. Every point of the smaller cube contributes
one to the overlap at displacements of size at most m. -/
theorem tent_lower (m : ℕ) {x : Site d} (hx : ‖x‖ ≤ m) :
    (2*(m : ℝ)+1)^d ≤ tent (2*m) (-x) := by
  have hx' (i : Fin d) : |x i| ≤ m := by
    have hi := (norm_le_pi_norm x i).trans hx
    rw [Int.norm_eq_abs] at hi
    exact_mod_cast hi
  have he (y : Site d) (hy : y ∈ box d m) :
      window (2*m) y * window (2*m) (-x-y) = 1 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
    have ha : y ∈ box d (2*m) := by
      apply mem_Icc.mpr
      constructor <;> intro i <;> have h₃ : -(m : ℤ) ≤ y i := h₁ i <;>
        have h₄ : y i ≤ m := h₂ i <;> dsimp <;> omega
    have hb : -x-y ∈ box d (2*m) := by
      apply mem_Icc.mpr
      constructor <;> intro i <;> have h₃ : -(m : ℤ) ≤ y i := h₁ i <;>
        have h₄ : y i ≤ m := h₂ i <;> have h₅ := abs_le.mp (hx' i) <;>
        simp only [Pi.neg_apply,Pi.sub_apply] <;> omega
    simp [window,ha,hb]
  have hn (y : Site d) : 0 ≤ window (2*m) y := by unfold window; split <;> simp
  have hs : Summable (fun y => window (2*m) y * window (2*m) (-x-y)) :=
    summable_of_ne_finset_zero (s := box d (2*m)) fun y hy => by simp [window,hy]
  apply le_trans _ (hs.sum_le_tsum (box d m) (fun _ _ => mul_nonneg (hn _) (hn _)))
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one, box_card]

/-- T02, lines 132–135. Compare the finite box mass with a torus
integral, using inversion at the origin for T convolved with the tent. -/
theorem mass_integral {T : Site d → ℝ} (hs : Summable T) (hn : ∀ x, 0 ≤ T x)
    (m : ℕ) (s : Finset (Site d)) (hx : ∀ x ∈ s, ‖x‖ ≤ m) :
    (∑ x ∈ s, T x) * (2*(m : ℝ)+1)^d ≤
      ∫ k, ‖fourier T k‖ * ‖fourier (window (2*m)) k‖^2 ∂torusMeasure d := by
  let W : Site d → ℝ := window (2*m)
  let G : Site d → ℝ := tent (2*m)
  have hw : Summable W := window_sum d _
  have hg : Summable G := convolution_sum hw hw
  have hi : Summable (fun x => T x * G (0-x)) :=
    ((hs.norm.mul_norm hg.norm).of_norm.comp_injective (displacements d).injective).prod_factor 0
  have he := invert (convolution_sum hs hg) 0
  have ht (k) : fourier G k = fourier W k ^ 2 := by rw [sq]; exact convolution_eq hw hw _
  simp only [inverseCoeff, convolution_eq hs hg, ht,
    show ∀ k : Frequency d, character (-k) 0 = 1 by simp [character], mul_one] at he
  have hu := norm_integral_le_integral_norm
    (μ := torusMeasure d) (fun k => fourier T k * fourier W k ^ 2)
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hu
  simp only [norm_mul, norm_pow] at hu
  refine le_trans ?_ ((le_abs_self _).trans hu)
  rw [sum_mul]
  refine le_trans ?_ (hi.sum_le_tsum s (fun x _ => mul_nonneg (hn x) (tent_nonneg _ _)))
  exact sum_le_sum fun x h => mul_le_mul_of_nonneg_left
    (by rw [zero_sub]; exact tent_lower m (hx x h)) (hn x)

end C710.Tails
