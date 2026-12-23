module

public import Insertion.CostGain

@[expose] public section


/-! M17–M19, lines 1529–1533 and 1571–1575. Both moment columns
inherit the lower bound from the positive moment row. -/
noncomputable section
namespace C710.NoBLE.Finite.Floor
open Finset Extra
open scoped NNReal
variable {m : Inputs} {j : Fin 6}

theorem faster (h : lowerRows m j) (h₀ : traceRow j ≤ insertRow j)
    (hd : multiple (rho j*speed) (traceRow j) ≤ vm (traceRow j) m.D)
    (he : 56/10000 ≤ dot (traceRow j) (vector m.E)) (n : ℕ) :
    ((n:ℝ≥0)+4)*(gain n * rho j ^ n)*(56/10000) ≤ atOrder m n 2 := by
  have hh := dot_mono (accelerated h h₀ hd n) (vector m.E)
  rw [dot_scale] at hh
  let H := if (n+2)%2 = 0 then m.H3 else m.H2
  let v := exactState m (n+1)
  have hl : gain n * rho j ^ n * (56/10000) ≤ dot v.w (vector m.E) :=
    (mul_le_mul' le_rfl he).trans hh
  change _ ≤ ((n+2+2:ℕ):ℝ≥0) * (dot v.w (vector m.E) + dot v.p (Extra.W m H))
  have ha := hl.trans (le_add_of_nonneg_right (show 0 ≤ dot v.p (Extra.W m H) from zero_le))
  apply le_trans _ (mul_le_mul' (le_refl ((n+2+2:ℕ):ℝ≥0)) ha)
  push_cast
  exact le_of_eq (by ring)

theorem moment_bounds (j : Fin 6) {n : ℕ} (hn : 310 ≤ n) :
    ((n:ℝ)+3)*(7000 * decay j n) ≤ (atOrder (inputs j) n 2:ℝ) ∧
    ((n:ℝ)+3)*(37/500 * (7000 * decay j n)) ≤ (atOrder (inputs j) n 3:ℝ) := by
  obtain ⟨hu,hv,he⟩ := trace_gains j
  have ht := NNReal.coe_le_coe.mpr (faster (lower j) hu hv he n)
  push_cast at ht
  have hx : 0 ≤ decay j n := by unfold decay; positivity
  have ha : ((n:ℝ)+4)*(7000 * decay j n) ≤ (atOrder (inputs j) n 2:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (gain_tail hn)
      (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+4) hx)
    unfold decay at hh ⊢
    linarith only [hh,ht]
  refine ⟨by linarith only [ha,hx],?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+4)
  linarith only [(costs j n).2,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (n:ℝ)+3)]

end C710.NoBLE.Finite.Floor
