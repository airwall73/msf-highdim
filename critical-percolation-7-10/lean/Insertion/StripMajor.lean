module

public import Insertion.StripGreen

@[expose] public section


/-! M13 (1091–1155, 1556), N22. Only the end of the integrated
pivotal bound needs a Fourier estimate. The starting term uses
the spatial Green function. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

def L : ℝ := alpha*(5/4)
def rise (p : unitInterval) : ℝ := 20*((p:ℝ)-pTwo)

attribute [local irreducible] sites

theorem mode_le (x : Point) (k : Wave) : |mode x k| ≤ 1 := by
  rw [mode,abs_div,abs_of_pos (positive_card x),div_le_iff₀ (positive_card x)]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s:=sites x) (fun y _ => Real.abs_cos_le_one (Symbol.phase k y))).trans_eq (by simp)

theorem delay_bound {n m l : ℕ} (hn : n ≤ 4) (hl : 2*m ≤ l) (x : Point) :
    Orbit.cost n l x ≤ coeff n (2*m) 0 := by
  rw [← even_cost]
  refine integral_mono (Continuation.envelope_integrable (by omega : 2*n < 10) l x)
    (Continuation.envelope_integrable (by omega : 2*n < 10) _ _) (fun k => ?_)
  have h := Symbol.step_abs_le nn.finite ⟨_,unit_mem 0⟩ k
  have hd : 0 ≤ density n k := pow_nonneg (inv_nonneg.mpr
    (sub_nonneg.mpr ((le_abs_self _).trans h))) _
  rw [mode_zero,abs_one,mul_one]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
    (mode_le x k)).trans (pow_le_pow_of_le_one (abs_nonneg _) h hl)) hd

theorem v_upper (hp : p < pc nnSteps) (hf : F2 p ≤ 5/4) {n m l : ℕ}
    (hn : n ≤ 4) (hl : 2*m ≤ l) (x : Point) :
    V p n l x ≤ L^n * coeff n (2*m) 0 := by
  have he := (Continuation.v_price hp hf (by omega : 2*n < 10) l x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (delay_bound hn hl x)
      (pow_nonneg (by norm_num [alpha]) _)))
  rw [v_eq hp n l] at he
  have ha : 0 ≤ L := by norm_num [L,alpha]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (pow_nonneg ha _) (ReturnCertificate.green_pos hn _ _))).mp he

theorem init_reach {n : ℕ} (hn : n ≤ 4) (x : Point) :
    convPow (positiveTau nnSteps StartingPoint.start) n x ≤ ENNReal.ofReal (alpha^n * coeff n 0 x) := by
  have ht := pow_mono (f := positiveTau nnSteps StartingPoint.start)
    (g := fun y => ENNReal.ofReal alpha * walkGreen y) Squares.spatial_start n x
  rw [pow_scale] at ht
  rw [ENNReal.ofReal_mul (by norm_num [alpha]),ENNReal.ofReal_pow (by norm_num [alpha])]
  exact ht.trans (mul_le_mul_right (Triangle.walk_power (by omega : 2*n < 10) x) _)

theorem first_line (hp : p < pc nnSteps) (hl : StartingPoint.start ≤ p) (bk : Tails.ConnectionBK nnSteps p) :
    T p ≤ (fun x => alpha*coeff 1 0 x) + (fun x => rise p*V p 2 1 x) := by
  have hd : 0 ≤ rise p := mul_nonneg (by norm_num) (sub_nonneg.mpr hl)
  intro x
  have ht := Triangle.pivotal bk StartingPoint.start x
  have h₀ := init_reach (by decide : 1 ≤ 4) x
  rw [Spread.pow_one,pow_one] at h₀
  have he : conv Triangle.J (convPow (positiveTau nnSteps p) 2) = Prefixes.V p 2 1 := by
    rw [Prefixes.V,Spread.pow_one]
  rw [Pi.add_apply,he,v_eq hp] at ht
  have hm := ht.trans (add_le_add h₀ le_rfl)
  change ENNReal.ofReal (T p x) ≤ _ + ENNReal.ofReal (rise p) * ENNReal.ofReal (V p 2 1 x) at hm
  have hn := mul_nonneg (show 0 ≤ alpha by norm_num [alpha])
    (ReturnCertificate.green_pos (by decide : 1 ≤ 4) 0 x)
  rw [← ENNReal.ofReal_mul hd,← ENNReal.ofReal_add hn (mul_nonneg hd (v_nn _ _ _ _))] at hm
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn (mul_nonneg hd (v_nn _ _ _ _)))).mp hm

theorem pair_line (hp : p < pc nnSteps) (hl : StartingPoint.start ≤ p) (bk : Tails.ConnectionBK nnSteps p) :
    pair p ≤ (fun x => alpha^2*coeff 2 0 x) + (fun x => (2*rise p)*V p 3 1 x) := by
  have hd : 0 ≤ rise p := mul_nonneg (by norm_num) (sub_nonneg.mpr hl)
  intro x
  have ht := Detour.transport hl bk x
  have he : conv Triangle.J (Triangle.cube p) = Prefixes.V p 3 1 := by
    rw [Prefixes.V,Spread.pow_one]
  rw [pair_real hp,Pi.add_apply,Pi.add_apply,he,v_eq hp] at ht
  have hm := ht.trans (add_le_add (add_le_add (init_reach (by decide : 2 ≤ 4) x) le_rfl) le_rfl)
  have hn := mul_nonneg (sq_nonneg alpha) (ReturnCertificate.green_pos (by decide : 2 ≤ 4) 0 x)
  have hu := mul_nonneg hd (v_nn p 3 1 x)
  rw [show Triangle.amount StartingPoint.start p = ENNReal.ofReal (rise p) from rfl,
    ← ENNReal.ofReal_mul hd,← ENNReal.ofReal_add hn hu,← ENNReal.ofReal_add (add_nonneg hn hu) hu] at hm
  have h := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hn hu) hu)).mp hm
  exact h.trans_eq (by simp only [Pi.add_apply]; ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
