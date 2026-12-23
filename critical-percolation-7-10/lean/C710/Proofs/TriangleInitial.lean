module

public import C710.Proofs.GreenOrder

@[expose] public section


/-! Green resolvents dominate the initial diagrams. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

def I (n : ℕ) (x : Point) := ENNReal.ofReal (coeff n 0 x)

theorem average_real {f : Point → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Point) :
    conv J (fun x => ENNReal.ofReal (f x)) x = ENNReal.ofReal (Lace.average nnSteps f x) := by
  have h (y : Point) : 0 ≤ stepKernel nnSteps y := by
    by_cases hy : y ∈ nnSteps <;> simp [stepKernel,hy]
  have hs : Summable fun y => stepKernel nnSteps y * f (x-y) := by
    apply summable_of_ne_finset_zero (s := nn.finite.toFinset)
    intro y hy
    simp [stepKernel,show y ∉ nnSteps from fun h' => hy (nn.finite.mem_toFinset.mpr h')]
  rw [Lace.average,ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (h y) (hf _)) hs]
  exact tsum_congr fun y => (ENNReal.ofReal_mul (h y)).symm

theorem resolvent (hn : 2*(n+1) < 10) (x : Point) :
    I (n+1) x = I n x + conv J (I (n+1)) x := by
  have hp := (order hn).2
  have h0 := (order (show 2*n < 10 by omega)).2
  have hh : 0 ≤ Lace.average nnSteps (coeff (n+1) 0) x := by
    rw [Lace.average_sum nn.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hp _)
  unfold I
  rw [average_real hp,equation hn,ENNReal.ofReal_add (h0 _) hh]

theorem prefix_bound (hn : 2*(n+1) < 10) (m : ℕ) (x : Point) :
    ∑ i ∈ range m, conv (convPow J i) (I n) x ≤ I (n+1) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ',resolvent hn x]
    have he : conv (convPow J 0) (I n) = I n := Spread.conv_atom _
    rw [he,add_comm]
    apply add_le_add le_rfl
    have hh (i : ℕ) : conv (convPow J (i+1)) (I n) = conv J (conv (convPow J i) (I n)) := by
      rw [convPow,conv_comm _ J,conv_assoc]
    simp_rw [hh]
    refine le_trans ?_ (conv_mono (le_refl J) (show (fun y =>
      ∑ i ∈ range m, conv (convPow J i) (I n) y) ≤ I (n+1) from fun y => ih y) x)
    apply le_of_eq
    simp only [conv,Finset.mul_sum,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-- NB3, lines 816–842. Iterate the positive resolvent. This direction
is sufficient even without a uniqueness assertion at infinity. -/
theorem walk_power (hn : 2*n < 10) : convPow walkGreen n ≤ I n := by
  induction n with
  | zero =>
    intro x
    by_cases hx : x = 0 <;> simp [convPow,I,delta,hx]
  | succ n ih =>
    rw [convPow,conv_comm]
    apply (conv_mono le_rfl (ih (by omega))).trans
    intro x
    have ht : conv walkGreen (I n) x = ∑' i, conv (convPow J i) (I n) x := by
      simp only [conv,walkGreen,← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
    rw [ht]
    exact le_of_tendsto (ENNReal.tendsto_nat_tsum _) (Eventually.of_forall fun m => prefix_bound hn m x)

abbrev neighbour : Point := Pi.single 0 1

theorem start_bound (h : Prefixes.Initial) (x : Point) :
    cube start x ≤ ENNReal.ofReal (alpha^3 * coeff 3 0 x) := by
  have ht := pow_mono (f := positiveTau nnSteps start)
    (g := fun y => ENNReal.ofReal alpha * walkGreen y) h 3 x
  rw [pow_scale] at ht
  rw [ENNReal.ofReal_mul (by norm_num [alpha]),ENNReal.ofReal_pow (by norm_num [alpha])]
  exact ht.trans (mul_le_mul_right (walk_power (by decide : 2*3 < 10) x) _)

/-- NB3, lines 838–842. The initial J-convolution is at most α³ I₃(e₁). -/
theorem start_step (h : Prefixes.Initial) (x : Point) :
    conv J (cube start) x ≤ ENNReal.ofReal (alpha^3 * coeff 3 0 neighbour) := by
  have ha : 0 ≤ alpha^3 := by norm_num [alpha]
  have hh : cube start ≤ fun y => ENNReal.ofReal (alpha^3) * I 3 y := by
    intro y
    dsimp only [I]
    rw [← ENNReal.ofReal_mul ha]
    exact start_bound h y
  apply (conv_mono (le_refl J) hh x).trans
  rw [conv_comm,conv_scale,conv_comm _ J,ENNReal.ofReal_mul ha]
  dsimp only
  unfold I
  rw [average_real (order (by decide : 2*3 < 10)).2]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (spatial green_input x).2) _

end C710.Triangle
