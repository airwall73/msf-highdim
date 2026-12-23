module

public import Insertion.StripBubble

@[expose] public section


/-! M14–M16 (1558–1569). Three punctured lines cost three
prescribed initial steps. Their convolution at a neighbour therefore
uses the four-step closed Green coefficient. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

theorem order_three (hp : p < pc nnSteps)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) :
    V p 3 4 0 ≤ L^3 * (43007/10^6) := by
  have hc : coeff 3 4 0 ≤ 43007/10^6 :=
    (ReturnCertificate.Sharp.interval 3 4 (by decide) (by decide)).2.trans
      (by norm_num [ReturnCertificate.Sharp.high])
  rcases hf with rfl|hf
  · have hu : V StartingPoint.start 3 0 ≤ fun x => alpha^3 * coeff 3 0 x := by
      intro x
      have ht := init_reach (by decide : 3 ≤ 4) x
      rw [show convPow (positiveTau nnSteps StartingPoint.start) 3 =
          Prefixes.V StartingPoint.start 3 0 by
            rw [Prefixes.V,show convPow (positiveStep nnSteps) 0 = Spread.atom 10 from rfl,
              Spread.conv_atom],v_eq hp] at ht
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg alpha_nn _)
        (ReturnCertificate.green_pos (by decide) 0 x))).mp ht
    have he := walk_mono hu 4 0
    simp only [walk_v hp,walk_mul,walk_coeff (by decide : 3 ≤ 4)] at he
    have h := mul_le_mul_of_nonneg_left hc (pow_nonneg alpha_nn 3)
    norm_num [alpha,L] at he h ⊢
    linarith only [he,h]
  exact (v_upper hp hf (by decide : 3 ≤ 4) (by decide : 2*2 ≤ 4) 0).trans
    (mul_le_mul_of_nonneg_left hc (pow_nonneg L_nn _))

def U (p : unitInterval) : PositiveKernel 10 := fun x => ENNReal.ofReal (puncture p x)

theorem puncture_step (p : unitInterval) : U p ≤ smeared nnSteps p := by
  intro x
  by_cases h : x = 0
  · simp [U,puncture,h]
  simpa [Spread.atom,h,U,puncture,positiveTau] using Deletion.first_step nn p x

theorem commute_four (a b c d : PositiveKernel 10) :
    conv (conv a b) (conv c d) = conv (conv a c) (conv b d) := by
  rw [conv_assoc,← conv_assoc b,conv_comm b c,conv_assoc c,← conv_assoc]

theorem smear_power (f g : PositiveKernel 10) :
    convPow (conv f g) 3 = conv (convPow f 3) (convPow g 3) := by
  rw [convPow,show convPow f 3 = conv (convPow f 2) f from rfl,
    show convPow g 3 = conv (convPow g 2) g from rfl,Spread.pow_two,Spread.pow_two,Spread.pow_two,
    commute_four f g f g,commute_four]

theorem triple_price (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) (i : Dir) :
    convPow (U p) 3 (edge i) ≤ ENNReal.ofReal (87/1000) := by
  have hz : z nnSteps p = 20 * (p:ℝ) := by
    have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
    simp [z,hd]
  have hu' : (p:ℝ) ≤ 532/10000 := by
    apply hu.trans
    fin_cases j <;> norm_num [Numeric.endpoint,pTwo,width]
  have hn : 0 ≤ z nnSteps p := by rw [hz]; exact mul_nonneg (by norm_num) p.property.1
  have he := pow_mono (puncture_step p) 3 (edge i)
  apply he.trans
  unfold smeared
  simp only [pow_scale,smear_power,← ENNReal.ofReal_pow hn,
    show conv (convPow (positiveStep nnSteps) 3) (convPow (positiveTau nnSteps p) 3) =
      Prefixes.V p 3 3 from rfl,Prefixes.neighbour p 3 3 (edge_mem i),v_eq hp 3 4,
    ← ENNReal.ofReal_mul (pow_nonneg hn _)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul (pow_le_pow_left₀ hn (show z nnSteps p ≤ 20*(532/10000) by
    rw [hz]; linarith) 3) (order_three hp hf) (v_nn _ _ _ _) (by norm_num)).trans
    (by norm_num [L,alpha])

theorem triple (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) (i : Dir) (A B : Finset Point) :
    (∑ a ∈ A, ∑ v ∈ B, puncture p a * puncture p (v-a) * puncture p (edge i-v)) ≤
      87/1000 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 87/1000)]
  apply le_trans _ (triple_price hp hu hf i)
  rw [sum_comm,convPow,Spread.pow_two,conv]
  have hn := puncture_nn p
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _))]
  apply le_trans _ (ENNReal.sum_le_tsum B)
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul,ENNReal.ofReal_mul (sum_nonneg fun _ _ => mul_nonneg (hn _) (hn _)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (hn _) (hn _))]
  apply mul_le_mul_left
  apply le_trans _ (ENNReal.sum_le_tsum A)
  exact sum_le_sum fun a _ => (ENNReal.ofReal_mul (hn _)).le

end C710.NoBLE.Directed.Spatial.Cut.Strip
