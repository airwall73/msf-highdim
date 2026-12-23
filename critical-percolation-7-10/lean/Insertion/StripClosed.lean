module

public import Insertion.StripTriple

@[expose] public section


/-! M15–M16, 1569. The closed triangle with no trivial legs
pays the mixed weight on the two outer connections. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

theorem closed_three (hp : p < pc nnSteps)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) :
    V p 3 3 0 ≤ L^3 * (82042/10^6) := by
  have hc : coeff 3 3 0 ≤ 82042/10^6 :=
    (ReturnCertificate.Sharp.interval 3 3 (by decide) (by decide)).2.trans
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
    have he := walk_mono hu 3 0
    simp only [walk_v hp,walk_mul,walk_coeff (by decide : 3 ≤ 4)] at he
    have h := mul_le_mul_of_nonneg_left hc (pow_nonneg alpha_nn 3)
    norm_num [alpha,L] at he h ⊢
    linarith only [he,h]
  have h₁ := Continuation.v_price hp hf (by decide : 2*3 < 10) 2 (edge firstDir)
  rw [Prefixes.neighbour _ _ _ (edge_mem _),v_eq hp] at h₁
  have h₂ := (c321 (Plaquette.ne_zero firstDir)).trans
    (show Finite.val 82041038807872073 ≤ 82042/10^6 by norm_num [Finite.val])
  have hn := L_nn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ L^3 * (82042/10^6))).mp
    (h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hn _))))

theorem closed_price (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) :
    convPow (U p) 3 0 ≤ ENNReal.ofReal (165/1000) := by
  have hz : z nnSteps p = 20 * (p:ℝ) := by
    have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
    simp [z,hd]
  have hu' : (p:ℝ) ≤ 532/10000 := by
    apply hu.trans
    fin_cases j <;> norm_num [Numeric.endpoint,pTwo,width]
  have hn : 0 ≤ z nnSteps p := by rw [hz]; exact mul_nonneg (by norm_num) p.property.1
  have he := pow_mono (puncture_step p) 3 0
  apply he.trans
  unfold smeared
  simp only [pow_scale,smear_power,← ENNReal.ofReal_pow hn,
    show conv (convPow (positiveStep nnSteps) 3) (convPow (positiveTau nnSteps p) 3) =
      Prefixes.V p 3 3 from rfl,v_eq hp 3 3,
    ← ENNReal.ofReal_mul (pow_nonneg hn _)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul (pow_le_pow_left₀ hn (show z nnSteps p ≤ 20*(532/10000) by
    rw [hz]; linarith) 3) (closed_three hp hf) (v_nn _ _ _ _) (by norm_num)).trans
    (by norm_num [L,alpha])


def gapCost (p : unitInterval) (d : Point) := (conv (U p) (U p) d * U p (-d)).toReal

theorem gap_nn (p : unitInterval) (d : Point) : 0 ≤ gapCost p d := ENNReal.toReal_nonneg

theorem gaps (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) (D : Finset Point) :
    ∑ d ∈ D, gapCost p d ≤ 165/1000 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 165/1000),
    ENNReal.ofReal_sum_of_nonneg (fun d _ => gap_nn _ _)]
  apply le_trans _ (closed_price hp hu hf)
  rw [convPow,Spread.pow_two,conv]
  apply le_trans _ (ENNReal.sum_le_tsum D)
  exact sum_le_sum fun d _ => by rw [zero_sub]; exact ENNReal.ofReal_toReal_le

theorem gap_sum (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4) (d : Point) (S : Finset Point) :
    (∑ t ∈ S, puncture p t * puncture p (d-t)) * puncture p d ≤ gapCost p d := by
  have ht : conv (U p) (U p) d * U p (-d) < ⊤ := by
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=165/1000))
    apply le_trans _ (closed_price hp hu hf)
    rw [convPow,Spread.pow_two,← zero_sub d]
    exact ENNReal.le_tsum (f:=fun v => conv (U p) (U p) v * U p (0-v)) d
  rw [← ENNReal.ofReal_le_ofReal_iff (gap_nn _ _),gapCost,ENNReal.ofReal_toReal ht.ne,
    ENNReal.ofReal_mul (sum_nonneg fun _ _ => mul_nonneg (puncture_nn _ _) (puncture_nn _ _)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (puncture_nn _ _) (puncture_nn _ _))]
  unfold U
  rw [puncture_neg]
  refine mul_le_mul_left ?_ _
  apply le_trans _ (ENNReal.sum_le_tsum S)
  exact sum_le_sum fun _ _ => (ENNReal.ofReal_mul (puncture_nn _ _)).le

end C710.NoBLE.Directed.Spatial.Cut.Strip
