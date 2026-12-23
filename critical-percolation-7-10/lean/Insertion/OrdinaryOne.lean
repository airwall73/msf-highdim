module

public import Insertion.BothEnds

@[expose] public section


/-! S12 and S14, lines 176–195, 450–456, 477–506. The first
finite row for the ordinary BCHSS coefficients, including its
cosine charge. No refined order-one diagram is assumed. -/
noncomputable section
namespace C710.HKS
open Blocks Diagrams Double Exhaustion Criterion Bootstrap
open scoped ENNReal

namespace Ends

set_option maxHeartbeats 1200000 in
theorem total_price (G : ℝ≥0∞) : price G ≤ ENNReal.ofReal (66384/10^6)*G := by
  have he : price G = price 1 * G := by unfold price P L v V; ring
  rw [he]
  apply mul_le_mul_left
  unfold price P H L v V b t r l
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

theorem strict_price : (66384:ℝ)/10^6 < Cost.first := by
  norm_num [Cost.first,Cost.r,Cost.B,Cost.T,Cost.v₀,Cost.v₂,Cost.k,Cost.l,Cost.g,
    Cost.η,Cost.e₁,Cost.e₂,Cost.e₃]

end Ends

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a : ℕ → Site d → ℝ}
  {V : Finset (Site d)}

theorem ordinary_one_loss (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hp : 1 ≤ z S p)
    (hi : z S p = 1 ∨ Inside S p) (hc : Common S) (ha : FiniteOrders h.finite p V a) :
    AngularRow S V (a 1) (66384/10^6) := by
  intro k hk
  have hv := Ends.inputs hd h hu hs hb hp hi hc k hk
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hg := sub_nonneg.mpr (abs_le.mp (C710.Symbol.step_abs_le h.finite hn k)).2
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 66384/10^6) hg),
    ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (ha.nonneg _ x) (weight_nonneg _ _)),
    ENNReal.ofReal_mul (by norm_num)]
  simp only [ENNReal.ofReal_mul (ha.nonneg _ _)]
  have hm (x) := mul_le_mul_left ((ha.positive 0 x).trans (diagram_le h p _ 0 x)) (w k x)
  apply (Finset.sum_le_sum (s := V) (fun x _ => hm x)).trans
  apply (ENNReal.sum_le_tsum _).trans
  unfold majorant
  rw [Ends.evaluate (even_lines h p).1]
  exact hv.both.trans (Ends.total_price _)

theorem BoxOrders.one_of_finite (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p)
    (hp : 1 ≤ z S p) (hi : z S p = 1 ∨ Inside S p) (hc : Common S)
    (ha : FiniteOrders h.finite p V a) :
    BoxRow S V (a 1) (Cost.C^2*Cost.r) Cost.first := by
  refine first_of_angular h (Ordinary.ready hd h hu hc hs hp hi) ha (fun k hk => ?_)
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  exact (ordinary_one_loss hd h hu hs hb hp hi hc ha k hk).trans
    (mul_le_mul_of_nonneg_right Ends.strict_price.le
      (sub_nonneg.mpr (abs_le.mp (C710.Symbol.step_abs_le h.finite hn k)).2))

end C710.HKS
