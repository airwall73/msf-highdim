import MSF10.Statements
import MSF10.Claim20Arithmetic

/-! What the finiteness of the unweighted triangle does and does not give at criticality.

`plainTriangle pc < ∞` bounds the third convolution power of `tau pc` at every point. Taking the
`(x, x)` term of the triple sum shows that it bounds `tau pc` itself, so the unweighted supremum
`sup_x tau_{p_c}(x)` is finite for free. It gives nothing for `sup_x |x|^2 tau_{p_c}(x)`, which is what
the marked-diagram block of `claim20` needs; that is Hara v3 Lemma 1.9, and it is the one input
`claim20` does not take. -/

noncomputable section

namespace MSF10

open WP2 (Site)
open scoped Classical ENNReal Topology

open private econv from MSF10.OdeBlock
open private tau_root from MSF10.Subcritical
open private triangleWithLastLeg from MSF10.InputDefinitions
open private criticalSquareSup from MSF10.Statements

set_option maxHeartbeats 400000

/-- [PROVED] `plainTriangle` is the supremum of the `ENNReal` triple convolution. -/
theorem plainTriangle_eq_iSup_econv :
    BCHSS.plainTriangle pc = ⨆ a : Site dd,
      econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
        (ENNReal.ofReal ∘ tau pc) a := by
  rw [BCHSS.plainTriangle, triangleWithLastLeg]
  exact iSup_congr fun a => triangle_inner_eq pc (fun x => ENNReal.ofReal (tau pc x)) a

/-- [PROVED] The critical two-point function is bounded by `plainTriangle pc`: the `(x, x)` term of
the triple sum is `tau pc x` because `tau pc 0 = 1`. -/
theorem ofReal_tau_le_plainTriangle (x : Site dd) :
    ENNReal.ofReal (tau pc x) ≤ BCHSS.plainTriangle pc := by
  have h0 : ENNReal.ofReal (tau pc 0) = 1 := by
    simp only [tau_root]
    exact ENNReal.ofReal_one
  have hterm : ENNReal.ofReal (tau pc x)
      ≤ ∑' y : Site dd, ENNReal.ofReal (tau pc x) * ENNReal.ofReal (tau pc (y - x))
          * ENNReal.ofReal (tau pc (x - y)) := by
    have hx : ENNReal.ofReal (tau pc x) * ENNReal.ofReal (tau pc (x - x))
        * ENNReal.ofReal (tau pc (x - x)) = ENNReal.ofReal (tau pc x) := by
      simp only [sub_self, h0, mul_one]
    calc ENNReal.ofReal (tau pc x)
        = ENNReal.ofReal (tau pc x) * ENNReal.ofReal (tau pc (x - x))
            * ENNReal.ofReal (tau pc (x - x)) := hx.symm
      _ ≤ _ := ENNReal.le_tsum (f := fun y : Site dd => ENNReal.ofReal (tau pc x)
            * ENNReal.ofReal (tau pc (y - x)) * ENNReal.ofReal (tau pc (x - y))) x
  have hinner : (∑' y : Site dd, ENNReal.ofReal (tau pc x) * ENNReal.ofReal (tau pc (y - x))
        * ENNReal.ofReal (tau pc (x - y)))
      ≤ ∑' x' : Site dd, ∑' y : Site dd, ENNReal.ofReal (tau pc x')
          * ENNReal.ofReal (tau pc (y - x')) * ENNReal.ofReal (tau pc (x - y)) :=
    ENNReal.le_tsum (f := fun x' : Site dd => ∑' y : Site dd, ENNReal.ofReal (tau pc x')
      * ENNReal.ofReal (tau pc (y - x')) * ENNReal.ofReal (tau pc (x - y))) x
  have hconv : (∑' x' : Site dd, ∑' y : Site dd, ENNReal.ofReal (tau pc x')
      * ENNReal.ofReal (tau pc (y - x')) * ENNReal.ofReal (tau pc (x - y)))
      = econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
          (ENNReal.ofReal ∘ tau pc) x :=
    triangle_inner_eq pc (fun z => ENNReal.ofReal (tau pc z)) x
  refine le_trans (le_trans hterm hinner) ?_
  rw [hconv, plainTriangle_eq_iSup_econv]
  exact le_iSup (fun a => econv (econv (ENNReal.ofReal ∘ tau pc) (ENNReal.ofReal ∘ tau pc))
    (ENNReal.ofReal ∘ tau pc) a) x

/-- [PROVED] The last component of `claim20`'s weighted-diagram block: the product bound on
`Hara.hDiagram 2` turns into finiteness as soon as the three factors are finite. -/
theorem hDiagram_lt_top_of_le (hline : Hara.lineSup 2 < ⊤) (hplain : BCHSS.plainTriangle pc < ⊤)
    (hineq : Hara.hDiagram 2
      ≤ Hara.lineSup 2 * BCHSS.plainTriangle pc * criticalSquareSup)
    (hsq : criticalSquareSup < ⊤) : Hara.hDiagram 2 < ⊤ :=
  lt_of_le_of_lt hineq (ENNReal.mul_lt_top (ENNReal.mul_lt_top hline hplain) hsq)

end MSF10
