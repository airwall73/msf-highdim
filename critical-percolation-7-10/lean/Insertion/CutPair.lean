module

public import Insertion.CutSquare

@[expose] public section


/-! M21, lines 1577–1584. Second moment of a convolution with an even factor. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {f g : K} {m t a b : ℝ}

def pairWeight (f g : K) (z : Point × Point) :=
  |g.fn z.1| * (|f.fn z.2| * euclidean (z.2 + z.1)^2)

theorem pair_sum (hf : Charge f m t) (hs : Symmetric f) (hg : Charge g a b) :
    Summable (pairWeight f g) ∧ (∑' z, pairWeight f g z) ≤ t*a + m*b := by
  have hp (z) : 0 ≤ pairWeight f g z := by unfold pairWeight; positivity
  have ht := (g.sum.abs.mul_left t).add (hg.trace.moment.mul_left m)
  have he (y) : (∑' x, pairWeight f g (y,x)) ≤
      t * |g.fn y| + m * (|g.fn y| * euclidean y^2) := by
    change (∑' x, |g.fn y| * (|f.fn x| * euclidean (x+y)^2)) ≤ _
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (hf.shift hs y).2 (abs_nonneg _)).trans_eq (by ring)
  have hx := ht.of_nonneg_of_le (fun y => tsum_nonneg fun x => hp (y,x)) he
  have h := (summable_prod_of_nonneg hp).mpr ⟨fun y => (hf.shift hs y).1.mul_left |g.fn y|,hx⟩
  refine ⟨h,?_⟩
  rw [h.tsum_prod]
  apply (hx.tsum_le_tsum he ht).trans
  rw [(g.sum.abs.mul_left _).tsum_add (hg.trace.moment.mul_left _),tsum_mul_left,tsum_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left hg.size hf.nonneg.2)
    (mul_le_mul_of_nonneg_left hg.total hf.nonneg.1)

def parts : Point × Point ≃ Point × Point where
  toFun z := (z.2,z.1-z.2)
  invFun z := (z.2+z.1,z.1)
  left_inv z := by simp
  right_inv z := by simp

theorem Charge.prod (hg : Charge g a b) (hf : Charge f m t) (hs : Symmetric f) :
    Charge (g.prod f) (a*m) (b*m+a*t) := by
  have h := pair_sum hf hs hg
  have ht := h.1.comp_injective parts.injective
  refine ⟨(g.size_prod f).trans (mul_le_mul hg.size hf.size f.positive hg.nonneg.1),?_⟩
  intro s
  have hp (y : Point) : |(g.prod f).fn y| * euclidean y^2 ≤
      ∑' x, (pairWeight f g ∘ parts) (y,x) := by
    have hk := ((g.sum.norm.mul_norm f.sum.norm).of_norm.comp_injective
      (displacements 10).injective).prod_factor y
    have hu : |(g.prod f).fn y| ≤ ∑' x, |g.fn x| * |f.fn (y-x)| := by
      simpa only [Function.comp_apply,displacements,Equiv.coe_fn_mk,Real.norm_eq_abs,abs_mul]
        using! norm_tsum_le_tsum_norm hk.norm
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq ?_
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by simp [pairWeight,parts,mul_assoc]
  have ha := (sum_le_sum (s:=s) (fun y _ => hp y)).trans
    (ht.prod.sum_le_tsum s (fun y _ => tsum_nonneg fun x => by
      simp only [Function.comp_apply,pairWeight]; positivity))
  apply ha.trans
  rw [← ht.tsum_prod,Function.comp_def,parts.tsum_eq]
  exact h.2.trans_eq (by ring)

end Cut

end C710.NoBLE.Directed.Spatial
