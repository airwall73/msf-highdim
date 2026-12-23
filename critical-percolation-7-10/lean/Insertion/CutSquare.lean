module

public import Insertion.CutMoment

@[expose] public section


/-! M21, lines 1577–1584. Cancellation of the cross term in a displacement average. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

structure Charge (f : K) (m t : ℝ) : Prop where
  size : f.size ≤ m
  trace : TraceCost f.fn t

def Symmetric (f : K) := ∀ x, f.fn (-x) = f.fn x

variable {f g : K} {m t a b : ℝ}

theorem parallelogram (x y : Point) :
    euclidean (x+y)^2 + euclidean (-x+y)^2 =
      2 * (euclidean x^2 + euclidean y^2) := by
  simp only [euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Pi.add_apply,Pi.neg_apply,Int.cast_add,Int.cast_neg,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Charge.total (hf : Charge f m t) :
    (∑' x, |f.fn x| * euclidean x^2) ≤ t :=
  hf.trace.moment.tsum_le_of_sum_le hf.trace

theorem Charge.nonneg (hf : Charge f m t) : 0 ≤ m ∧ 0 ≤ t :=
  ⟨f.positive.trans hf.size,by simpa using hf.trace ∅⟩

theorem Charge.shift (hf : Charge f m t) (hs : Symmetric f) (y : Point) :
    Summable (fun x => |f.fn x| * euclidean (x+y)^2) ∧
      (∑' x, |f.fn x| * euclidean (x+y)^2) ≤ t + m*euclidean y^2 := by
  let d := fun x => |f.fn x| * euclidean (x+y)^2
  let e := fun x => |f.fn x| * euclidean x^2 + |f.fn x| * euclidean y^2
  have he : Summable e := hf.trace.moment.add (f.sum.abs.mul_right _)
  have hm (x) : d x + d (-x) = 2 * e x := by
    dsimp [d,e]
    rw [hs,← mul_add,parallelogram]
    ring
  have hd : Summable d := (he.mul_left (2:ℝ)).of_nonneg_of_le
    (fun x => by unfold d; positivity)
    fun x => (le_add_of_nonneg_right (show 0 ≤ d (-x) by unfold d; positivity)).trans_eq (hm x)
  refine ⟨hd,?_⟩
  have hk := (Equiv.neg Point).summable_iff.mpr hd
  have hv : (∑' x, d x) + (∑' x, d x) = 2 * ∑' x, e x := by
    calc
      _ = ∑' x, (d x + d (-x)) := by
        have ht := hd.tsum_add hk
        simp only [Function.comp_apply] at ht
        rw [(Equiv.neg Point).tsum_eq d] at ht
        exact ht.symm
      _ = _ := (tsum_congr hm).trans tsum_mul_left
  have hu : ∑' x, e x ≤ t + m*euclidean y^2 := by
    unfold e
    rw [hf.trace.moment.tsum_add (f.sum.abs.mul_right _),tsum_mul_right]
    exact add_le_add hf.total (mul_le_mul_of_nonneg_right hf.size (sq_nonneg _))
  change (∑' x, d x) ≤ _
  linarith

end Cut

end C710.NoBLE.Directed.Spatial
