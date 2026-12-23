module

public import Insertion.CutExit

@[expose] public section


/-! N29, line 749. Group histories by last bond and discharge the absolute remainder comparison. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

namespace Batch

variable {p : unitInterval} (b : Batch p)

theorem reorder {α : Type} {f : α → Index → ℝ}
    (h : Summable (Function.uncurry f)) :
    (∑' t : α × Index, f t.1 t.2) = ∑ i : Dir, ∑' u, ∑' a, ∑' C, f a (i,u,C) := by
  change (∑' t, Function.uncurry f t) = _
  rw [h.tsum_prod]
  simp only [Function.uncurry]
  rw [← h.tsum_comm]
  have hs : Summable (fun k : Index => ∑' a, f a k) := h.prod_symm.prod
  rw [hs.tsum_prod,tsum_fintype]
  refine sum_congr rfl fun i _ => ?_
  rw [(hs.prod_factor i).tsum_prod]
  refine tsum_congr fun u => ?_
  have ht : Summable (Function.uncurry (fun C a => f a (i,u,C))) := by
    let e := fun t : Cluster × α => (t.2,i,u,t.1)
    change Summable (Function.uncurry f ∘ e)
    apply h.comp_injective
    exact fun a b hab => Prod.ext (congrArg (fun k : α × Index => k.2.2.2) hab)
      (congrArg Prod.fst hab)
  exact ht.tsum_comm.symm

def charge (hp : p < pc nnSteps) (y : Point) (a : b.path) (k : Index) :=
  b.w a * P p (b.state a) k * tail hp y k

theorem charge_sum (hp : p < pc nnSteps) (y : Point) :
    Summable (Function.uncurry (b.charge hp y)) :=
  (b.grow hp).bounded (f:=fun t => tail hp y t.2)
    (fun _ => measureReal_nonneg) fun t => tail_le hp y t.2

theorem charge_eq (hp : p < pc nnSteps) (y : Point) :
    (∑' t : b.path × Index, b.charge hp y t.1 t.2) =
      (tensor (b.outputAt hp) (shifted hp)).fn y := by
  rw [reorder (b.charge_sum hp y)]
  change _ = ∑ i, ∑' u, b.exitAt i u * (shifted hp i).fn (y-u)
  simp only [exitAt,entry,charge,tail,tsum_mul_right,tsum_mul_left]
theorem last_le (hp : p < pc nnSteps) (y : Point) :
    (b.grow hp).rem y ≤ (tensor (b.outputAt hp) (shifted hp)).fn y := by
  rw [← b.charge_eq hp]
  exact ((b.grow hp).rem_sum y).tsum_le_tsum
    (fun t => mul_le_mul_of_nonneg_left (g_tail hp (b.state t.1) y t.2) ((b.grow hp).pos t))
    (b.charge_sum hp y)

theorem balance (hp : p < pc nnSteps) (y : Point) :
    b.rem y = b.stopAt y + (tensor (b.outputAt hp) (shifted hp)).fn y - (b.grow hp).rem y := by
  let f := Function.uncurry (b.charge hp y)
  let g := fun t : b.path × Index => b.w t.1 * P p (b.state t.1) t.2 * G p (after (b.state t.1) t.2) y
  have hf : Summable f := b.charge_sum hp y
  have hg : Summable g := (b.grow hp).rem_sum y
  have he : (∑' t, f t) - ∑' t, g t = b.rem y - b.stopAt y := by
    rw [← hf.tsum_sub hg,(hf.sub hg).tsum_prod,rem,stopAt,
      ← (b.rem_sum y).tsum_sub (b.stop_sum y)]
    refine tsum_congr fun a => ?_
    rw [← mul_sub]
    apply HasSum.tsum_eq
    refine ((one_step hp (b.state a) y).mul_left (b.w a)).congr_fun fun k => ?_
    simp only [f,g,Function.uncurry,charge,mul_sub,mul_assoc]
  rw [← b.charge_eq hp]
  change b.rem y = b.stopAt y + (∑' t, f t) - ∑' t, g t
  linarith

end Batch

end Cut

end C710.NoBLE.Directed.Spatial
