module

public import Insertion.CutPair
public import Insertion.CutIsotropy

@[expose] public section


/-! M21, lines 1577–1584. Charge all directions together before using symmetry. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {f g : K} {a b m t : ℝ}

theorem Charge.weaken (hf : Charge f m t) (ha : m ≤ a) (hb : t ≤ b) :
    Charge f a b := ⟨hf.size.trans ha, fun s => (hf.trace s).trans hb⟩

theorem Charge.mono (hf : Charge f m t) (h : ∀ x, |g.fn x| ≤ |f.fn x|) :
    Charge g m t :=
  ⟨(g.sum.abs.tsum_le_tsum h f.sum.abs).trans hf.size,fun s =>
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)).trans (hf.trace s)⟩

theorem Charge.plus (hf : Charge f m t) (hg : Charge g a b) :
    Charge (f.add g) (m+a) (t+b) := by
  refine ⟨(K.triangle _ _).trans (add_le_add hf.size hg.size),fun s => ?_⟩
  apply le_trans _ (add_le_add (hf.trace s) (hg.trace s))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg _)

theorem Charge.smul (hf : Charge f m t) {c : ℝ} (hc : 0 ≤ c) :
    Charge (K.scale c f) (c*m) (c*t) := by
  refine ⟨?_,fun s => ?_⟩
  · rw [K.size_scale,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hf.size hc
  simpa only [K.scale,abs_mul,abs_of_nonneg hc,mul_assoc,mul_sum] using
    mul_le_mul_of_nonneg_left (hf.trace s) hc

theorem Charge.diff (hf : Charge f m t) (hg : Charge g a b) :
    Charge (f.sub g) (m+a) (t+b) := by
  refine ⟨(K.triangle_sub _ _).trans (add_le_add hf.size hg.size),fun s => ?_⟩
  apply le_trans _ (add_le_add (hf.trace s) (hg.trace s))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _)

def allDir (v : Family) : K := K.collect univ fun i => absolute (v i)

theorem all_pos (v : Family) (x : Point) : 0 ≤ (allDir v).fn x :=
  sum_nonneg (s:=univ) fun i _ => abs_nonneg ((v i).fn x)

theorem all_size {v : Family} (hv : ∀ i, Charge (v i) m t) :
    Charge (allDir v) (20*m) (20*t) := by
  constructor
  · apply (K.size_collect _ _).trans
    have hu (i) : (absolute (v i)).size ≤ m := by
      simpa [absolute,K.size] using (hv i).size
    apply (sum_le_sum (s:=univ) fun i _ => hu i).trans_eq
    norm_num [Dir]
  intro s
  simp only [fun y => abs_of_nonneg (all_pos v y)]
  simp only [allDir,K.collect,absolute,sum_mul]
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) fun i _ => (hv i).trace s).trans_eq
  norm_num [Dir]

theorem all_symmetric {v : Family} (hv : ∀ g : Motion, g.EqualV v v) :
    Symmetric (allDir v) := by
  let g := Motion.signed (Equiv.refl _) (fun _ => true)
  intro x
  change (∑ i, |(v i).fn (g.a x)|) = ∑ i, |(v i).fn x|
  rw [← Equiv.sum_comp g.dir]
  exact sum_congr rfl fun i _ => congrArg abs (hv g i x)

theorem conv_sum (f g : K) (x : Point) :
    Summable fun y => f.fn y * g.fn (x-y) :=
  ((f.sum.norm.mul_norm g.sum.norm).of_norm.comp_injective (displacements 10).injective).prod_factor x

theorem major {v w : Family} (hw : ∀ i x, |(w i).fn x| ≤ f.fn x) (x : Point) :
    |(tensor w v).fn x| ≤ (f.prod (allDir v)).fn x := by
  have hs := hasSum_sum (s:=univ) fun i _ => (conv_sum (w i) (v i) x).hasSum
  change |∑ i, ∑' y, (w i).fn y * (v i).fn (x-y)| ≤ _
  rw [← hs.tsum_eq]
  have hq := norm_tsum_le_tsum_norm hs.summable.norm
  simp only [Real.norm_eq_abs] at hq
  refine hq.trans (hs.summable.abs.tsum_le_tsum ?_ (conv_sum f (allDir v) x))
  intro y
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [allDir,K.collect,absolute,mul_sum,abs_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i y) (abs_nonneg _)

end Cut

end C710.NoBLE.Directed.Spatial
