module

public import Insertion.SpatialExpansion

@[expose] public section


/-! N29, line 749. Linearity of the spatial contraction on summable arrays. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

theorem tensor_line (f g h : Family) (a : ℝ) (y : Point)
    (he : ∀ i u, (f i).fn u = a * (g i).fn u) :
    (tensor f h).fn y = a * (tensor g h).fn y := by
  simp only [tensor,K.collect,K.prod,convolution,he,mul_assoc,tsum_mul_left,mul_sum]

theorem tensor_series (f h : Family) (g : ℕ → Family) (n : ℕ) (y : Point)
    (he : ∀ i u, (f i).fn u = ∑ m ∈ range n, (-1:ℝ)^m * (g m i).fn u) :
    (tensor f h).fn y = ∑ m ∈ range n, (-1:ℝ)^m * (tensor (g m) h).fn y := by
  have hs (m : ℕ) (i : Dir) :
      Summable fun u => (-1:ℝ)^m * (g m i).fn u * (h i).fn (y-u) := by
    have hs' := (((g m i).sum.mul_left ((-1:ℝ)^m)).norm.mul_norm (h i).sum.norm).of_norm
    exact (hs'.comp_injective (displacements 10).injective).prod_factor y
  simp only [tensor,K.collect,K.prod,convolution,he,sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s:=range n)]
  refine sum_congr rfl fun i _ => ?_
  have ht := hasSum_sum (s:=range n) fun m _ => (hs m i).hasSum
  rw [ht.tsum_eq]
  simp only [mul_assoc,tsum_mul_left]

end Cut

end C710.NoBLE.Directed.Spatial
