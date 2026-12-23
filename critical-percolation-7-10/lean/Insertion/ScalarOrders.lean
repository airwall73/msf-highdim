module

public import Insertion.SignedOrders

@[expose] public section


/-! Scalar series for checking the spatial estimates in INIT and P04.
The two types of infinite sums in lines 1571–1592 are kept separate.
The power bound on B need not hold for the converted Φ and F orders. -/
noncomputable section
namespace C710.NoBLE
open Finset

/-- Rules for building a cost from a finite table, a diagram tail, the
geometric conversion in Appendix D or positive linear combinations. -/
inductive Computed : (ℕ → ℝ) → ℝ → Prop where
  | table {f : ℕ → ℝ} {b : ℝ} (n : ℕ) (stop : ∀ i, n ≤ i → f i = 0)
      (price : ∑ i ∈ range n, f i ≤ b) : Computed f b
  | matrix {f : ℕ → ℝ} {b : ℝ} (h : MatrixTest f b) : Computed f b
  | powers {r : ℝ} (lo : 0 ≤ r) (hi : r < 1) : Computed (fun i => r^i) (1-r)⁻¹
  | phi (d : Data) (lo : 0 ≤ d.q) (hi : d.q < 1) : Computed d.phiTerm d.phiCost
  | den (d : Data) (lo : 0 ≤ d.q) (hi : d.q < 1) : Computed d.fTerm d.fCost
  | add {f g : ℕ → ℝ} {b c : ℝ} (hf : Computed f b) (hg : Computed g c) :
      Computed (fun i => f i+g i) (b+c)
  | scale {f : ℕ → ℝ} {b t : ℝ} (ht : 0 ≤ t) (hf : Computed f b) :
      Computed (fun i => t*f i) (t*b)
  | raise {f : ℕ → ℝ} {b c : ℝ} (hf : Computed f b) (h : b ≤ c) : Computed f c

theorem Computed.allowance {f : ℕ → ℝ} {b : ℝ} (h : Computed f b) : Allowance f b := by
  induction h with
  | table n stop price =>
    rename_i f b
    have ht : HasSum f (∑ i ∈ range n, f i) := hasSum_sum_of_ne_finset_zero (s := range n)
      (fun i hi => stop i (le_of_not_gt (fun h => hi (mem_range.mpr h))))
    exact ⟨ht.summable,ht.tsum_eq.trans_le price⟩
  | matrix h => exact h.allowance
  | powers lo hi =>
    have ht := hasSum_geometric_of_lt_one lo hi
    exact ⟨ht.summable,ht.tsum_eq.le⟩
  | phi d lo hi => exact ⟨(d.phi_sum lo hi).summable,(d.phi_sum lo hi).tsum_eq.le⟩
  | den d lo hi => exact ⟨(d.f_sum lo hi).summable,(d.f_sum lo hi).tsum_eq.le⟩
  | add _ _ h k =>
    exact ⟨h.sum.add k.sum,(h.sum.tsum_add k.sum).trans_le (add_le_add h.bound k.bound)⟩
  | scale ht _ h =>
    exact ⟨h.sum.mul_left _,tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left h.bound ht)⟩
  | raise _ hb h => exact ⟨h.sum,h.bound.trans hb⟩

end C710.NoBLE
