module

public import Insertion.MatrixTail

@[expose] public section


/-! INIT, N29 and P04, lines 576, 749–755, 784–795, 1571–1592.
Pass single-order estimates to joint sums and separate the leading atoms. -/
noncomputable section
namespace C710.NoBLE
open Orbit Criterion Lace Spectral Continuation Finset Symbol Filter Topology

variable {u v : Orders} {B a c e S : ℝ} {g : ℕ → ℝ}

theorem absolute_of_orders (hi : ∀ n, Isotropic (u n)) (hc : Allowance g B)
    (h : ∀ n (s : Finset Point), ∑ x ∈ s, bracket x^2 * |u n x| ≤ g n) :
    Absolute u B := by
  refine ⟨hi,fun s => ?_⟩
  have hp (n) : 0 ≤ g n := by simpa using h n ∅
  let t := s.image Prod.fst
  let w := s.image Prod.snd
  have ht : s ⊆ t ×ˢ w := fun i h =>
    mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg ht (by intros; positivity))
  rw [sum_product]
  exact (sum_le_sum (s := t) (fun n _ => h n w)).trans
    ((hc.sum.sum_le_tsum t (fun n _ => hp n)).trans hc.bound)

def center (u : Orders) (c : ℝ) (n : ℕ) (x : Point) :=
  u n x - if n = 0 then atom c x else 0

def correction (v : Orders) (a : ℝ) (n : ℕ) (x : Point) :=
  v n x + if n = 0 then a * stepKernel nnSteps x else 0

theorem radius_of_orders (hu : Absolute u B) (hc : Allowance g e)
    (h : ∀ n (s : Finset Point), ∑ x ∈ s, |center u c n x| ≤ g n) (s : Finset Point) :
    ∑ x ∈ s, |total u x - atom c x| ≤ e := by
  have hm (x) : HasSum (fun n => center u c n x) (total u x - atom c x) :=
    (hu.sum.prod_symm.prod_factor x).hasSum.sub (hasSum_ite_eq (0:ℕ) (atom c x))
  have hs := hasSum_sum (s := s) (f := fun x n => |center u c n x|)
    (fun x _ => (hm x).summable.abs.hasSum)
  have hl (x) : |total u x - atom c x| ≤ ∑' n, |center u c n x| := by
    simpa only [Real.norm_eq_abs,(hm x).tsum_eq] using
      norm_tsum_le_tsum_norm (hm x).summable.norm
  apply (sum_le_sum (s := s) (fun x _ => hl x)).trans
  rw [← hs.tsum_eq]
  exact (hs.summable.tsum_le_tsum (fun n => h n s) hc.sum).trans hc.bound

/-- Signed test on arbitrary finite sets, charged only to the unfavorable sign
in the denominator. No loss from the favorable sign at other sites. -/
theorem signed_trace (hv : Absolute v B) (hc : Allowance g S)
    (h : ∀ n (s : Finset Point), ∑ x ∈ s, correction v a n x * euclidean x^2 ≤ g n)
    (s : Finset Point) :
    ∑ x ∈ s, (total v x + a * stepKernel nnSteps x) * euclidean x^2 ≤ S := by
  have hm (x) : HasSum (fun n => correction v a n x) (total v x + a * stepKernel nnSteps x) :=
    (hv.sum.prod_symm.prod_factor x).hasSum.add
      (hasSum_ite_eq (0:ℕ) (a * stepKernel nnSteps x))
  have hs := hasSum_sum (s := s) (f := fun x n => correction v a n x * euclidean x^2)
    (fun x _ => (hm x).mul_right (euclidean x^2))
  rw [← hs.tsum_eq]
  exact (hs.summable.tsum_le_tsum (fun n => h n s) hc.sum).trans hc.bound

end C710.NoBLE
