module

public import Insertion.OrderTests

@[expose] public section


/-! Signed spatial prices for the numerator and the denominator,
lines 749–755, 789–792 and 1577–1592. -/
noncomputable section
namespace C710.NoBLE
open Orbit Criterion Lace Spectral Continuation Finset Symbol Filter Topology
variable {p : unitInterval} {u v : Orders} {B a S c e : ℝ} {g : ℕ → ℝ}

theorem positive_trace (hv : Absolute v B) (hc : Allowance g S)
    (h : ∀ n (s : Finset Point), ∑ x ∈ s, correction v a n x * euclidean x^2 ≤ g n) :
    ∃ (f : Point → ℝ) (A : ℝ), Isotropic f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, total v x + a * stepKernel nnSteps x ≤ f x) ∧
      (∀ t : Finset Point, ∑ x ∈ t, f x ≤ A) ∧
      ∀ t : Finset Point, ∑ x ∈ t, f x * euclidean x^2 ≤ S := by
  let w := fun x => total v x + a * stepKernel nnSteps x
  let f := fun x => max (w x) 0
  have hj : Summable (stepKernel nnSteps) := by
    apply summable_of_ne_finset_zero (s := nn.finite.toFinset)
    intro y hy
    exact Set.indicator_of_notMem (fun h => hy (nn.finite.mem_toFinset.mpr h)) _
  have hw : Summable w := hv.sum.prod_symm.prod.add (hj.mul_left a)
  have hf (x) : 0 ≤ f x := le_max_right _ _
  have hs : Summable f := hw.abs.of_nonneg_of_le hf fun x =>
    max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨f,∑' x, f x,?_,hf,fun _ => le_max_left _ _,
    fun t => hs.sum_le_tsum t (fun i _ => hf i),fun t => ?_⟩
  · intro σ ε x
    have he : total v (signedPerm σ ε x) = total v x :=
      tsum_congr (fun n => hv.symmetry n σ ε x)
    by_cases hx : x ∈ nnSteps <;> simp [f,w,he,stepKernel,Set.indicator,nn.invariant σ ε x,hx]
  · classical
    apply le_trans _ (signed_trace hv hc h (t.filter fun x => 0 ≤ w x))
    rw [sum_filter]
    apply sum_le_sum
    intro x _
    change max (w x) 0 * _ ≤ if 0 ≤ w x then w x * _ else 0
    split
    · rename_i hpos; rw [max_eq_left hpos]
    · rename_i hneg; rw [max_eq_right (le_of_not_ge hneg),zero_mul]

theorem Prices.floor (h : Prices p u v B a S c e) : c-e ≤ ∑' x, total u x := by
  have ha : HasSum (atom c) c := hasSum_ite_eq (0:Point) c
  have hu : Summable (total u) := h.phi.sum.prod_symm.prod
  have hs := hu.hasSum.sub ha
  have hle := (norm_tsum_le_tsum_norm hs.summable.norm)
  simp only [Real.norm_eq_abs,hs.tsum_eq] at hle
  have he := hle.trans (hs.summable.abs.tsum_le_of_sum_le h.radius)
  linarith [(abs_le.mp he).1]

/-- Finite expansion comparison with the remaining positive orders.
Lines 749–750, 793–795. Only convergence of the prices is needed. -/
def Truncations (p : unitInterval) (u v : Orders) (f : ℕ → ℝ) : Prop :=
  ∀ k, ∃ A : ℝ, ∀ n, ‖fourier (tau nnSteps p) k * (∑ i ∈ range n, fourier (v i) k) -
      ∑ i ∈ range n, fourier (u i) k‖ ≤ A * ((∑' i, f i) - ∑ i ∈ range n, f i)

theorem Truncations.residual (ht : Truncations p u v g) (hg : Summable g) :
    Residual p u v := by
  intro k
  obtain ⟨A,h⟩ := ht k
  refine ⟨_,?_,h⟩
  have hl := (tendsto_const_nhds (x := ∑' i, g i) |>.sub hg.hasSum.tendsto_sum_nat).const_mul A
  simpa only [sub_self,mul_zero] using hl

end C710.NoBLE
