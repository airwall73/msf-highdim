module

public import Insertion.DirectedTail

@[expose] public section


/-! N29, lines 749–750 and 1571–1577. Take the lace-order limit in
FH (2.14)–(2.20) before expanding the inverse in conversion orders. -/
noncomputable section
namespace C710.NoBLE.Directed
open Orbit Numeric Finset Filter Topology

variable {p : unitInterval} {k : Wave} {b : Blocks} {q : ℝ}

abbrev Laces := Wave → ℕ → Blocks

/-- Entries of L include the alternating sign. The bounds at zero are
unchanged by taking norms. -/
def partialSum (L : Laces) (k : Wave) (n : ℕ) : Blocks where
  xi := ∑ j ∈ range n, (L k j).xi
  psi i := ∑ j ∈ range n, (L k j).psi i
  directed i := ∑ j ∈ range n, (L k j).directed i
  pi i a := ∑ j ∈ range n, (L k j).pi i a

def limit (L : Laces) (k : Wave) : Blocks where
  xi := ∑' j, (L k j).xi
  psi i := ∑' j, (L k j).psi i
  directed i := ∑' j, (L k j).directed i
  pi i a := ∑' j, (L k j).pi i a

/-- Open positive diagram comparisons, 1571–1577 (including orders 0,1). -/
structure Converges (L : Laces) : Prop where
  xi : ∀ k, Summable fun n => (L k n).xi
  psi : ∀ k i, Summable fun n => (L k n).psi i
  directed : ∀ k i, Summable fun n => (L k n).directed i
  pi : ∀ k i a, Summable fun n => (L k n).pi i a

def chi (p : unitInterval) := ∑' x, tau nnSteps p x

/-- Open finite FH comparisons at line 749. The discrepancy is charged
only to the last order. The incoming two-point functions are fixed by p. -/
structure FiniteLace (p : unitInterval) (L : Laces) : Prop where
  root : ∀ k n, 1 ≤ n →
    ‖fourier (tau nnSteps p) k - (1 + (partialSum L k (n+1)).xi +
      dot (source p (partialSum L k (n+1))) (incoming p k))‖ ≤
      mu p * chi p * mass (L 0 n).psi
  branch : ∀ k n, 1 ≤ n → ∀ i,
    ‖fourier (tau nnSteps p) k - (free p k (incoming p k) i +
      dot ((partialSum L k (n+1)).pi i) (incoming p k) +
      (partialSum L k (n+1)).directed i)‖ ≤ chi p * mass ((L 0 n).pi i)

variable {L : Laces}

theorem vanishes {f : ℕ → Vec} (h : ∀ i, Summable (fun n => f n i)) :
    Tendsto (fun n => mass (f n)) atTop (𝓝 0) := by
  simpa only [sum_const_zero,mass] using
    (tendsto_finsetSum univ fun i _ => (h i).norm.tendsto_atTop_zero)

theorem limit_eq {f : ℕ → ℂ} {g : ℕ → ℝ} {x y : ℂ}
    (hf : Tendsto f atTop (𝓝 y)) (hg : Tendsto g atTop (𝓝 0))
    (hh : ∀ n, 1 ≤ n → ‖x - f (n+1)‖ ≤ g n) : x = y := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub
    (hf.comp (tendsto_add_atTop_nat 1))).norm) hg ((eventually_ge_atTop 1).mono hh)

theorem FiniteLace.equations (h : FiniteLace p L) (hs : Converges L) (k : Wave) :
    Equations p k (limit L k) := by
  constructor
  · have ht := (vanishes (f := fun n => (L 0 n).psi) (hs.psi 0)).const_mul (mu p * chi p)
    rw [mul_zero] at ht
    refine limit_eq (f := fun n => 1 + (partialSum L k n).xi +
      dot (source p (partialSum L k n)) (incoming p k)) ?_ ht (h.root k)
    refine (tendsto_const_nhds.add (hs.xi k).hasSum.tendsto_sum_nat).add ?_
    exact tendsto_finsetSum univ fun i _ =>
      ((tendsto_const_nhds.add (hs.psi k i).hasSum.tendsto_sum_nat).const_mul
        (mu p:ℂ)).mul_const (incoming p k i)
  intro i
  have ht := (vanishes (f := fun n => (L 0 n).pi i) (hs.pi 0 i)).const_mul (chi p)
  rw [mul_zero] at ht
  refine limit_eq (f := fun n => free p k (incoming p k) i +
    dot ((partialSum L k n).pi i) (incoming p k) + (partialSum L k n).directed i)
    ?_ ht (fun n hn => h.branch k n hn i)
  refine (tendsto_const_nhds.add ?_).add (hs.directed k i).hasSum.tendsto_sum_nat
  exact tendsto_finsetSum univ fun a _ =>
    (hs.pi k i a).hasSum.tendsto_sum_nat.mul_const (incoming p k a)

end C710.NoBLE.Directed
