module

public import Insertion.LaceConversion

@[expose] public section


/-! N29, lines 749–750 and 1571–1577. Sum physical lace terms in either order. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

open K

abbrev OrdersAt := ℕ → Coefficients

def stage (b : OrdersAt) (n : ℕ) : Coefficients where
  xi := collect (range n) fun i => (b i).xi
  psi a := collect (range n) fun i => (b i).psi a
  directed a := collect (range n) fun i => (b i).directed a
  pi a c := collect (range n) fun i => (b i).pi a c

def modes (b : OrdersAt) : Laces := fun k n => (b n).hat k

theorem stage_hat (b : OrdersAt) (k : Wave) (n : ℕ) :
    (stage b n).hat k = partialSum (modes b) k n := by
  unfold stage partialSum modes Coefficients.hat transform
  simp only [collect_hat]

/-- The order sign is included in the kernel. All entries are estimated
by absolute values in position space, lines 1571–1577. -/
def Bound (f : ℕ → K) (a : ℝ) :=
  ∃ g, Computed g a ∧ ∀ n, (∑' x, |(f n).fn x|) ≤ g n

variable {f : ℕ → K} {a : ℝ}

theorem Bound.paid (h : Bound f a) : Paid (fun k n => (f n).hat k) a := by
  obtain ⟨g,hg,hf⟩ := h
  exact ⟨g,hg,fun k n => ((f n).norm_le k).trans (hf n)⟩

theorem Bound.joint (h : Bound f a) : Summable fun b : ℕ × Point => (f b.1).fn b.2 := by
  obtain ⟨g,hg,hf⟩ := h
  apply Summable.of_abs
  refine (summable_prod_of_nonneg (fun b : ℕ × Point => abs_nonneg ((f b.1).fn b.2))).mpr ?_
  exact ⟨fun n => (f n).sum.abs,hg.allowance.sum.of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => abs_nonneg _) hf⟩

def summed (f : ℕ → K) (h : Summable fun b : ℕ × Point => (f b.1).fn b.2) : K :=
  ⟨fun x => ∑' n, (f n).fn x, h.prod_symm.prod⟩

theorem summed_hat (f : ℕ → K) (h : Summable fun b : ℕ × Point => (f b.1).fn b.2)
    (k : Wave) : (summed f h).hat k = ∑' n, (f n).hat k := by
  let g := fun n x => ((f n).fn x:ℂ)*character k x
  have hg : Summable (Function.uncurry g) := by
    refine Summable.of_norm_bounded h.norm fun b => ?_
    simp [Function.uncurry,g,character,Complex.norm_exp]
  have he (x : Point) : ∑' n, g n x = ((summed f h).fn x : ℂ)*character k x := by
    rw [show (∑' n, g n x) = (∑' n, ((f n).fn x : ℂ))*character k x from tsum_mul_right]
    simp only [summed,Complex.ofReal_tsum]
  unfold hat fourier
  simp_rw [← he]
  exact hg.tsum_comm

/-- Open spatial order prices, lines 1571–1577. -/
structure Bounds (p : unitInterval) (b : OrdersAt) (I : ℝ) : Prop where
  xi : ∃ a, Bound (fun n => (b n).xi) a
  psi : ∀ i, ∃ a, Bound (fun n => (b n).psi i) a
  directed : ∀ i, Bound (fun n => (b n).directed i) I
  pi : ∀ i j, Bound (fun n => (b n).pi i j) (p * I)
  small : 20 * (p:ℝ) * I < 1 - mu p

variable {p : unitInterval} {b : OrdersAt} {I : ℝ}

theorem Bounds.diagrams (h : Bounds p b I) : Diagrams p (modes b) I :=
  ⟨⟨_,h.xi.choose_spec.paid⟩,fun i => ⟨_,(h.psi i).choose_spec.paid⟩,
    fun i => (h.directed i).paid,fun i j => (h.pi i j).paid,h.small⟩

def Bounds.full (h : Bounds p b I) : Coefficients where
  xi := summed (fun n => (b n).xi) h.xi.choose_spec.joint
  psi i := summed (fun n => (b n).psi i) (h.psi i).choose_spec.joint
  directed i := summed (fun n => (b n).directed i) (h.directed i).joint
  pi i j := summed (fun n => (b n).pi i j) (h.pi i j).joint

theorem Bounds.full_hat (h : Bounds p b I) (k : Wave) :
    h.full.hat k = limit (modes b) k := by
  unfold full limit modes Coefficients.hat transform
  simp only [summed_hat]

end C710.NoBLE.Directed.Spatial
