module

public import Insertion.LaceConversion

@[expose] public section


/-! N29, line 749 and FH (2.12)–(2.20). Bound the deleted-vertex convolution errors. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

open K
variable {p : unitInterval} (hp : p < pc nnSteps)

theorem restriction (p : unitInterval) (i : Dir) (x : Point) :
    restricted p i x ≤ tau nnSteps p x := by
  refine measureReal_mono ?_
  intro ω h
  exact Percolation.isUpperSet_openConn 0 x (show {a ∈ ω | edge i ∉ a} ⊆ ω from
    fun _ ha => ha.1) h

def base (hp : p < pc nnSteps) : K := ⟨tau nnSteps p,Bootstrap.nn_sum hp⟩

def deleted (hp : p < pc nnSteps) (i : Dir) : K :=
  ⟨restricted p i, (Bootstrap.nn_sum hp).of_nonneg_of_le (fun _ => measureReal_nonneg)
    (restriction p i)⟩

def shifted (hp : p < pc nnSteps) : Family := fun i => push (rev i) (deleted hp i)

theorem shifted_hat (k : Wave) : transform (shifted hp) k = incoming p k := by
  ext i : 1
  rw [transform,shifted,push_hat]
  rfl

def freeTerm (hp : p < pc nnSteps) (i : Dir) : K :=
  (push i (shifted hp i)).add (scale (mu p) (shifted hp (rev i)))

theorem free_hat (k : Wave) (i : Dir) :
    (freeTerm hp i).hat k = free p k (incoming p k) i := by
  rw [freeTerm,add_hat,push_hat,scale_hat,free,← shifted_hat hp]
  rfl

def absolute (f : K) : K := ⟨fun x => |f.fn x|,f.sum.abs⟩

/-- At a fixed lace order the sign is common across all positions. -/
def OneSign (f : K) := (∀ x, 0 ≤ f.fn x) ∨ (∀ x, f.fn x ≤ 0)

theorem sign_mass {f : K} (h : OneSign f) :
    ∑' x, |f.fn x| = ‖f.hat 0‖ := by
  rw [hat,fourier_zero,Complex.norm_real,Real.norm_eq_abs]
  rcases h with h|h
  · simp only [abs_of_nonneg (tsum_nonneg h),fun x => abs_of_nonneg (h x)]
  · simp only [abs_of_nonpos (tsum_nonpos h),fun x => abs_of_nonpos (h x),tsum_neg]

theorem sum_hat (f : K) : ∑' x, f.fn x = (f.hat 0).re := by
  rw [hat,fourier_zero,Complex.ofReal_re]

theorem shifted_sum (i : Dir) : ∑' x, (shifted hp i).fn x ≤ chi p := by
  have h : ∑' x, (shifted hp i).fn x = ∑' x, (deleted hp i).fn x :=
    (Equiv.subRight (edge (rev i))).tsum_eq (deleted hp i).fn
  rw [h]
  exact (deleted hp i).sum.tsum_le_tsum (restriction p i) (Bootstrap.nn_sum hp)

def majorant (hp : p < pc nnSteps) (f : Family) : K :=
  tensor (fun i => absolute (f i)) (shifted hp)

theorem majorant_sum {f : Family} (h : ∀ i, OneSign (f i)) :
    ∑' x, (majorant hp f).fn x ≤ chi p * mass (transform f 0) := by
  rw [sum_hat,majorant,tensor_hat,dot,Complex.re_sum,mass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [transform,hat,fourier_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  rw [mul_comm (∑' x, (absolute (f i)).fn x)]
  change _ * (∑' x, |(f i).fn x|) ≤ chi p * ‖((∑' x, (f i).fn x:ℝ):ℂ)‖
  rw [sign_mass (h i),hat,fourier_zero]
  exact mul_le_mul_of_nonneg_right (shifted_sum hp i) (norm_nonneg _)

theorem remainder_le (r w : K) (h : ∀ x, |r.fn x| ≤ w.fn x) (k : Wave) :
    ‖r.hat k‖ ≤ ∑' x, w.fn x :=
  (r.norm_le k).trans (r.sum.abs.tsum_le_tsum h w.sum)

end C710.NoBLE.Directed.Spatial
