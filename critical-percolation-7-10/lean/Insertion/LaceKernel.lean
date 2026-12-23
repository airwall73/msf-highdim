module

public import Insertion.DirectedChecks

@[expose] public section


/-! N29, line 749. Spatial kernels for the two finite FH equations and the inverse series. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

structure K where
  fn : Point → ℝ
  sum : Summable fn

namespace K

def hat (f : K) := fourier f.fn

def delta (c : ℝ) : K := ⟨atom c,(hasSum_ite_eq (0:Point) c).summable⟩
def add (f g : K) : K := ⟨fun x => f.fn x + g.fn x,f.sum.add g.sum⟩
def sub (f g : K) : K := ⟨fun x => f.fn x - g.fn x,f.sum.sub g.sum⟩
def scale (c : ℝ) (f : K) : K := ⟨fun x => c*f.fn x,f.sum.mul_left c⟩
def prod (f g : K) : K := ⟨convolution f.fn g.fn,convolution_sum f.sum g.sum⟩
def push (i : Dir) (f : K) : K := ⟨fun x => f.fn (x-edge i),
  (Equiv.subRight (edge i)).summable_iff.mpr f.sum⟩
def collect {α : Type} (s : Finset α) (F : α → K) : K :=
  ⟨fun x => ∑ i ∈ s, (F i).fn x,summable_sum fun i _ => (F i).sum⟩

variable (f g : K) (k : Wave) (c : ℝ)

theorem delta_hat : (delta c).hat k = (c:ℂ) := by
  simp [hat,delta,fourier,atom,apply_ite Complex.ofReal,ite_mul,character]

theorem add_hat : (f.add g).hat k = f.hat k + g.hat k := by
  simp only [hat,add,fourier,Complex.ofReal_add,add_mul]
  exact (summable_series f.sum k).tsum_add (summable_series g.sum k)

theorem sub_hat : (f.sub g).hat k = f.hat k - g.hat k := by
  simp only [hat,sub,fourier,Complex.ofReal_sub,sub_mul]
  exact (summable_series f.sum k).tsum_sub (summable_series g.sum k)

theorem scale_hat : (scale c f).hat k = (c:ℂ)*f.hat k := by
  simp only [hat,scale,fourier,Complex.ofReal_mul,mul_assoc,tsum_mul_left]

theorem prod_hat : (f.prod g).hat k = f.hat k * g.hat k := convolution_eq f.sum g.sum k

theorem collect_hat {α : Type} (s : Finset α) (F : α → K) :
    (collect s F).hat k = ∑ i ∈ s, (F i).hat k := by
  have hh := hasSum_sum (s := s) fun i _ => (summable_series (F i).sum k).hasSum
  simp only [hat,collect,fourier,Complex.ofReal_sum,sum_mul]
  exact hh.tsum_eq

theorem push_hat (i : Dir) : (push i f).hat k = wave k i * f.hat k := by
  have ht := (Equiv.subRight (edge i)).hasSum_iff.mpr (summable_series f.sum k).hasSum
  have h : HasSum (fun x => (f.fn (x-edge i) : ℂ) * character k x)
      (wave k i * f.hat k) := by
    refine (ht.mul_left (character k (edge i))).congr_fun ?_
    intro x
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [mul_left_comm, character, character, character, ← Complex.exp_add]
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib, Complex.ofReal_sub]
    congr 2
    ring
  exact h.tsum_eq

theorem norm_le : ‖f.hat k‖ ≤ ∑' x, |f.fn x| := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Deconvolution.HY.unit_mode,mul_one]
    using! norm_tsum_le_tsum_norm (summable_series f.sum k).norm

end K

end C710.NoBLE.Directed.Spatial
