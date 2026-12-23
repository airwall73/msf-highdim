module

public import Insertion.LaceKernel

@[expose] public section


/-! N29, lines 749–750, 1577–1592. Spatial convolution formulas for every conversion order. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

abbrev Family := Dir → K

structure Coefficients where
  xi : K
  psi : Family
  directed : Family
  pi : Dir → Family

def transform (f : Family) (k : Wave) : Vec := fun i => (f i).hat k

def Coefficients.hat (b : Coefficients) (k : Wave) : Blocks where
  xi := b.xi.hat k
  psi := transform b.psi k
  directed := transform b.directed k
  pi i := transform (b.pi i) k

def tensor (f g : Family) := K.collect univ fun i => (f i).prod (g i)
def lead (p : unitInterval) (b : Coefficients) : Family :=
  fun i => K.scale (mu p) ((K.delta 1).add (b.psi i))
def sourceVector : Family := fun _ => K.delta 1
def inverse (p : unitInterval) (f : Family) : Family :=
  fun i => K.scale ((1-mu p^2)⁻¹)
    ((K.push (rev i) (f i)).sub (K.scale (mu p) (f (rev i))))
def step (p : unitInterval) (b : Coefficients) (f : Family) : Family :=
  inverse p fun i => K.scale (-1) (tensor (b.pi i) f)
def output (p : unitInterval) (b : Coefficients) (n : ℕ) (f : Family) :=
  tensor (lead p b) ((step p b)^[n] (inverse p f))

/-- Spatial Φ and 1−F. The unit atom is paid just once in each series. -/
def numerator (p : unitInterval) (b : Coefficients) (n : ℕ) : K :=
  (if n = 0 then (K.delta 1).add b.xi else K.delta 0).sub (output p b n b.directed)
def denominator (p : unitInterval) (b : Coefficients) (n : ℕ) : K :=
  (if n = 0 then K.delta 1 else K.delta 0).sub (output p b n sourceVector)

open K
variable (p : unitInterval) (k : Wave) (b : Coefficients) (f g : Family)

theorem tensor_hat : (tensor f g).hat k = dot (transform f k) (transform g k) := by
  simp only [tensor,collect_hat,prod_hat,dot,transform]

theorem lead_hat : transform (lead p b) k = source p (b.hat k) := by
  ext i : 1
  simp [transform,lead,scale_hat,add_hat,delta_hat,source,Coefficients.hat]

theorem inverse_hat : transform (inverse p f) k = invert p k (transform f k) := by
  ext i : 1
  simp only [transform,inverse,scale_hat,sub_hat,push_hat,invert,Complex.ofReal_inv,
    Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one,div_eq_mul_inv]
  ring

theorem step_hat : transform (step p b f) k = transfer p k (b.hat k) (transform f k) := by
  rw [step,inverse_hat,transfer]
  congr 1
  ext i : 1
  simp only [transform,scale_hat,tensor_hat,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,
    one_mul,Coefficients.hat]

theorem iter_hat (n : ℕ) :
    transform ((step p b)^[n] f) k = (transfer p k (b.hat k))^[n] (transform f k) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step_hat,ih]

theorem output_hat (n : ℕ) :
    (output p b n f).hat k = block p k (b.hat k) n (invert p k (transform f k)) := by
  rw [output,tensor_hat,iter_hat,inverse_hat,lead_hat,block]

theorem spatial_phi (n : ℕ) :
    (numerator p b n).hat k = phi p k (b.hat k) n := by
  rw [numerator,sub_hat,output_hat,phi]
  split <;> simp only [delta_hat,add_hat,Complex.ofReal_one,Complex.ofReal_zero] <;> rfl

theorem spatial_den (n : ℕ) :
    (denominator p b n).hat k = den p k (b.hat k) n := by
  have he : transform sourceVector k = one := by
    ext i : 1
    simp [transform,sourceVector,delta_hat,one]
  rw [denominator,sub_hat,output_hat,he,den]
  split <;> simp only [delta_hat,Complex.ofReal_one,Complex.ofReal_zero]

end C710.NoBLE.Directed.Spatial
