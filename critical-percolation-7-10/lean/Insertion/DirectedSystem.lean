module

public import Insertion.Limits13

@[expose] public section


/-! INIT, N29, P04, lines 576, 749–755 and 1577–1584.
Directed Fourier equations (FH, Prop. 2.1). The incoming vector includes
the shift by minus the direction, so the free inverse is (D* − μJ)/(1−μ²). -/
noncomputable section
namespace C710.NoBLE.Directed
open Orbit Numeric Finset MeasureTheory

abbrev Dir := Bool × Fin 10
abbrev Vec := Dir → ℂ
def rev (i : Dir) : Dir := (!i.1,i.2)
def edge (i : Dir) : Point := Pi.single i.2 (if i.1 then -1 else 1)
def wave (k : Wave) (i : Dir) := character k (edge i)

@[simp] theorem twice (i : Dir) : rev (rev i) = i := by simp [rev]
@[simp] theorem opposite (i : Dir) : edge (rev i) = -edge i := by
  rcases i with ⟨b,i⟩
  cases b <;> ext j <;> by_cases h : j = i <;> simp [edge,rev,h]

@[simp] theorem unit (k : Wave) (i : Dir) : ‖wave k i‖ = 1 :=
  Deconvolution.HY.unit_mode k _

@[simp] theorem cancel (k : Wave) (i : Dir) : wave k (rev i) * wave k i = 1 := by
  simp [wave,character,← Complex.exp_add,sum_neg_distrib]

/-- Deleted vertex in FH (2.12)–(2.13). -/
def restricted (p : unitInterval) (i : Dir) (x : Point) : ℝ :=
  (bondLaw nnSteps p).real {ω | {b ∈ ω | edge i ∉ b} ∈ connection 0 x}

def incoming (p : unitInterval) (k : Wave) : Vec :=
  fun i => wave k (rev i) * fourier (restricted p i) k

theorem mu_range {p : unitInterval} (hp : p < pc nnSteps) :
    0 ≤ mu p ∧ mu p < 1 := by
  have h : (p : ℝ) < 1 := lt_of_lt_of_le hp (pc nnSteps).property.2
  refine ⟨mul_nonneg p.property.1 (div_nonneg measureReal_nonneg measureReal_nonneg),
    lt_of_le_of_lt (mul_le_of_le_one_right p.property.1 ?_) h⟩
  by_cases he : (bondLaw nnSteps p).real firstBondVacant = 0
  · simp [he]
  apply (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm he))).mpr
  exact measureReal_mono Set.inter_subset_left

structure Blocks where
  xi : ℂ
  psi : Vec
  directed : Vec
  pi : Dir → Vec

def dot (u v : Vec) := ∑ i, u i * v i
def source (p : unitInterval) (b : Blocks) : Vec := fun i => mu p * (1+b.psi i)
def one : Vec := fun _ => 1
def free (p : unitInterval) (k : Wave) (v : Vec) : Vec :=
  fun i => wave k i * v i + mu p * v (rev i)
def invert (p : unitInterval) (k : Wave) (v : Vec) : Vec :=
  fun i => (wave k (rev i) * v i - mu p * v (rev i)) / (1 - (mu p:ℂ)^2)
def transfer (p : unitInterval) (k : Wave) (b : Blocks) (v : Vec) :=
  invert p k (fun i => -dot (b.pi i) v)

variable {p : unitInterval} {k : Wave} {b : Blocks}

theorem invert_free (hp : p < pc nnSteps) (k : Wave) (v : Vec) :
    invert p k (free p k v) = v := by
  obtain ⟨hl,hu⟩ := mu_range hp
  have h : 1 - (mu p:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1:ℝ) - mu p ^ 2 ≠ 0 by nlinarith)
  ext i : 1
  rw [invert,div_eq_iff h]
  simp only [free,twice,mul_add,← mul_assoc,cancel]
  ring

/-- The two limiting identities at 749–750, before solving the system. -/
structure Equations (p : unitInterval) (k : Wave) (b : Blocks) : Prop where
  root : fourier (tau nnSteps p) k = 1 + b.xi + dot (source p b) (incoming p k)
  branch : ∀ i, fourier (tau nnSteps p) k = free p k (incoming p k) i +
    dot (b.pi i) (incoming p k) + b.directed i

theorem Equations.recursion (h : Equations p k b) (hp : p < pc nnSteps) :
    incoming p k = fourier (tau nnSteps p) k • invert p k one -
      invert p k b.directed + transfer p k b (incoming p k) := by
  conv => lhs; rw [← invert_free hp k (incoming p k)]
  ext i : 1
  have he (a) : free p k (incoming p k) a = fourier (tau nnSteps p) k -
      dot (b.pi a) (incoming p k) - b.directed a := by
    linear_combination -(h.branch a)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,transfer,invert,one,he]
  ring

end C710.NoBLE.Directed
