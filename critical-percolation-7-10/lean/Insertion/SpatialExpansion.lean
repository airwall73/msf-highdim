module

public import Insertion.LaceRemainder
public import Insertion.LaceSummation

@[expose] public section


/-! INIT and N29, lines 576, 749–750 and 1571–1592. From finite spatial remainders to truncations. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

open K
variable {p : unitInterval} {b : OrdersAt}

def rootError (hp : p < pc nnSteps) (b : OrdersAt) (n : ℕ) : K :=
  let B := stage b (n+1)
  (base hp).sub (((K.delta 1).add B.xi).add (tensor (lead p B) (shifted hp)))

def branchError (hp : p < pc nnSteps) (b : OrdersAt) (n : ℕ) (i : Dir) : K :=
  let B := stage b (n+1)
  (base hp).sub (((freeTerm hp i).add (tensor (B.pi i) (shifted hp))).add (B.directed i))

/-- Open finite expansion at line 749, FH (2.14)–(2.20).
The kernels carry their alternating order signs. These two inequalities
are entirely in position space and use only the last term as a majorant. -/
structure FiniteExpansion (hp : p < pc nnSteps) (b : OrdersAt) : Prop where
  psiSign : ∀ n i, OneSign ((b n).psi i)
  piSign : ∀ n i j, OneSign ((b n).pi i j)
  root : ∀ n ≥ 1, ∀ x, |(rootError hp b n).fn x| ≤
    mu p * (majorant hp (b n).psi).fn x
  branch : ∀ n ≥ 1, ∀ i x, |(branchError hp b n i).fn x| ≤
    (majorant hp ((b n).pi i)).fn x

theorem FiniteExpansion.transform_bound {hp : p < pc nnSteps}
    (h : FiniteExpansion hp b) : FiniteLace p (modes b) := by
  constructor
  · intro k n hn
    have ht := remainder_le (rootError hp b n) (scale (mu p) (majorant hp (b n).psi))
      (h.root n hn) k
    have hl := mul_le_mul_of_nonneg_left (majorant_sum hp (h.psiSign n)) (mu_range hp).1
    rw [← mul_assoc] at hl
    simp only [rootError,sub_hat,add_hat,delta_hat,Complex.ofReal_one,tensor_hat,lead_hat,
      shifted_hat,stage_hat] at ht
    have he : (∑' x, (scale (mu p) (majorant hp (b n).psi)).fn x) =
        mu p * ∑' x, (majorant hp (b n).psi).fn x := tsum_mul_left
    have hx : ((stage b (n+1)).xi).hat k = (partialSum (modes b) k (n+1)).xi :=
      congrArg Blocks.xi (stage_hat b k (n+1))
    rw [hx] at ht
    exact ht.trans (he.trans_le hl)
  intro k n hn i
  have ht := remainder_le (branchError hp b n i) (majorant hp ((b n).pi i)) (h.branch n hn i) k
  have he : transform ((stage b (n+1)).pi i) k = (partialSum (modes b) k (n+1)).pi i :=
    congrArg (fun u : Blocks => u.pi i) (stage_hat b k (n+1))
  have hd : ((stage b (n+1)).directed i).hat k = (partialSum (modes b) k (n+1)).directed i :=
    congrArg (fun u : Blocks => u.directed i) (stage_hat b k (n+1))
  simp only [branchError,sub_hat,add_hat,free_hat,tensor_hat,shifted_hat,he,hd] at ht
  exact ht.trans (majorant_sum hp (h.piSign n i))

variable {I : ℝ}

def U (h : Bounds p b I) : Orders := fun n => (numerator p h.full n).fn
def V (h : Bounds p b I) : Orders := fun n => (denominator p h.full n).fn

theorem U_hat (h : Bounds p b I) (k : Wave) (n : ℕ) :
    fourier (U h n) k = phi p k (limit (modes b) k) n := by
  rw [← h.full_hat]
  exact spatial_phi p k h.full n

theorem V_hat (h : Bounds p b I) (k : Wave) (n : ℕ) :
    fourier (V h n) k = den p k (limit (modes b) k) n := by
  rw [← h.full_hat]
  exact spatial_den p k h.full n

theorem remainder {hp : p < pc nnSteps} (h : Bounds p b I) (he : FiniteExpansion hp b) :
    Truncations p (U h) (V h) (fun n => ratio p I ^ n) := by
  obtain ⟨hl,hu,hb⟩ := h.diagrams.price hp
  exact truncations hp (he.transform_bound.equations h.diagrams.converges)
    ⟨hl,hu,hb,U_hat h,V_hat h⟩

end C710.NoBLE.Directed.Spatial
