module

public import Insertion.DirectedSystem

@[expose] public section


/-! N29, lines 749–750 and 1577–1584. Exact error at any finite conversion order. -/
noncomputable section
namespace C710.NoBLE.Directed
open Orbit Numeric Finset Filter Topology

variable {p : unitInterval} {k : Wave} {b : Blocks} {q : ℝ}

theorem dot_comb (u v w z : Vec) (t : ℂ) :
    dot u (t • v - w + z) = t * dot u v - dot u w + dot u z := by
  simp only [dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem transfer_comb (p : unitInterval) (k : Wave) (b : Blocks) (u v w : Vec) (t : ℂ) :
    transfer p k b (t • u - v + w) =
      t • transfer p k b u - transfer p k b v + transfer p k b w := by
  ext i : 1
  simp only [transfer,invert,dot_comb,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def block (p : unitInterval) (k : Wave) (b : Blocks) (n : ℕ) (v : Vec) :=
  dot (source p b) ((transfer p k b)^[n] v)

theorem block_comb (p : unitInterval) (k : Wave) (b : Blocks) (n : ℕ) (u v w : Vec) (t : ℂ) :
    block p k b n (t • u - v + w) =
      t * block p k b n u - block p k b n v + block p k b n w := by
  induction n generalizing u v w with
  | zero => exact dot_comb _ _ _ _ _
  | succ n ih =>
    simp only [block,Function.iterate_succ_apply,transfer_comb]
    exact ih _ _ _

def phi (p : unitInterval) (k : Wave) (b : Blocks) (n : ℕ) :=
  (if n = 0 then 1+b.xi else 0) - block p k b n (invert p k b.directed)
def den (p : unitInterval) (k : Wave) (b : Blocks) (n : ℕ) :=
  (if n = 0 then 1 else 0) - block p k b n (invert p k one)

theorem Equations.telescope (h : Equations p k b) (hp : p < pc nnSteps) (n : ℕ) :
    fourier (tau nnSteps p) k * (∑ i ∈ range (n+1), den p k b i) -
      ∑ i ∈ range (n+1), phi p k b i = block p k b (n+1) (incoming p k) := by
  have step (i : ℕ) : block p k b i (incoming p k) =
      fourier (tau nnSteps p) k * block p k b i (invert p k one) -
      block p k b i (invert p k b.directed) + block p k b (i+1) (incoming p k) := by
    conv => lhs; rw [h.recursion hp,block_comb]
    rw [show block p k b (i+1) (incoming p k) =
        block p k b i (transfer p k b (incoming p k)) from rfl]
  induction n with
  | zero =>
    have e : fourier (tau nnSteps p) k = 1 + b.xi + block p k b 0 (incoming p k) := h.root
    simp only [zero_add,sum_range_one,den,phi,ite_true]
    linear_combination e + step 0
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (phi p k b),den,phi,ite_eq_right (Nat.succ_ne_zero n),
      ite_eq_right (Nat.succ_ne_zero n)]
    linear_combination ih + step (n+1)

end C710.NoBLE.Directed
