module

public import Mathlib
public import MSF.Highdim.Defs

@[expose] public section


/-! Objects of `msf_dimension_ten_lace-Dec6.tex`.

Section numbers refer to the Dec6 manuscript. This file fixes the vocabulary only: the
lattice, the simple random walk, its Green function, the two-point function and the
susceptibility. Estimates live in the `Proof*.lean` modules. -/

noncomputable section

namespace MSF10

open MSF.Highdim
open WP2 (Site rad box latticeConv)

/-- The dimension of the manuscript. -/
abbrev dd : ℕ := 10

/-- §1: the critical probability of nearest-neighbour bond percolation on `Z^10`. -/
def pc : ℝ := (spreadPc dd 1 : ℝ)

/-- §1: the two-point function `tau_p(x)`. -/
def tau (p : ℝ) (x : Site dd) : ℝ :=
  (spreadLaw dd 1).real {ω | x ∈ spreadCluster ω p (0 : Site dd)}

/-- §1: the susceptibility `chi(p) = sum_x tau_p(x)`. -/
def chi (p : ℝ) : ℝ := ∑' x : Site dd, tau p x

/-- §1: the simple random walk step distribution on `Z^10`. -/
def J (z : Site dd) : ℝ := by
  classical
  exact if spreadAdj (d := dd) 1 (0 : Site dd) z then (1 / 20 : ℝ) else 0

/-- §1: convolution on the lattice. -/
def conv (f g : Site dd → ℝ) : Site dd → ℝ := fun z => ∑' x : Site dd, f (z - x) * g x

/-- §1: the `n`-fold convolution power of `J`. -/
def Jpow : ℕ → Site dd → ℝ
  | 0 => fun z => by classical exact if z = 0 then 1 else 0
  | n + 1 => conv (Jpow n) J

/-- §1: the Green function `G = sum_n J^{*n}`; pointwise finite because `d = 10 > 2`. -/
def G (z : Site dd) : ℝ := ∑' n : ℕ, Jpow n z

/-- §1: `alpha = 18/19`. -/
def alpha : ℝ := 18 / 19

end MSF10
