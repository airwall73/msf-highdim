module

public import MSF10.Defs

@[expose] public section


/-! The weighted diagrams of §1 and §4 of `msf_dimension_ten_lace-Dec6.tex`.

`V n l p` is `tau_p^{*n} * J^{*l}` and `W n l p` is `(|x|^2 tau_p) * tau_p^{*n} * J^{*l}`.
Only the definitions live here; the estimates are in `MSF10/Proof*.lean`. -/

noncomputable section

namespace MSF10

open MSF.Highdim
open WP2 (Site rad box)

/-- Squared Euclidean norm on the lattice, as a real number. -/
def normsq (z : Site dd) : ℝ := ∑ i : Fin dd, ((z i : ℝ)) ^ 2

/-- §1: `n`-fold convolution power of an arbitrary kernel. -/
def cpow (f : Site dd → ℝ) : ℕ → Site dd → ℝ
  | 0 => fun z => by classical exact if z = 0 then 1 else 0
  | n + 1 => conv (cpow f n) f

/-- §1: `V_{n,l}(p) = tau_p^{*n} * J^{*l}`. -/
def V (p : ℝ) (n l : ℕ) : Site dd → ℝ := conv (cpow (tau p) n) (Jpow l)

/-- §4: the weight `|x|^2 tau_p(x)`. -/
def w2 (p : ℝ) : Site dd → ℝ := fun z => normsq z * tau p z

/-- §1: `W_{n,l}(p) = (|x|^2 tau_p) * tau_p^{*n} * J^{*l}`. -/
def W (p : ℝ) (n l : ℕ) : Site dd → ℝ := conv (V p n l) (w2 p)

/-- §1: the value of a functional at the origin. -/
def at0 (f : Site dd → ℝ) : ℝ := f 0

end MSF10
