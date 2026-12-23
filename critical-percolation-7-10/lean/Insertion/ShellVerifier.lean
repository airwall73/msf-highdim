module

public import Insertion.ShellPrice

@[expose] public section


/-! Q07, lines 1611–1638. Integer checks for a nonnegative potential
on the eleven possible support sizes. Each row packs eleven naturals.
The price for a face is charged at the designated support size only. -/
namespace C710.Shell

open ReturnCertificate

structure Sheet where
  D : ℕ
  rows : List ℕ
  tail : List Poly

namespace Sheet

def early (d : Sheet) (n i : ℕ) : ℕ :=
  (d.rows[n-1]?.getD 0 >>> (96*i)) % (2^96)

def Q (d : Sheet) (i : ℕ) : Poly := d.tail[i]?.getD ⟨0,0,0,0,0,0⟩

def row (d : Sheet) (m k l n i : ℕ) : Bool :=
  let a := (n+1)*((10-i)*d.early (n+1) (i+1) + i*d.early (n+1) (i-1))
  let b := 10*(n+i)*d.early n i
  if i = k then decide (a*divisor m n + 10*d.D*charge m k l n ≤ b*divisor m n)
  else decide (a ≤ b)

def left (d : Sheet) (N m k i : ℕ) : Poly :=
  let u := Poly.plus (Poly.scale (10-(i:ℤ)) (d.Q (i+1)).shift)
    (Poly.scale i (d.Q (i-1)).shift)
  if i = k then Poly.plus u (target N d.D (flat m k)) else u

def tailCheck (d : Sheet) (N m k i : ℕ) : Bool :=
  let u := d.Q i
  decide (0 ≤ u.p0 ∧ 0 ≤ u.p1 ∧ 0 ≤ u.p2 ∧ 0 ≤ u.p3 ∧ 0 ≤ u.p4 ∧ 0 ≤ u.p5) &&
    decide (check N ((N:ℤ)+i) (d.left N m k i) (Poly.scale 10 u))

def test (d : Sheet) (N m k l b : ℕ) : Bool :=
  allBefore (fun n => allBefore (d.row m k l (n+1)) 11) (N-1) &&
  allBefore (fun i => decide ((d.Q i).p0 = ((N:ℤ)^2)*d.early N i)) 12 &&
  allBefore (d.tailCheck N m k) 11 &&
  decide (1 < N ∧ 0 < d.D ∧ d.early 1 1 * 10^12 ≤ 6*d.D*Nat.choose 10 k*b)

end Sheet
end C710.Shell
