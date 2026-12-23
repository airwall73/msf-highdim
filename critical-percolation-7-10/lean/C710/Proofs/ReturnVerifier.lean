module

public import C710.Proofs.ReturnPolynomial

@[expose] public section


/-! A finite verifier for the five inverse-coefficient estimates, lines 842–844. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

/-- The weights are attached to the quadratic, cubic and fourth Green
powers. The factor of six is absorbed into the integer weights. Each
packed prefix row contains eleven signed integers in offset binary. -/
structure Book where
  a : ℤ
  b : ℤ
  c : ℤ
  rows : List ℕ
  tail : List Poly

def allBefore (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allBefore p n && p n

theorem read {p : ℕ → Bool} (h : allBefore p n = true) (hk : k < n) : p k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases he : k = n
    · exact he ▸ hy
    exact ih hx (by omega)

namespace Book

def early (d : Book) (n k : ℕ) : ℤ :=
  if k < 11 then (((d.rows[n-1]?.getD 0 >>> (128*k)) % (2^128) : ℕ) : ℤ) - 2^127 else 0

def Q (d : Book) (k : ℕ) : Poly := d.tail[k]?.getD ⟨0,0,0,0,0,0⟩

def weight (d : Book) (n : ℕ) : ℤ :=
  d.a*(n+1:ℤ) + d.b*(n+1:ℤ)*(n+2) + d.c*(n+1:ℤ)*(n+2)*(n+3)

def rowTest (d : Book) (n k : ℕ) : Bool := decide (
  (n+1:ℤ)*((10-(k:ℤ))*d.early (n+1) (k+1) + k*d.early (n+1) (k-1)) +
    (if k = 0 then 10*d.weight n else 0) ≤ 10*((n:ℤ)+k)*d.early n k)

def leftPoly (d : Book) (k : ℕ) : Poly :=
  let u := Poly.plus (Poly.scale (10-(k:ℤ)) (d.Q (k+1)).shift)
    (Poly.scale k (d.Q (k-1)).shift)
  if k = 0 then Poly.plus u (Poly.target d.a d.b d.c) else u

def tailTest (d : Book) (k : ℕ) : Bool :=
  decide (Poly.check (128+k) (d.leftPoly k) (Poly.scale 10 (d.Q k)))

def test (d : Book) : Bool :=
  allBefore (fun t => allBefore (d.rowTest (t+1)) 11) 127 &&
  allBefore (fun k => decide ((d.Q k).p0 = 128^2*d.early 128 k)) 12 &&
  allBefore d.tailTest 11

def U (d : Book) (n k : ℕ) : ℝ :=
  if n < 128 then d.early n k else (d.Q k).atReal ((n:ℝ)-128)/(n:ℝ)^2

variable {d : Book}

theorem weight_real (d : Book) (n : ℕ) :
    (d.weight n : ℝ) = price d.a d.b d.c n := by
  unfold weight price
  push_cast
  rfl

theorem prefix_eq (h : d.test = true) (hn : n ≤ 128) (hk : k ≤ 11) :
    d.U n k = d.early n k := by
  rcases hn.eq_or_lt with rfl|ht
  · simp only [test,Bool.and_eq_true] at h
    have hh := of_decide_eq_true (read h.1.2 (show k < 12 by omega))
    have he : ((d.Q k).p0:ℝ) = 128^2*(d.early 128 k:ℝ) := by exact_mod_cast hh
    norm_num [U,Poly.atReal,he]
  rw [U,ite_eq_left ht]

theorem before (h : d.test = true) (hn : 1 ≤ n) (hn' : n < 128) (hk : k ≤ 10) :
    next d.U n k + (if k = 0 then price d.a d.b d.c n else 0) ≤ ((n:ℝ)+k)*d.U n k := by
  have hh := h
  simp only [test,Bool.and_eq_true] at hh
  have ht := read hh.1.1 (show n-1 < 127 by omega)
  rw [Nat.sub_add_cancel hn] at ht
  have hr := read ht (show k < 11 by omega)
  unfold rowTest at hr
  have he : (n+1:ℝ)*((10-(k:ℝ))*d.early (n+1) (k+1) + k*d.early (n+1) (k-1)) +
      (if k = 0 then 10*(d.weight n:ℝ) else 0) ≤ 10*((n:ℝ)+k)*d.early n k := by
    exact_mod_cast (of_decide_eq_true hr)
  rw [weight_real] at he
  rw [next,prefix_eq h (n := n+1) (k := k+1) (by omega) (by omega),
    prefix_eq h (n := n+1) (k := k-1) (by omega) (by omega),prefix_eq h (k := k) hn'.le (by omega)]
  split_ifs at * <;> linarith

end Book
end C710.ReturnCertificate
