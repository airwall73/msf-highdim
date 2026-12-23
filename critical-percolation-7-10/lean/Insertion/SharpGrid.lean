module

public import Insertion.SharpPoly

@[expose] public section


/-! N25, lines 733–746 and 842–844. Signed 352-bit prefix rows and degree-15 tails. -/
noncomputable section
namespace C710.ReturnCertificate.Sharp
open Filter Topology Finset Orbit

structure Grid where
  h : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  rows : List ℕ
  tail : List P.Coeff

namespace Grid

def early (d : Grid) (n k : ℕ) : ℤ :=
  if k < 11 then (((d.rows[n-1]?.getD 0 >>> (352*k)) % (2^352) : ℕ) : ℤ) - 2^351 else 0

def Q (d : Grid) (k : ℕ) : P.Coeff := d.tail[k]?.getD []

def weight (d : Grid) (n : ℕ) : ℤ :=
  d.h + (d.a*(n+1:ℤ) + d.b*(n+1:ℤ)*(n+2) + d.c*(n+1:ℤ)*(n+2)*(n+3))

def rowTest (d : Grid) (n k : ℕ) : Bool := decide (
  (n+1:ℤ)*((10-(k:ℤ))*d.early (n+1) (k+1) + k*d.early (n+1) (k-1)) +
    (if k = 0 then 10*d.weight n else 0) ≤ 10*((n:ℤ)+k)*d.early n k)


open P

def target (d : Grid) : Coeff :=
  add [d.h] (add (add (scale d.a [641,1]) (scale d.b (mul [641,1] [642,1])))
    (scale d.c (mul (mul [641,1] [642,1]) [643,1])))

def left (d : Grid) (k : ℕ) : Coeff :=
  mul (pow [640,1] 12) (add
    (add (scale (10-(k:ℤ)) (shift (d.Q (k+1)))) (scale k (shift (d.Q (k-1)))))
    (if k = 0 then scale 10 (mul (pow [641,1] 11) d.target) else []))

def right (d : Grid) (k : ℕ) : Coeff :=
  scale 10 (mul [640+k,1] (mul (pow [641,1] 11) (d.Q k)))

def earlyTest (d : Grid) := allBefore (fun t => allBefore (d.rowTest (t+1)) 11) 639
def ends (d : Grid) := allBefore (fun k => decide ((d.Q k).headD 0 = 640^12*d.early 640 k)) 12
def residual (d : Grid) := allBefore (fun k =>
  decide ((d.Q k).length ≤ 16) && check (d.left k) (d.right k)) 11

def test (d : Grid) : Bool := d.earlyTest && d.ends && d.residual

def U (d : Grid) (n k : ℕ) : ℝ :=
  if n < 640 then d.early n k else eval ((n:ℝ)-640) (d.Q k)/(n:ℝ)^12

theorem eval_zero (p : Coeff) : eval 0 p = (p.headD 0 : ℝ) := by cases p <;> simp [eval]

variable {d : Grid} {n k : ℕ}

theorem weight_real (d : Grid) (n : ℕ) :
    (d.weight n : ℝ) = reward d.h d.a d.b d.c n := by
  unfold weight reward price
  push_cast
  rfl

theorem prefix_eq (h : d.test = true) (hn : n ≤ 640) (hk : k ≤ 11) :
    d.U n k = d.early n k := by
  rcases hn.eq_or_lt with rfl|ht
  · simp only [test,Bool.and_eq_true] at h
    have hh := of_decide_eq_true (read h.1.2 (show k < 12 by omega))
    have he : ((d.Q k).headD 0:ℝ) = 640^12*(d.early 640 k:ℝ) := by exact_mod_cast hh
    simp only [U,lt_self_iff_false,ite_false,Nat.cast_ofNat,sub_self,eval_zero,he]
    ring
  rw [U,ite_eq_left ht]

theorem before (h : d.test = true) (hn : 1 ≤ n) (hn' : n < 640) (hk : k ≤ 10) :
    next d.U n k + (if k = 0 then reward d.h d.a d.b d.c n else 0) ≤ ((n:ℝ)+k)*d.U n k := by
  have hh := h
  simp only [test,Bool.and_eq_true] at hh
  have ht := read hh.1.1 (show n-1 < 639 by omega)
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

end Grid

end C710.ReturnCertificate.Sharp
