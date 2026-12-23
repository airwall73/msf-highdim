module

public import Insertion.SignedReturn

@[expose] public section


/-! N25, lines 733–746, 842–844. Integer polynomials on the half-line beyond the prefix. -/
noncomputable section
namespace C710.ReturnCertificate.Sharp
open Filter Topology Finset Orbit

namespace P

abbrev Coeff := List ℤ

def add : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (a : ℤ) (p : Coeff) := p.map (a*·)

def mul : Coeff → Coeff → Coeff
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

def pow (p : Coeff) : ℕ → Coeff
  | 0 => [1]
  | n+1 => mul p (pow p n)

def shift : Coeff → Coeff
  | [] => []
  | a::p => add [a] (mul [1,1] (shift p))

def check (p q : Coeff) := (add q (scale (-1) p)).all fun x => decide (0 ≤ x)

def eval (t : ℝ) : Coeff → ℝ
  | [] => 0
  | a::p => a + t * eval t p

theorem plus (t : ℝ) (p q : Coeff) : eval t (add p q) = eval t p + eval t q := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => rw [add,eval,eval,eval,ih,Int.cast_add]; ring

theorem smul (t : ℝ) (a : ℤ) (p : Coeff) : eval t (scale a p) = a * eval t p := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih =>
    rw [show scale a (b::p) = (a*b)::scale a p from rfl,eval,eval,ih,Int.cast_mul]
    ring

theorem prod (t : ℝ) (p q : Coeff) : eval t (mul p q) = eval t p * eval t q := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih =>
    rw [mul,plus,smul,eval,eval,ih,Int.cast_zero]
    ring

theorem power (t : ℝ) (p : Coeff) (n : ℕ) : eval t (pow p n) = (eval t p)^n := by
  induction n with
  | zero => simp [pow,eval]
  | succ n ih => rw [pow,prod,ih,pow_succ']

theorem translate (t : ℝ) (p : Coeff) : eval t (shift p) = eval (t+1) p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [shift,plus,prod,ih]
    simp only [eval,Int.cast_one,mul_zero,add_zero]
    ring

theorem pos {p : Coeff} (h : p.all (fun x => decide (0 ≤ x)) = true)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ eval t p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1 : 0 ≤ (a:ℝ)) (mul_nonneg ht (ih h.2))

theorem sound {p q : Coeff} (h : check p q = true) {t : ℝ} (ht : 0 ≤ t) :
    eval t p ≤ eval t q := by
  have hh := pos (p := add q (scale (-1) p)) h ht
  rw [plus,smul,Int.cast_neg,Int.cast_one] at hh
  linarith

theorem growth (p : Coeff) (m : ℕ) (h : p.length ≤ m+1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t z : ℝ, 0 ≤ t → t ≤ z → 1 ≤ z → |eval t p| ≤ C*z^m := by
  induction p generalizing m with
  | nil => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp [eval]⟩
  | cons a p ih =>
    cases m with
    | zero =>
      have hp : p = [] := by simpa using h
      exact ⟨|(a:ℝ)|,abs_nonneg _,fun _ _ _ _ _ => by simp [hp,eval]⟩
    | succ m =>
      obtain ⟨C,hc,hb⟩ := ih m (by simpa using h)
      refine ⟨|(a:ℝ)|+C,by positivity,fun t z ht htz hz => ?_⟩
      rw [eval,add_mul]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg ht]
      apply add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hz))
      exact (mul_le_mul htz (hb t z ht htz hz) (abs_nonneg _) (ht.trans htz)).trans_eq (by ring)

end P

end C710.ReturnCertificate.Sharp
