module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A11, revised lines 867–875 and 886–896. Fixed point enclosures for the
cosines in the two heat bounds and the finite grids. The state represents
10^24 times (1 + cos x). All arithmetic in the iteration uses naturals. -/

namespace C710.BallCount.Grid.CosInterval

def scale : ℕ := 10^24

def step (y : ℕ) : ℕ := 2 * (y - scale + (scale - y)) ^ 2 / scale

def run (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | n+1, y => run f n (f y)

abbrev iterate := run step

theorem double {x : ℝ} {y : ℕ} (hy : y ≤ 2*scale) :
    step y ≤ 2*scale ∧
    |(1+Real.cos (2*x))*scale - step y| ≤ 4*|(1+Real.cos x)*scale - y| + 1 := by
  let z := y - scale + (scale - y)
  have hz : z ≤ scale := by unfold z; omega
  have hs : 0 < scale := by unfold scale; positivity
  have hs' : (0:ℝ) < scale := by exact_mod_cast hs
  have he : (z:ℝ)^2 = ((y:ℝ)-scale)^2 := by
    unfold z
    rcases le_total scale y with h|h
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, ← neg_sub, neg_sq]
  have ha : step y * scale ≤ 2*z^2 := Nat.div_mul_le_self _ _
  have hb : 2*z^2 < (step y + 1) * scale := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
  refine ⟨le_of_mul_le_mul_right (ha.trans ?_) hs, ?_⟩
  · rw [mul_assoc, ← sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz _)
  have ha' : (step y:ℝ) * scale ≤ 2*(z:ℝ)^2 := by exact_mod_cast ha
  have hb' : 2*(z:ℝ)^2 < ((step y:ℝ)+1)*scale := by exact_mod_cast hb
  rw [he] at ha' hb'
  have hy' : (y:ℝ) ≤ 2*(scale:ℝ) := by exact_mod_cast hy
  have hcos := Real.abs_cos_le_one x
  have hsum : |Real.cos x*scale + ((y:ℝ)-scale)| ≤ 2*(scale:ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp hcos).1, (abs_le.mp hcos).2, Nat.cast_nonneg (α := ℝ) y]
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg ((1+Real.cos x)*scale - y))
  rw [← abs_mul, abs_le] at h
  rw [Real.cos_two_mul, abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hs' <;> nlinarith only [ha',hb',h.1,h.2]

theorem accumulated (n : ℕ) (x : ℝ) (y : ℕ) (hy : y ≤ 2*scale) :
    |(1+Real.cos ((2:ℝ)^n*x))*scale - iterate n y| + 1 ≤
      4^n * (|(1+Real.cos x)*scale - y| + 1) := by
  induction n generalizing x y with
  | zero => simp [iterate, run]
  | succ n ih =>
    rw [show iterate (n+1) y = iterate n (step y) from run.eq_2 _ _ _, pow_succ, mul_assoc, pow_succ]
    apply (ih (2*x) _ (double (x := x) hy).1).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [(double (x := x) hy).2]) (by positivity)

/-- The two numerical premises check the small-angle quadratic and the
rounded result after eighteen doublings. Bounds are on 1 + cos x. -/
theorem enclose {x l u : ℝ} (y a b : ℕ) (hx : |x| ≤ 4) (hy : y ≤ 2*scale)
    (h0 : |(2-(x/2^18)^2/2)*scale - y| ≤ 1)
    (h1 : a ≤ iterate 18 y ∧ iterate 18 y ≤ b)
    (hl : l*scale + 300000000000000 ≤ a)
    (hu : (b:ℝ) + 300000000000000 ≤ u*scale) :
    l ≤ 1 + Real.cos x ∧ 1 + Real.cos x ≤ u := by
  have ht : |x/2^18| ≤ (4:ℝ)/2^18 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<2^18)]
    exact div_le_div_of_nonneg_right hx (by positivity)
  have hr := (Real.cos_bound (ht.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 4) (by norm_num))
  have h := accumulated 18 (x/2^18) y hy
  rw [show (2:ℝ)^18*(x/2^18)=x by ring] at h
  have hi : |(1+Real.cos (x/2^18))*scale - y| ≤ 4000 := by
    unfold scale at h0 ⊢
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at h0 ⊢
    rw [abs_le] at h0 hr ⊢
    constructor <;> linarith
  have h' : |(1+Real.cos x)*scale - iterate 18 y| ≤ 300000000000000 := by
    linarith
  have ha : (a:ℝ) ≤ iterate 18 y := by exact_mod_cast h1.1
  have hb : (iterate 18 y:ℝ) ≤ b := by exact_mod_cast h1.2
  have hs : (0:ℝ) < scale := by unfold scale; positivity
  rw [abs_le] at h'
  constructor <;> apply le_of_mul_le_mul_right _ hs <;> linarith

end C710.BallCount.Grid.CosInterval
