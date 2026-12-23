module

public import C710.Proofs.Slabs

@[expose] public section


/-! Disjoint separating shells and the point estimate of (4). -/

noncomputable section
namespace C710.Tails

open Finset
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {T : Site d → ℝ} {R L C : ℝ} {x : Site d}

/-- T08, lines 150–151. Disjoint half-open shells at spacing R. -/
def level (L R : ℝ) (i : ℕ) := L/3 + i*R

def shellProduct (T : Site d → ℝ) (x : Site d) (R : ℝ) (i : ℕ) (y : Site d) :=
  if level ‖x‖ R i ≤ ‖y‖ ∧ ‖y‖ < level ‖x‖ R i + R then
    ENNReal.ofReal (T y * T (x-y)) else 0

/-- T08, line 151. The tail sum excludes the boundary of B_{L/5}. -/
def outside (T : Site d → ℝ) (L : ℝ) (y : Site d) :=
  if L/5 < ‖y‖ then ENNReal.ofReal (T y ^ 2) else 0

/-- T08, line 150. Each point belongs to at most one of the chosen shells. -/
theorem separated_levels (hr : 0 < R) {a : ℝ} {i j : ℕ}
    (hi : level L R i ≤ a ∧ a < level L R i + R)
    (hj : level L R j ≤ a ∧ a < level L R j + R) : i = j := by
  have hh {r t : ℕ} (h : r < t) : level L R r + R ≤ level L R t := by
    have ht : (r : ℝ)+1 ≤ t := by exact_mod_cast h
    unfold level
    linarith [mul_le_mul_of_nonneg_right ht hr.le]
  exact le_antisymm (le_of_not_gt fun h => hj.2.not_ge ((hh h).trans hi.1))
    (le_of_not_gt fun h => hi.2.not_ge ((hh h).trans hj.1))

/-- T08, lines 150–151. Both endpoints are far from the slab. Bound
each product by the sum of the two squares with the same cutoff. -/
theorem shell_squares (hr : 0 < R) (hx : 0 < ‖x‖)
    {m : ℕ} (hm : (m : ℝ)*R ≤ ‖x‖/3) (y : Site d) :
    ∑ i ∈ range m, shellProduct T x R i y ≤ outside T ‖x‖ y + outside T ‖x‖ (x-y) := by
  by_cases hh : ∃ i ∈ range m, level ‖x‖ R i ≤ ‖y‖ ∧ ‖y‖ < level ‖x‖ R i + R
  · obtain ⟨i,hi,hy⟩ := hh
    rw [sum_eq_single_of_mem i hi]
    · have hi' : (i : ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
      have ht := norm_add_le (x-y) y
      rw [sub_add_cancel] at ht
      have hz := hy
      unfold level at hz
      have h₁ : ‖x‖/5 < ‖y‖ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hr.le]
      have h₂ : ‖x‖/5 < ‖x-y‖ := by linarith [mul_le_mul_of_nonneg_right hi' hr.le]
      rw [shellProduct, ite_eq_left hy, outside, ite_eq_left h₁, outside, ite_eq_left h₂,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (T y - T (x-y))])
    intro j _ hji
    exact ite_eq_right (fun hj => hji (separated_levels hr hj hy))
  rw [sum_eq_zero (fun i hi => show shellProduct T x R i y = 0 from
    ite_eq_right (fun h => hh ⟨i,hi,h⟩))]
  exact bot_le

/-- T08, lines 150–151. Summing T07 over m disjoint levels costs only
two copies of the squared tail, also for a divergent extended sum. -/
theorem shell_average (h : Admissible S) (hb : ConnectionBK S (pc S)) (hr : 0 < R)
    (hR : ∀ z ∈ S, ‖z‖ ≤ R) (hx : 0 < ‖x‖) {m : ℕ} (hm : (m : ℝ)*R ≤ ‖x‖/3) :
    ENNReal.ofReal ((m : ℝ) * tau S (pc S) x) ≤
      2 * ∑' y, outside (tau S (pc S)) ‖x‖ y := by
  let T := tau S (pc S)
  have he (i) (hi : i ∈ range m) :
      ENNReal.ofReal (T x) ≤ ∑' y, shellProduct T x R i y := by
    have hi' : (i : ℝ) < m := by exact_mod_cast mem_range.mp hi
    apply slab h hb (radial_height hR) (s := level ‖x‖ R i)
    · unfold level; positivity
    unfold level
    linarith [mul_lt_mul_of_pos_right hi' hr]
  have hs := sum_le_sum he
  rw [sum_const, card_range, nsmul_eq_mul, ← Summable.tsum_finsetSum
    (f := shellProduct T x R) (fun _ _ => ENNReal.summable)] at hs
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine hs.trans ((ENNReal.tsum_le_tsum (shell_squares hr hx hm)).trans ?_)
  rw [ENNReal.tsum_add, two_mul]
  exact le_of_eq (congrArg (_ + ·) ((Equiv.subLeft x).tsum_eq (outside T ‖x‖)))

/-- T08, line 151. At least L/(4R) usable levels when L ≥ 12R. -/
theorem levels (hr : 0 < R) (hl : 12 * R ≤ L) :
    ∃ m : ℕ, (m : ℝ)*R ≤ L/3 ∧ L ≤ 4 * R * m := by
  let m := ⌊(L/3)/R⌋₊
  have hp : 0 ≤ L := by linarith
  have hm : (m : ℝ) ≤ L/3/R := Nat.floor_le (by positivity)
  have ht : L/3/R < (m : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m, (le_div_iff₀ hr).mp hm, ?_⟩
  linarith [(div_lt_iff₀ hr).mp ht]

/-- T08, line 151. L times the two-point function is at most 8R times
the squared tail outside B_{L/5}. -/
theorem averaged_tail (h : Admissible S) (hb : ConnectionBK S (pc S)) (hr : 0 < R)
    (hR : ∀ z ∈ S, ‖z‖ ≤ R) (hx : 12*R ≤ ‖x‖) :
    ENNReal.ofReal (‖x‖ * tau S (pc S) x) ≤
      ENNReal.ofReal (8*R) * ∑' y, outside (tau S (pc S)) ‖x‖ y := by
  obtain ⟨m,hm,hl⟩ := levels hr hx
  have ht := shell_average h hb hr hR (by linarith : 0 < ‖x‖) hm
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl
    (show 0 ≤ tau S (pc S) x from MeasureTheory.measureReal_nonneg))).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 4*R)]
  refine (mul_le_mul_right ht _).trans ?_
  rw [← mul_assoc, show 8 * R = 4 * R * 2 by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * R)]
  norm_num

open MeasureTheory

/-- T08, lines 150–153. Using T06 on the right yields a global point
bound, enlarging the constant for the finite range of small radii. -/
theorem point_bound (h : Admissible S) (hb : ConnectionBK S (pc S)) (hr : 0 < R)
    (hR : ∀ z ∈ S, ‖z‖ ≤ R) (hC : 0 ≤ C)
    (ht : ∀ L ≥ 8, ∀ s : Finset (Site d), (∀ z ∈ s, L ≤ ‖z‖) →
      ∑ z ∈ s, tau S (pc S) z ^ 2 ≤ C / L ^ 3) :
    ∃ D : ℝ, ∀ x, tau S (pc S) x ≤ D / bracket x ^ 4 := by
  let M := max (12*R) 40
  refine ⟨max ((1+M)^4) (16000*R*C), fun x => ?_⟩
  rw [le_div_iff₀ (pow_pos (Lace.bracket_pos _) _)]
  have hx : 0 ≤ tau S (pc S) x := measureReal_nonneg
  by_cases hl : M ≤ ‖x‖
  · obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl
    have hp : 0 < ‖x‖ := by linarith
    have ha := averaged_tail h hb hr hR hl₁
    obtain ⟨hs,hu⟩ := square_series (ht (‖x‖/5) (by linarith))
    have he : (∑' y, outside (tau S (pc S)) ‖x‖ y) ≤ ENNReal.ofReal (C / (‖x‖ / 5) ^ 3) := by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hu)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun y => by split <;> positivity) hs]
      exact le_of_eq (tsum_congr fun y => by unfold outside; split <;> simp)
    have hh := ha.trans (mul_le_mul_right he _)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hh
    apply le_trans _ (le_max_right _ _)
    have hl' : bracket x ≤ 2*‖x‖ := by unfold bracket; linarith
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Lace.bracket_pos _).le hl' 4) hx).trans ?_
    linarith
  have ht' : tau S (pc S) x ≤ 1 := by
    rw [← probReal_univ (μ := bondLaw S (pc S))]
    exact measureReal_mono (Set.subset_univ _)
  apply le_trans _ (le_max_left _ _)
  exact (mul_le_of_le_one_left (by positivity) ht').trans
    (pow_le_pow_left₀ (Lace.bracket_pos _).le (add_le_add le_rfl (le_of_not_ge hl)) _)

/-- TAIL, lines 126–153. T02 and the subcritical coordinate estimates
T03–T05 are the remaining analytic inputs. The point bound follows by BK. -/
theorem from_coordinates (h : Admissible S) (hb : ConnectionBK S (pc S))
    {a : unitInterval} {A B : ℝ} (ha : a < pc S) (hB : 0 ≤ B)
    (hm : ∀ L ≥ 8, ∀ s : Finset (Site d), (∀ z ∈ s, ‖z‖ ≤ L) →
      ∑ z ∈ s, tau S (pc S) z ≤ A * L ^ 2)
    (hc : ∀ q : unitInterval, a < q → q < pc S → ∀ L ≥ 8, CoordinateBounds (tau S q) B L) :
    ∃ C, Bounds (tau S (pc S)) C := by
  obtain ⟨R,hR⟩ := h.finite.isBounded.exists_norm_le
  obtain ⟨_,hp⟩ := point_bound h hb (show (0 : ℝ) < max 1 R from zero_lt_one.trans_le (le_max_left _ _))
    (fun z hz => (hR z hz).trans (le_max_right _ _)) (mul_nonneg (Nat.cast_nonneg d) hB)
    (fun _ hL => critical_tail ha hc hL)
  exact bounds ha hm hc hp

end C710.Tails
