module

public import C710.Proofs.Geometry
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section


/-! Appendix A.1. Count by first-coordinate slices, also with a weight on that coordinate. -/

noncomputable section
namespace C710.BallCount

open Numeric Geometry Finset

def size (d R : ℕ) : ℕ := (fullBall d R).ncard

theorem even_sum (R : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ Icc (-(R : ℤ)) R, f a.natAbs = f 0 + 2 * ∑ k ∈ range R, f (k + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have he : Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert (-((R + 1 : ℕ) : ℤ)) (insert ((R + 1 : ℕ) : ℤ) (Icc (-(R : ℤ)) R)) := by
      ext a
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    omega

theorem slice_sum (d R : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ (fullBall_finite (d + 1) R).toFinset, f (x 0).natAbs =
      f 0 * size d R + 2 * ∑ k ∈ range R, f (k + 1) * size d (R - (k + 1)) := by
  let t := (fullBall_finite (d + 1) R).toFinset
  have ht (y : Site (d + 1)) : y ∈ t ↔ l1 y ≤ R := Set.Finite.mem_toFinset _
  have hmap : ∀ y ∈ t, y 0 ∈ Icc (-(R : ℤ)) (R : ℤ) := by
    intro y hy
    have := (coord_le_l1 y 0).trans ((ht y).mp hy)
    rw [mem_Icc]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun x => x 0) hmap]
  apply Eq.trans _ (even_sum R (fun j => f j * size d (R - j)))
  apply sum_congr rfl
  intro a ha
  rw [mem_Icc] at ha
  have hR : a.natAbs ≤ R := by omega
  let u := (fullBall_finite d (R - a.natAbs)).toFinset
  have hu (y : Site d) : y ∈ u ↔ l1 y ≤ R - a.natAbs := Set.Finite.mem_toFinset _
  have split (x : Site (d + 1)) : l1 x = (x 0).natAbs + l1 (Fin.tail x) :=
    Fin.sum_univ_succ _
  have he : f a.natAbs * size d (R - a.natAbs) = ∑ _y ∈ u, f a.natAbs := by
    rw [sum_const, smul_eq_mul, mul_comm, size, Set.ncard_eq_toFinset_card _ (fullBall_finite _ _)]
  rw [he]
  refine sum_bij' (fun y _ => Fin.tail y)
    (fun x _ => (Fin.cons a x : Site (d + 1))) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hty, heq⟩ := mem_filter.mp hy
    have hb := (ht y).mp hty
    rw [split, heq] at hb
    exact (hu _).mpr (by omega)
  · intro x hx
    have hb := (hu x).mp hx
    rw [mem_filter, ht, split, Fin.cons_zero, Fin.tail_cons]
    exact ⟨by omega, rfl⟩
  · intro y hy
    have ha' : y 0 = a := (mem_filter.mp hy).2
    rw [← ha']
    exact Fin.cons_self_tail _
  · intro x _
    exact Fin.tail_cons _ _
  · intro y hy
    rw [(show y 0 = a from (mem_filter.mp hy).2)]

theorem size_succ (d R : ℕ) :
    size (d + 1) R = size d R + 2 * ∑ k ∈ range R, size d k := by
  have h := slice_sum d R (fun _ => 1)
  have hr : ∑ k ∈ range R, size d (R - (k + 1)) = ∑ k ∈ range R, size d k := by
    rw [← sum_range_reflect (size d) R]
    exact sum_congr rfl fun k _ => congrArg (size d) (by omega)
  simp only [sum_const, smul_eq_mul, mul_one, one_mul] at h
  rw [hr] at h
  rw [size, Set.ncard_eq_toFinset_card _ (fullBall_finite _ _)]
  exact h

theorem choose_sum (R i : ℕ) : ∑ k ∈ range R, k.choose i = R.choose (i + 1) := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- A01, lines 856–858. The unpunctured count is the binomial support-and-sign sum. -/
theorem size_formula (d R : ℕ) :
    size d R = ∑ i ∈ range (d + 1), d.choose i * (2 ^ i * R.choose i) := by
  induction d generalizing R with
  | zero => simp [size, dim_zero_count]
  | succ d ih =>
    have split := Finset.sum_choose_succ_mul (fun i _ => 2 ^ i * R.choose i) d
    simp only [Nat.cast_id] at split
    rw [size_succ, split]
    simp only [ih]
    congr 1
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, ← mul_sum, choose_sum, pow_succ]
    ring

/-- A01, line 858. The variance of a coordinate of the uniform punctured-ball step. -/
def variance (d R : ℕ) (j : Fin (d + 1)) : ℝ :=
  ∑' x, stepKernel (ballSteps (d + 1) R) x * (x j : ℝ) ^ 2

/-- A01, line 858. The coordinate variance equals twice the weighted slice count
divided by the degree. Here k + 1 ranges from 1 to R. -/
theorem variance_formula (d R : ℕ) (j : Fin (d + 1)) :
    variance d R j = 2 / (degree (ballSteps (d + 1) R) : ℝ) *
      ∑ k ∈ range R, ((k : ℝ) + 1) ^ 2 * size d (R - (k + 1)) := by
  let t := (fullBall_finite (d + 1) R).toFinset
  have ht (x : Site (d + 1)) : x ∈ t ↔ l1 x ≤ R := Set.Finite.mem_toFinset _
  let σ := Equiv.swap (0 : Fin (d + 1)) j
  let swap := fun x : Site (d + 1) => fun i => x (σ i)
  have hs (x : Site (d + 1)) : l1 (swap x) = l1 x :=
    Equiv.sum_comp σ (fun i => (x i).natAbs)
  have hmap (x) (hx : x ∈ t) : swap x ∈ t := (ht _).mpr ((hs x).le.trans ((ht _).mp hx))
  have hinv (x) : swap (swap x) = x := by funext i; simp [swap, σ]
  have hw : ∑ x ∈ t, (x j).natAbs ^ 2 = ∑ x ∈ t, (x 0).natAbs ^ 2 := by
    refine sum_bij' (fun x _ => swap x) (fun x _ => swap x) hmap hmap (fun x _ => hinv x)
      (fun x _ => hinv x) (fun x _ => ?_)
    simp [swap, σ]
  have hcount := hw.trans (slice_sum d R (fun a => a ^ 2))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add] at hcount
  let m : ℝ := degree (ballSteps (d + 1) R)
  rw [variance, tsum_eq_sum (s := t)]
  · calc
      _ = m⁻¹ * ((∑ x ∈ t, (x j).natAbs ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun x hx => ?_
        by_cases h0 : x = 0
        · simp [h0]
        have hx' : x ∈ ballSteps (d + 1) R :=
          ⟨Nat.pos_of_ne_zero (mt l1_eq_zero.mp h0), (ht x).mp hx⟩
        rw [stepKernel, Set.indicator_of_mem hx', Nat.cast_pow]
        have ha : ((x j).natAbs : ℝ) = |(x j : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [ha, sq_abs]
      _ = _ := by
        rw [hcount]
        push_cast
        unfold m
        ring
  · intro x hx
    have hn : x ∉ ballSteps (d + 1) R := fun h => hx ((ht _).mpr h.2)
    simp [stepKernel, hn]

/-- Lines 430–432. The three degrees used by the ball rows follow from A01. -/
theorem degrees :
    degree (ballSteps 7 4) = 2240 ∧ degree (ballSteps 8 3) = 832 ∧
      degree (ballSteps 9 3) = 1158 := by
  have h (d R : ℕ) : degree (ballSteps d R) =
      (∑ i ∈ range (d + 1), d.choose i * (2 ^ i * R.choose i)) - 1 := by
    rw [← size_formula]
    exact degree_eq_count _ _
  simp only [h]
  decide

end C710.BallCount
