module

public import C710.Proofs.ReturnRemainder

@[expose] public section


/-! The recurrence transposed against a time-dependent function of the support size. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

abbrev Schedule := ℕ → ℕ → ℝ

def bill (U : Schedule) (n : ℕ) :=
  ∑ s : Face, prob n s * ((n:ℝ) + s.card) * U n s.card

def next (U : Schedule) (n k : ℕ) :=
  ((n:ℝ)+1)/10 * ((10-(k:ℝ))*U (n+1) (k+1) + k*U (n+1) (k-1))

theorem flip_sum (s : Face) (f : ℕ → ℝ) :
    ∑ i : Axis, f (flip s i).card =
      (10-(s.card:ℝ))*f (s.card+1) + s.card*f (s.card-1) := by
  have he (i : Axis) : f (flip s i).card =
      f (s.card+1) + (if i ∈ s then f (s.card-1) - f (s.card+1) else 0) := by
    by_cases h : i ∈ s
    · simp [flip,h,card_erase_of_mem h]
    simp [flip,h]
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter,show univ.filter (fun i => i ∈ s) = s by ext; simp,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin]
  norm_num
  ring

theorem forward (U : Schedule) (n : ℕ) :
    bill U (n+1) = ∑ s : Face, prob n s * next U n s.card := by
  have he (s : Face) : prob (n+1) s * ((↑(n+1 : ℕ):ℝ)+s.card) * U (n+1) s.card =
      ∑ i : Axis, (n+1:ℝ)/10 * prob n (flip s i) * U (n+1) s.card := by
    rw [Nat.cast_add,Nat.cast_one,mul_comm (prob _ _),flow,← sum_mul,← mul_sum]
  rw [bill]
  simp_rw [he]
  rw [sum_comm]
  have hh (i : Axis) :
      ∑ s : Face, (n+1:ℝ)/10 * prob n (flip s i) * U (n+1) s.card =
      ∑ s : Face, prob n s * ((n+1:ℝ)/10 * U (n+1) (flip s i).card) := by
    let e : Face ≃ Face := ⟨fun s => flip s i,fun s => flip s i,fun s => flip_flip s i,
      fun s => flip_flip s i⟩
    refine Fintype.sum_equiv e _ _ fun s => ?_
    change _ = prob n (flip s i) * ((n+1:ℝ)/10 * U (n+1) (flip (flip s i) i).card)
    rw [flip_flip]
    ring
  simp_rw [hh]
  rw [sum_comm]
  simp only [← mul_sum,flip_sum,next]

theorem start_bill (U : Schedule) : bill U 1 = U 1 1 := by
  have he : vertex (∅ : Face) = 0 := by ext; simp [vertex]
  rw [show (1:ℕ) = 0+1 by rfl,forward,sum_eq_single ∅]
  · norm_num [prob,he,Triangle.delta,next]
    ring
  · intro s _ hs
    have hv : vertex s ≠ 0 := by
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
      intro hh
      simpa [vertex,hi] using congrFun hh i
    simp [prob,Triangle.delta,hv]
  simp

/-- NB5, lines 842–844. A certificate is a majorant for the one-step
recursion. It may be signed, with at most cubic growth in time. -/
structure Valid (U : Schedule) (a b c : ℝ) : Prop where
  step : ∀ n ≥ 1, ∀ k ≤ 10, next U n k + (if k = 0 then price a b c n else 0) ≤
    ((n:ℝ)+k)*U n k
  growth : ∀ k ≤ 10, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |U n k| ≤ C*(n:ℝ)^3

theorem card_bound (s : Face) : s.card ≤ 10 := by
  simpa [Axis] using card_le_univ s

variable {U : Schedule} {a b c : ℝ}

theorem Valid.increase (h : Valid U a b c) (hn : 1 ≤ n) :
    rest a b c n - bill U n ≤ rest a b c (n+1) - bill U (n+1) := by
  have hh (s : Face) := mul_le_mul_of_nonneg_left (h.step n hn s.card (card_bound s)) (prob_pos n s)
  have hs := sum_le_sum (s := univ) fun s _ => hh s
  simp only [mul_add (prob n _),sum_add_distrib,Finset.card_eq_zero,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at hs
  have he : prob n ∅ = coeff 0 n 0 := by rw [prob,show vertex (∅ : Face) = 0 by ext; simp [vertex]]
  rw [he,← forward] at hs
  simp only [← mul_assoc] at hs
  unfold bill at *
  linarith [rest_step a b c n]

end C710.ReturnCertificate
