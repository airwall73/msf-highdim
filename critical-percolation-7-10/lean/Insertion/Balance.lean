module

public import Insertion.WalkBridge
public import C710.Proofs.GreenEnclosures

@[expose] public section


/-! Q07, N14–N15 (lines 562–574 and 1611–1638).
Each nearest-neighbour walk coefficient on shell k ≤ 10 is at
most its value at *any* Boolean vertex of weight k. The comparison
is made before summing the length prices. -/
noncomputable section
namespace C710.Shell

open Finset ReturnCertificate Orbit Triangle WalkBridge
open scoped ENNReal

theorem P_eq (n : ℕ) : P n = coeff 0 n := by
  induction n with
  | zero => funext x; rw [P,Triangle.delta]
  | succ n ih => funext x; rw [P,ih,advance (by decide : 0 ≤ 4)]

theorem invariant (σ : Equiv.Perm Axis) (ε : Axis → Bool) (n : ℕ) (x : Point) :
    walks n (signedPerm σ ε x) = walks n x := by
  have he := Prefixes.invariant_power (Prefixes.move σ ε) (Prefixes.step_move σ ε) n x
  rw [power] at he
  have hh := congrArg ENNReal.toReal he
  change (ENNReal.ofReal (P n (signedPerm σ ε x))).toReal = (ENNReal.ofReal (P n x)).toReal at hh
  rw [ENNReal.toReal_ofReal (P_pos _ _),ENNReal.toReal_ofReal (P_pos _ _),P_eq,coeff_count,
    coeff_count] at hh
  exact (div_left_inj' (by positivity : (20:ℝ)^n ≠ 0)).mp hh

/-- A unit move in the direction of the smaller coordinate gives at
least as many walks. The equality boundary is the coordinate swap. -/
theorem transfer (i j : Axis) (n : ℕ) (x : Point) (hx : x j ≤ x i) :
    walks n (x+Pi.single i 1) ≤ walks n (x+Pi.single j 1) := by
  induction n generalizing x with
  | zero =>
    by_cases h : x+Pi.single i 1 = 0
    · by_cases he : j = i
      · subst j; exact le_rfl
      have hi := congrFun h i
      have hj := congrFun h j
      simp [he] at hi hj
      omega
    simp [walks,Returns.count,h]; split <;> norm_num
  | succ n ih =>
    rcases hx.eq_or_lt with h|h
    · rw [← invariant (Equiv.swap i j) (fun _ => false) (n+1) (x+Pi.single i 1)]
      apply le_of_eq
      congr 1
      funext a
      by_cases hij : i = j
      · subst j; simp [signedPerm]
      by_cases ha : a = i
      · subst a; simp [signedPerm,h,hij,Ne.symm hij]
      by_cases hb : a = j
      · subst a; simp [signedPerm,h]
      simp [signedPerm,Equiv.swap_apply_of_ne_of_ne ha hb,ha,hb]
    rw [add_step,add_step]
    apply sum_le_sum
    intro a _
    rw [add_sub_right_comm,add_sub_right_comm x (Pi.single j 1),
      add_right_comm x (Pi.single i 1),add_right_comm x (Pi.single j 1)]
    apply add_le_add <;> apply ih <;> simp only [Pi.sub_apply,Pi.add_apply,Pi.single_apply] <;>
      split_ifs <;> omega

theorem balance (s : Face) (n : ℕ) (x : Point) (hx : ∀ i, 0 ≤ x i)
    (hs : (∑ i, x i) = ∑ i, vertex s i) : walks n x ≤ walks n (vertex s) := by
  by_cases he : x = vertex s
  · rw [he]
  have hne : ∃ i, x i ≠ vertex s i := Function.ne_iff.mp he
  have ha : ∃ i, vertex s i < x i := by
    by_contra! h
    obtain ⟨i,hi⟩ := hne
    exact (sum_lt_sum (s := univ) (fun i _ => h i) ⟨i,mem_univ _,lt_of_le_of_ne (h i) hi⟩).ne hs
  have hb : ∃ j, x j < vertex s j := by
    by_contra! h
    obtain ⟨j,hj⟩ := hne
    exact (sum_lt_sum (s := univ) (fun i _ => h i)
      ⟨j,mem_univ _,lt_of_le_of_ne (h j) (Ne.symm hj)⟩).ne hs.symm
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hij : i ≠ j := by rintro rfl; omega
  have hi' : 1 ≤ x i := by unfold vertex at hi; split at hi <;> omega
  have hj' : x j = 0 := by have := hx j; unfold vertex at hj; split at hj <;> omega
  let y := x-Pi.single i 1+Pi.single j 1
  have htr := transfer i j n (x-Pi.single i 1) (by simp [Ne.symm hij,hj']; omega)
  rw [sub_add_cancel] at htr
  have hy (a) : 0 ≤ y a := by
    by_cases h : a = i
    · subst a; simp [y,hij]; omega
    have := hx a
    simp [y,h,Pi.single_apply]; split <;> omega
  have hsum : (∑ a, y a) = ∑ a, vertex s a := by
    simp [y,Pi.single_apply,sum_add_distrib,sum_sub_distrib,hs]
  exact htr.trans (balance s n y hy hsum)
termination_by ∑ i, (x i - vertex s i).natAbs
decreasing_by
  apply sum_lt_sum
  · intro a _
    by_cases h : a = i
    · subst a; simp [hij]; omega
    by_cases h' : a = j
    · subst a; simp [Ne.symm hij]; omega
    simp [h,h']
  exact ⟨i,mem_univ _,by simp [hij]; omega⟩

theorem maximum (x : Point) (s : Face) (hs : s.card = l1 x) (n : ℕ) :
    P n x ≤ prob n s := by
  let ε := fun i => decide (x i < 0)
  let y := signedPerm (Equiv.refl _) ε x
  have hy (i) : y i = ((x i).natAbs : ℤ) := by
    simp [y,ε,signedPerm,abs_eq_max_neg]; split <;> omega
  have hsum : (∑ i, y i) = ∑ i, vertex s i := by
    simp_rw [hy]
    rw [← Nat.cast_sum,← show s.card = ∑ i, (x i).natAbs from hs]
    simp [vertex]
  have hh := balance s n y (fun i => by rw [hy]; omega) hsum
  rw [P_eq,prob,coeff_count,coeff_count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change walks n x ≤ walks n (vertex s)
  rw [← invariant (Equiv.refl _) ε n x]
  exact hh

theorem square (x : Point) : euclidean x^2 ≤ (l1 x : ℝ)^2 := by
  rw [euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),l1,Nat.cast_sum]
  have hh (i : Axis) : ((x i).natAbs : ℝ) = |(x i : ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp_rw [hh]
  simpa only [sq_abs] using (sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => |(x i:ℝ)|) (fun i _ => abs_nonneg (x i:ℝ)))

end C710.Shell
