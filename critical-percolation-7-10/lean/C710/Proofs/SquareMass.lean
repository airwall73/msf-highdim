module

public import C710.Proofs.SquareDeletion

@[expose] public section


/-! The transfer bound tested on finite subsets of the lattice. -/
noncomputable section
namespace C710.NoSquare

open MeasureTheory Percolation Coupling Orbit Numeric Finset
open scoped ENNReal

variable {x y a b : Point} {p : unitInterval} {A : Set Point}

variable {m : History} {Y : Finset Point}

def total (p : unitInterval) (Y : Finset Point) (A : Set Point) (x : Point) :=
  ∑ y ∈ Y, mass p A x y

theorem total_le (p : unitInterval) (Y : Finset Point) (A : Set Point) (x : Point)
    (D : Finset Point) (hd : ∀ z ∈ nnSteps, x+z ∉ A → z ∈ D) :
    total p Y A x ≤ 1+(p:ℝ)*∑ z ∈ D, total p Y (insert x A) (x+z) := by
  apply (sum_le_sum (s := Y) fun y _ => first_step p A x y D hd).trans
  rw [sum_add_distrib,← mul_sum,sum_comm (s := Y) (t := D)]
  apply add_le_add _ le_rfl
  simp only [sum_ite_eq']
  split <;> simp

def ratios (p : unitInterval) (Y : Finset Point) : Set ℝ := insert 0
  {r : ℝ | ∃ (m : History) (A : Set Point) (x : Point), Past m x A ∧
    r = total p Y A x / score (p:ℝ) m}

theorem bdd (p : unitInterval) (Y : Finset Point) : BddAbove (ratios p Y) := by
  refine ⟨Y.card,?_⟩
  rintro r (rfl|⟨m,A,x,_,rfl⟩)
  · positivity
  have h := (score_bounds p.property.1 m).1
  rw [div_le_iff₀ (zero_lt_one.trans_le h)]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) h)
  have hu : ∑ y ∈ Y, mass p A x y ≤ ∑ _ ∈ Y, (1:ℝ) :=
    sum_le_sum fun _ _ => measureReal_le_one
  simpa [total] using hu

theorem Past.upper (h : Past m x A) (p : unitInterval) (Y : Finset Point) :
    total p Y A x ≤ sSup (ratios p Y) * score (p:ℝ) m := by
  apply (div_le_iff₀ (zero_lt_one.trans_le (score_bounds p.property.1 m).1)).mp
  exact le_csSup (bdd p Y) (Or.inr ⟨m,A,x,h,rfl⟩)

theorem Past.step (h : Past m x A) (p : unitInterval) (Y : Finset Point) :
    total p Y A x ≤ 1 + sSup (ratios p Y) * (score (p:ℝ) m - delta p) := by
  apply (total_le p Y A x (moves m) (fun _ => h.move)).trans
  rw [show score (p:ℝ) m - delta p =
      (p:ℝ) * ∑ z ∈ moves m, score (p:ℝ) (update m z) by linarith [h.toGood.transfer (p:ℝ)],
    mul_left_comm (sSup (ratios p Y)) (p:ℝ),Finset.mul_sum _ _ (sSup (ratios p Y))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum fun z hz => (h.push hz).upper p Y) p.property.1)

/-- B04, line 935. Normalize all histories by their component of Δh.
The largest normalized partial sum is at most 1/Δ by the transfer equation. -/
theorem ratio_le (p : unitInterval) (hp : 0 < delta p) (Y : Finset Point) :
    sSup (ratios p Y) ≤ 1/delta p := by
  let K := sSup (ratios p Y)
  by_contra! hn
  have he : 0 < K*delta p - 1 := sub_pos.mpr ((div_lt_iff₀ hp).mp hn)
  let u := 1+(p:ℝ)+(p:ℝ)^2
  have hu : 0 < u := by have := p.property.1; unfold u; positivity
  have hx : K ≤ max 0 (K-(K*delta p-1)/u) := by
    refine csSup_le ⟨0,Or.inl rfl⟩ ?_
    rintro r (rfl|⟨m,A,x,h,rfl⟩)
    · exact le_max_left _ _
    apply le_max_of_le_right
    obtain ⟨hl,hh⟩ := score_bounds p.property.1 m
    apply le_trans _ (sub_le_sub_left (div_le_div_of_nonneg_left he.le
      (zero_lt_one.trans_le hl) hh) K)
    rw [div_le_iff₀ (zero_lt_one.trans_le hl),sub_mul,
      div_mul_cancel₀ _ (zero_lt_one.trans_le hl).ne']
    change total p Y A x ≤ sSup (ratios p Y) * _ - (sSup (ratios p Y) * _ - 1)
    linarith [h.step p Y]
  exact hx.not_gt (max_lt ((one_div_pos.mpr hp).trans hn) (sub_lt_self K (div_pos he hu)))

theorem empty_mass (p : unitInterval) (y : Point) : mass p ∅ 0 y = tau nnSteps p y := by
  have h : blocked ∅ = ∅ := by ext; simp [blocked]
  rw [mass,h,measureReal_def]
  change (Deletion.prob nnSteps p ∅ 0 y).toReal = _
  rw [Deletion.unrestricted nn,sub_zero,positiveTau,ENNReal.toReal_ofReal (show 0 ≤ tau nnSteps p y from measureReal_nonneg)]

/-- B04, lines 929–935. Every finite partial sum of the susceptibility
is bounded by 1 + 20p h₁, where h₁ = (1+p+p²)/Δ(p). -/
theorem susceptibility (p : unitInterval) (hp : 0 < delta p) (Y : Finset Point) :
    ∑ x ∈ Y, tau nnSteps p x ≤ 1+20*(p:ℝ)*((1+(p:ℝ)+(p:ℝ)^2)/delta p) := by
  have h := total_le p Y ∅ 0 steps (fun z hz _ => mem_steps.mpr hz)
  have he (z) (hz : z ∈ steps) :
      total p Y (insert 0 ∅) (0+z) ≤ (1+(p:ℝ)+(p:ℝ)^2)/delta p := by
    have hm := first_past (A := ∅) (x := 0) (mem_steps.mp hz)
    apply (hm.upper p Y).trans
    apply (mul_le_mul_of_nonneg_right (ratio_le p hp Y)
      (zero_le_one.trans (score_bounds p.property.1 _).1)).trans
    simp [score,first,div_eq_inv_mul]
  have hh : total p Y ∅ 0 = ∑ x ∈ Y, tau nnSteps p x := by simp [total,empty_mass]
  rw [hh] at h
  apply h.trans
  apply add_le_add le_rfl
  have hb := sum_le_sum he
  rw [sum_const,card_steps,nsmul_eq_mul] at hb
  push_cast at hb
  exact (mul_le_mul_of_nonneg_left hb p.property.1).trans_eq (by ring)

end C710.NoSquare
