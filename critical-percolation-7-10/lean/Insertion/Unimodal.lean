module

public import C710.Proofs.LaceSeries
public import C710.Proofs.BallCount

@[expose] public section


/-! S05, lines 461–468. Coordinatewise monotonicity of a convolution
by pairing the two summands reflected about the midpoint of the two
tested coordinates. This avoids any ordering of the other coordinates. -/

noncomputable section
namespace C710.BallCount
open Numeric Lace Finset
variable {d : ℕ} {f g : Site d → ℝ}

def Decreasing (f : Site d → ℝ) : Prop :=
  ∀ (i : Fin d) (x y : Site d), (∀ j, j ≠ i → x j = y j) →
    (y i).natAbs ≤ (x i).natAbs → f x ≤ f y

theorem Decreasing.global (hf : Decreasing f) {x y : Site d}
    (h : ∀ i, (y i).natAbs ≤ (x i).natAbs) : f x ≤ f y := by
  let z := fun (s : Finset (Fin d)) (j : Fin d) => if j ∈ s then y j else x j
  have hs (s : Finset (Fin d)) : f x ≤ f (z s) := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      apply ih.trans
      refine hf i _ _ (fun j hj => ?_) ?_
      · simp [z,hj]
      · simpa [z,hi] using h i
  simpa [z] using hs univ

def mirror (i : Fin d) (b : ℤ) : Site d ≃ Site d where
  toFun z := Function.update z i (b-z i)
  invFun z := Function.update z i (b-z i)
  left_inv z := by funext j; by_cases hj : j = i <;> simp [hj]
  right_inv z := by funext j; by_cases hj : j = i <;> simp [hj]

theorem pair_le (hf : Decreasing f) (hg : Decreasing g)
    (i : Fin d) (x y z : Site d) (h : ∀ j, j ≠ i → x j = y j)
    (hi : (y i).natAbs ≤ (x i).natAbs) :
    let u := mirror i (x i+y i) z
    f z * g (x-z) + f u * g (x-u) ≤ f z * g (y-z) + f u * g (y-u) := by
  intro u
  have hu : u i = x i + y i - z i := by simp [u,mirror]
  have he (j) (hj : j ≠ i) : u j = z j := by simp [u,mirror,hj]
  have hg₁ : g (x-u) = g (y-z) := by
    have h₁ (j) (hj : j ≠ i) : (x-u) j = (y-z) j := by simp [h j hj,he j hj]
    have h₂ : ((x-u) i).natAbs = ((y-z) i).natAbs := by simp only [Pi.sub_apply,hu]; omega
    exact le_antisymm (hg i _ _ h₁ h₂.ge) (hg i _ _ (fun j hj => (h₁ j hj).symm) h₂.le)
  have hg₂ : g (y-u) = g (x-z) := by
    have h₁ (j) (hj : j ≠ i) : (y-u) j = (x-z) j := by simp [h j hj,he j hj]
    have h₂ : ((y-u) i).natAbs = ((x-z) i).natAbs := by simp only [Pi.sub_apply,hu]; omega
    exact le_antisymm (hg i _ _ h₁ h₂.ge) (hg i _ _ (fun j hj => (h₁ j hj).symm) h₂.le)
  rw [hg₁,hg₂]
  have hs (j) (hj : j ≠ i) : (x-z) j = (y-z) j := by simp [h j hj]
  have hcases : ((z i).natAbs ≤ (u i).natAbs ∧
      ((y-z) i).natAbs ≤ ((x-z) i).natAbs) ∨ ((u i).natAbs ≤ (z i).natAbs ∧
      ((x-z) i).natAbs ≤ ((y-z) i).natAbs) := by
    simp only [Pi.sub_apply,hu]
    omega
  rcases hcases with ⟨hf',hg'⟩ | ⟨hf',hg'⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf i _ _ he hf'))
      (sub_nonneg.mpr (hg i _ _ hs hg'))]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr (hf i z u (fun j hj => (he j hj).symm) hf'))
      (sub_nonneg.mpr (hg i (y-z) (x-z) (fun j hj => (hs j hj).symm) hg'))]

theorem conv_terms (hf : Summable f) (hg : Summable g) (x : Site d) :
    Summable (fun z => f z * g (x-z)) := by
  have hi : Function.Injective (fun z : Site d => (z,x-z)) := fun _ _ h => congrArg Prod.fst h
  exact (hf.norm.mul_norm hg.norm).of_norm.comp_injective hi

theorem Decreasing.conv (hf : Decreasing f) (hg : Decreasing g)
    (sf : Summable f) (sg : Summable g) : Decreasing (convolution f g) := by
  intro i x y h hi
  let r := mirror i (x i+y i)
  let F (a z : Site d) := f z * g (a-z)
  have hs (a) : HasSum (fun z => F a z + F a (r z)) (convolution f g a + convolution f g a) := by
    have ht : HasSum (F a) (convolution f g a) := (conv_terms sf sg a).hasSum
    exact ht.add (r.hasSum_iff.mpr ht)
  have ht := hasSum_le (fun z => pair_le hf hg i x y z h hi) (hs x) (hs y)
  linarith

/-- Indicator of the ball with its origin retained. -/
def filled (d R : ℕ) (x : Site d) : ℝ := if l1 x ≤ R then 1 else 0

theorem filled_sum (d R : ℕ) : Summable (filled d R) := by
  apply summable_of_ne_finset_zero (s := (fullBall_finite d R).toFinset)
  intro x hx
  have ht : ¬ l1 x ≤ R := fun h => hx ((fullBall_finite d R).mem_toFinset.mpr h)
  simp [filled,ht]

theorem filled_decreasing (d R : ℕ) : Decreasing (filled d R) := by
  intro i x y h hi
  have hle : l1 y ≤ l1 x := by
    apply sum_le_sum
    intro j _
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    · rw [h j hj]
  unfold filled
  split_ifs <;> norm_num
  omega

theorem filled_powers (d R : ℕ) (n : ℕ) :
    let B := filled d R
    let p := Nat.rec (motive := fun _ => Site d → ℝ) B (fun _ u => convolution u B) n
    Summable p ∧ Decreasing p := by
  induction n with
  | zero => exact ⟨filled_sum d R,filled_decreasing d R⟩
  | succ n ih =>
    exact ⟨convolution_sum ih.1 (filled_sum d R),
      ih.2.conv (filled_decreasing d R) ih.1 (filled_sum d R)⟩

end C710.BallCount
