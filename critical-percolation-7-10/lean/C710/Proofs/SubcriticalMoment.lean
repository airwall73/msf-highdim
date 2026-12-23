module

public import C710.Proofs.SlabMoment
public import C710.Proofs.LaceSeries
public import C710.Proofs.GeneratingWalk

@[expose] public section


/-! Finite second moments of subcritical lines at arbitrary range. -/
noncomputable section
namespace C710.HKS

open MeasureTheory Filter Topology Finset Lace Criterion Bootstrap
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q r a : unitInterval} {T : Site d → ℝ}

/-- S13, lines 502–506. Absorb the total far term with coefficient
at most 1/2 before removing the cap. -/
theorem second_of_split (hn : ∀ x, 0 ≤ T x) (ht : Summable T)
    {s : ℝ} {A : Finset (Site d)} (hsmall : ∑ y ∈ A, T y ≤ 1/8)
    (ha : ∀ x, s ≤ ‖x‖ → T x ≤ ∑ y ∈ A, T y * T (x-y)) :
    Summable (fun x => bracket x ^ 2 * T x) := by
  obtain ⟨C,hC⟩ := cap_split hn ha
  have hc (M : ℝ) (hm : 0 ≤ M) (x) : 0 ≤ capped M T x :=
    mul_nonneg (le_min hm (sq_nonneg _)) (hn _)
  have hs (M : ℝ) (hm : 0 ≤ M) : Summable (capped M T) :=
    (ht.mul_left M).of_nonneg_of_le (hc _ hm)
      (fun x => mul_le_mul_of_nonneg_right (min_le_left ..) (hn x))
  have hb (M : ℝ) (hm : 0 ≤ M) : (∑' x, capped M T x) ≤ 2*C * ∑' x, T x := by
    let g := fun y x => 4 * T y * capped M T (x-y)
    have hg (y) (_ : y ∈ A) : Summable (g y) :=
      ((Equiv.subRight y).summable_iff.mpr (hs M hm)).mul_left _
    have h := (hs M hm).tsum_le_tsum (hC M hm) ((ht.mul_left C).add (summable_sum hg))
    rw [Summable.tsum_add (ht.mul_left C) (summable_sum hg),tsum_mul_left,
      Summable.tsum_finsetSum hg] at h
    have he (y) : (∑' x, g y x) = 4 * T y * ∑' x, capped M T x := by
      rw [← (Equiv.subRight y).tsum_eq (capped M T),← tsum_mul_left]
      rfl
    simp_rw [he] at h
    rw [← sum_mul,← mul_sum] at h
    linarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ ∑' x, capped M T x from tsum_nonneg (hc M hm))]
  apply summable_of_sum_le (c := 2*C * ∑' x, T x) (fun x => mul_nonneg (sq_nonneg _) (hn _))
  intro B
  let M := ∑ y ∈ B, bracket y ^ 2
  have hm : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (((hs M hm).sum_le_tsum B (fun x _ => hc M hm x)).trans (hb M hm))
  refine le_of_eq (sum_congr rfl fun x hx => ?_)
  have hx' : bracket x ^ 2 ≤ M := single_le_sum (f := fun y => bracket y ^ 2)
    (fun _ _ => sq_nonneg _) hx
  rw [capped,min_eq_right hx']

/-- S13, lines 502–506. The LEXP summability hypothesis already used
in CRIT suffices together with the same finite-witness form of LBK. -/
theorem second (h : Admissible S) (hb : Tails.ConnectionBK S p) (hs : Summable (tau S p)) :
    Summable (fun x => bracket x ^ 2 * tau S p x) := by
  obtain ⟨_,_,_,hl,ha⟩ := small_shell h hb hs
  exact second_of_split (fun _ => measureReal_nonneg) hs hl ha

def line (S : Set (Site d)) (p : unitInterval) (x : Site d) :=
  z S p * average S (tau S p) x

theorem line_finite (h : Admissible S) (p : unitInterval) (x : Site d) :
    line S p x = (p:ℝ) * ∑ y ∈ h.finite.toFinset, tau S p (x-y) := by
  rw [line,average_sum h.finite,z]
  by_cases hd : (degree S : ℝ) = 0
  · have he : h.finite.toFinset = ∅ := card_eq_zero.mp (by
      rw [← Set.ncard_eq_toFinset_card _ h.finite]
      exact_mod_cast (show (S.ncard:ℝ) = 0 from hd))
    simp [he]
  field_simp

theorem line_pos (h : Admissible S) (p : unitInterval) (x : Site d) : 0 ≤ line S p x := by
  rw [line_finite h]
  exact mul_nonneg p.property.1 (sum_nonneg fun _ _ => measureReal_nonneg)

theorem line_mono (h : Admissible S) (hq : q ≤ p) (x : Site d) : line S q x ≤ line S p x := by
  rw [line_finite h,line_finite h]
  exact mul_le_mul hq (sum_le_sum fun _ _ => Coupling.tau_mono S hq _)
    (sum_nonneg fun _ _ => measureReal_nonneg) p.property.1

theorem line_second (h : Admissible S) (hb : Tails.ConnectionBK S p)
    (hs : Summable (tau S p)) : Summable (fun x => bracket x ^ 2 * line S p x) := by
  have ht := second h hb hs
  have h' := Tails.shifts (T := tau S p) (fun _ => measureReal_nonneg)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1) (by simpa using ht) h.finite.toFinset
  simp only [Real.rpow_two,Real.rpow_one] at h'
  refine (h'.mul_left (p:ℝ)).of_nonneg_of_le
    (fun x => mul_nonneg (sq_nonneg _) (line_pos h p x)) ?_
  intro x
  rw [line_finite h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left measureReal_nonneg) (sq_nonneg _)) p.property.1

end C710.HKS
