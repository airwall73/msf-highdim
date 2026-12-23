module

public import Insertion.LazyLimit

@[expose] public section


/-! S12 and S14. The initial two-step cosine bound at z = 1
(lines 450–456, 491–501) by positive approximation in space. -/
noncomputable section
namespace C710.HKS.Double
open Finset Filter Topology Diagrams Spread Numeric
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem limit_upper (h : Admissible S) :
    tail S ≤ conv (positiveStep S) (limitWalk S) := by
  let D := positiveStep S
  let A := fun n x => ∑ i ∈ range n, convPow D i x
  have he (n) (x) : ∑ i ∈ range n, convPow D (1+i) x = conv D (A n) x := by
    have hh (i : ℕ) : convPow D (1+i) = conv D (convPow D i) := by
      rw [Nat.add_comm,convPow,conv_comm]
    simp only [hh,conv,A,mul_sum,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have ht (n : ℕ) : A n ≤ limitWalk S := by
    induction n with
    | zero => intro x; simp [A]
    | succ n ih =>
      intro x
      apply le_trans _ (super h x)
      unfold A
      rw [sum_range_succ',add_comm]
      apply add_le_add le_rfl
      simp_rw [Nat.add_comm _ 1]
      rw [he]
      exact conv_mono le_rfl ih x
  intro x
  rw [tail,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  exact (he n x).le.trans (conv_mono le_rfl (ht n) x)

theorem limit_pairing (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (k : Frequency d) (s : Finset (Site d)) :
    ∑ x ∈ s, conv (positiveStep S) (conv (positiveStep S) (limitWalk S)) x *
      limitWalk S x * ENNReal.ofReal (weight k x) ≤
      ENNReal.ofReal (walkIntegral S 3 * (1-stepSymbol S k)) := by
  let A := fun f => conv (positiveStep S) (conv (positiveStep S) f)
  have ht := step_limit h (step_limit h (tending h))
  have hm (x) : Tendsto (fun n => A (trunc S n) x * trunc S n x)
      atTop (𝓝 (A (limitWalk S) x * limitWalk S x)) := by
    by_cases ha : A (limitWalk S) x = 0
    · have hz (n) : A (trunc S n) x = 0 := by
        apply nonpos_iff_eq_zero.mp
        rw [← ha]
        exact conv_mono le_rfl (conv_mono le_rfl (fun y => le_iSup (fun m => trunc S m y) n)) x
      simp only [ha,hz,zero_mul]
      exact tendsto_const_nhds
    by_cases hb : limitWalk S x = 0
    · have hz (n) : trunc S n x = 0 :=
        nonpos_iff_eq_zero.mp ((le_iSup (fun m => trunc S m x) n).trans_eq hb)
      simp only [hb,hz,mul_zero]
      exact tendsto_const_nhds
    exact ENNReal.Tendsto.mul (ht x) (.inl ha) (tending h x) (.inl hb)
  apply le_of_tendsto' (tendsto_finsetSum s (fun x _ =>
    ENNReal.Tendsto.mul_const (hm x) (.inr (show ENNReal.ofReal (weight k x) ≠ ⊤ from ENNReal.ofReal_ne_top))))
  intro n
  have he := partial_mode h n
  have hs := partial_sum h n
  have hp := partial_pos h n
  have hh := represented h hs hp he
  have hf (l) : (fourier (partialWalk S n) l).re = approx S n l := by rw [he,Complex.ofReal_re]
  exact (pairing hs hp hf hh k s).trans (ENNReal.ofReal_le_ofReal (walk_drop hd h hu n k))

theorem initial_loss (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hz : z S p = 1) (hc : Common S) : TwoStepLoss S p := by
  intro k _ s
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hh := (initial_line h hn hz).trans (limit_upper h)
  have he (x) : smeared S p x ≤ limitWalk S x :=
    (hh x).trans ((le_add_of_nonneg_left (by exact bot_le) : conv (positiveStep S) (limitWalk S) x ≤
      atom d x + conv (positiveStep S) (limitWalk S) x).trans (super h x))
  have ha (x) : pairLine S p x ≤ conv (positiveStep S) (conv (positiveStep S) (limitWalk S)) x := by
    rw [pairLine,hz,ENNReal.ofReal_one,one_mul]
    exact conv_mono le_rfl hh x
  apply le_trans (sum_le_sum fun x _ => mul_le_mul_left (mul_le_mul' (ha x) (he x)) _)
  refine (limit_pairing hd h hu k s).trans (ENNReal.ofReal_le_ofReal ?_)
  have hg := sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hn k)).2
  exact mul_le_mul_of_nonneg_right
    (hc.e3.trans (by norm_num [Cost.k,Cost.l,Cost.g,Cost.e₃])) hg

end C710.HKS.Double
