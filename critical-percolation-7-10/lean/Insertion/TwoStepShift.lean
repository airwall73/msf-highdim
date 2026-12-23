module

public import Insertion.WalkShift

@[expose] public section


/-! S12 and S14. The two-step angular cost at arbitrary translation,
lines 450–456, 477–486, 491–501. -/
noncomputable section
namespace C710.HKS.Double
open MeasureTheory Torus Numeric Diagrams Inversion Spread Filter Topology Criterion Bootstrap
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem complex_line (h : Admissible S) (hs : Summable (tau S p)) (k : Frequency d) :
    fourier (line S p) k = (product S p k:ℂ) := by
  have he (x) : line S p (-x) = line S p x := by
    have ht := (Blocks.even_lines h p).2 x
    rw [line_eq h,line_eq h] at ht
    exact (ENNReal.ofReal_eq_ofReal_iff (line_pos h _ _) (line_pos h _ _)).mp ht
  rw [← real_fourier he,line_symbol h hs]

theorem two_shift (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p)
    (hi : z S p = 1 ∨ Inside S p) (hc : Common S)
    (k : Frequency d) (hk : k ∈ torusBox d) (y : Site d) :
    conv (lost k (smeared S p)) (pairLine S p) y ≤
      ENNReal.ofReal ((5*Cost.k^2*Cost.l*Cost.g*Cost.e₃)*(1-stepSymbol S k)) := by
  by_cases hk0 : k = 0
  · simp [hk0,lost,weight,Symbol.phase,conv]
  have hgap := (Symbol.gap_pos h.finite hu hk hk0).le
  rcases hi with hz | hi
  · have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
    have hh := (initial_line h hn hz).trans (limit_upper h)
    have he (x) : smeared S p x ≤ limitWalk S x :=
      (hh x).trans ((le_add_of_nonneg_left (by exact bot_le) :
        conv (positiveStep S) (limitWalk S) x ≤
        atom d x + conv (positiveStep S) (limitWalk S) x).trans (super h x))
    have ha (x) : pairLine S p x ≤ conv (positiveStep S) (conv (positiveStep S) (limitWalk S)) x := by
      rw [pairLine,hz,ENNReal.ofReal_one,one_mul]
      exact conv_mono le_rfl hh x
    refine (conv_mono (fun x => mul_le_mul_left (he x) (ENNReal.ofReal (weight k x))) ha y).trans
      ((walk_shift hd h hu k y).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      norm_num [Cost.k,Cost.l,Cost.g,Cost.e₃]; linarith [hc.e3]) hgap
  have hz : 0 ≤ z S p := mul_nonneg (Nat.cast_nonneg _) p.property.1
  have ht := represented h hs (fun x => measureReal_nonneg)
    (v := fun l => (fourier (tau S p) l).re) (fun l => (Inversion.real_tau h p l).symm)
  have hh := shifted (line_sum h hs) (line_pos h p) (complex_line h hs) ht k y
  have he : pairLine S p = fun x => ENNReal.ofReal (z S p ^ 2) *
      conv (positiveStep S) (conv (positiveStep S) (positiveTau S p)) x := by
    funext x
    unfold pairLine smeared
    rw [conv_comm,conv_scale,conv_comm _ (positiveStep S),ENNReal.ofReal_pow hz,sq,mul_assoc]
  rw [he,conv_comm,conv_scale,conv_comm _ (lost k (smeared S p))]
  simp_rw [← line_eq h] at hh
  apply le_trans (mul_le_mul_right hh _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_left (inside_absolute hd h hu hs hb hi k hk hk0 hc)
    (sq_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hi.1 2)
    (by unfold Cost.l Cost.g Cost.e₃; positivity))
  unfold Cost.k
  exact le_of_eq (by ring)

end C710.HKS.Double
