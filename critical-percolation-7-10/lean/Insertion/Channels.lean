module

public import Insertion.RankTwo

@[expose] public section


/-! R15–R16. Evaluation on the two parity channels, lines 640–644. -/
noncomputable section
namespace C710.Punctured

open Orbit Numeric Triangle Finset

attribute [local irreducible] sites

variable {s : ℝ} {n : ℕ}

def test (s : ℝ) (f : Column) := f neighbour + s * f 0
def price (s : ℝ) := s*q/(1+s*q)
def mode (s : ℝ) (n : ℕ) := test s (F n neighbour)

theorem parity_shift (hs : s = 1 ∨ s = -1) (hn : n ≤ 4) (f : Column) :
    test s (shift n f) = price s * mode s n * test s f := by
  have he : coeff n 0 (-neighbour) = coeff n 0 neighbour := by
    have hu := (order (show 2*n < 10 by omega)).1.decreasing
    exact le_antisymm (hu _ _ (by simp)) (hu _ _ (by simp))
  rcases hs with rfl | rfl <;>
    simp only [mode,test,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,F,sub_zero,zero_sub,
      sub_self,he,price,atZero,atEnd,q,v] <;> ring

theorem test_sub (s : ℝ) (f g : Column) : test s (f-g) = test s f - test s g := by
  simp only [test,Pi.sub_apply]
  ring

theorem evaluate {a b d c u v w : ℝ} (hh : 1+c*a ≠ 0)
    (h1 : u = a-c*a*u) (h2 : v = b-c*b*u-c*a*v)
    (h3 : w = d-c*d*u-c*b*v-c*a*w) :
    w = channel c a b d := by
  have hu : u = a/(1+c*a) := (eq_div_iff hh).mpr (by linear_combination h1)
  have hv : v = b/(1+c*a)^2 := by
    rw [hu] at h2
    have ht := h2
    field_simp at ht
    field_simp
    linear_combination ht
  rw [hu,hv] at h3
  unfold channel
  field_simp at h3 ⊢
  linear_combination h3

theorem cubic (hs : s = 1 ∨ s = -1) (hh : 1+price s*mode s 1 ≠ 0) :
    test s (U 3) = channel (price s) (mode s 1) (mode s 2) (mode s 3) := by
  apply evaluate (u := test s (U 1)) (v := test s (U 2)) hh
  · have h := congrArg (test s) first_column
    rw [test_sub,parity_shift hs (by decide)] at h
    exact h
  · have h := congrArg (test s) second_column
    rw [test_sub,test_sub,parity_shift hs (by decide),parity_shift hs (by decide)] at h
    exact h
  have h := congrArg (test s) third_column
  rw [test_sub,test_sub,test_sub,parity_shift hs (by decide),parity_shift hs (by decide),
    parity_shift hs (by decide)] at h
  exact h

theorem adjacent (hn : n+1 ≤ 4) :
    coeff (n+1) 0 neighbour = coeff (n+1) 0 0 - coeff n 0 0 := by
  have hh (y : Point) (hy : y ∈ nn.finite.toFinset) :
      coeff (n+1) 0 (0-y) = coeff (n+1) 0 neighbour := by
    have hm : 0-y ∈ sites neighbour := by
      rw [sites_neighbour (show neighbour ∈ nnSteps from unit_mem 0),nn.finite.mem_toFinset,
        zero_sub]
      exact nn.symmetric _ (nn.finite.mem_toFinset.mp hy)
    obtain ⟨σ,ε,he⟩ := (mem_sites neighbour (0-y)).mp hm
    rw [← he]
    exact (order (show 2*(n+1) < 10 by omega)).1.invariant σ ε _
  have hd := Symbol.card_pos nn.finite ⟨_,unit_mem 0⟩
  rw [← recursion hn,ReturnCertificate.advance hn,Lace.average_sum nn.finite,
    sum_congr rfl hh,sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ nn.finite]
  exact (inv_mul_cancel_left₀ hd.ne' _).symm

theorem plus (hn : n+1 ≤ 4) :
    mode 1 (n+1) = alpha^(n+1)*(2*coeff (n+1) 0 0 - coeff n 0 0) := by
  simp only [mode,test,F,sub_self,sub_zero,adjacent hn]
  ring

theorem minus (hn : n+1 ≤ 4) :
    mode (-1) (n+1) = alpha^(n+1)*coeff n 0 0 := by
  simp only [mode,test,F,sub_self,sub_zero,adjacent hn]
  ring

theorem parity_cube : U 3 0 = entry := by
  have hp := plus (n := 0) (by decide)
  have hm := minus (n := 0) (by decide)
  rw [Triangle.delta] at hp hm
  norm_num at hp hm
  have h1 : 1+price 1*mode 1 1 ≠ 0 := by
    rw [hp]
    norm_num [price,q,v,alpha]
    linarith [ReturnCertificate.first_bound.1]
  have h2 : 1+price (-1)*mode (-1) 1 ≠ 0 := by
    rw [hm]
    norm_num [price,q,v,alpha]
  have p := cubic (Or.inl rfl) h1
  have m := cubic (Or.inr rfl) h2
  rw [hp,plus (n := 1) (by decide),plus (n := 2) (by decide)] at p
  rw [hm,minus (n := 1) (by decide),minus (n := 2) (by decide)] at m
  simp only [price,one_mul,neg_one_mul,← sub_eq_add_neg] at p m
  rw [entry,parity_value,← p,← m]
  unfold test
  ring

/-- R16, line 644. The half difference is the actual directed
off-diagonal cube, with all infinite sums proved finite. -/
theorem resolvent : Resolvent := by
  unfold Resolvent
  rw [← column_three,← parity_cube,U,ENNReal.ofReal_toReal (finite (by decide) _)]

end C710.Punctured
