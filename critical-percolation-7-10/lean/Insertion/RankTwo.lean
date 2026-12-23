module

public import Insertion.FreeInverse

@[expose] public section


/-! R14. The full inverse and the two endpoint corrections, lines 639–640. -/
noncomputable section
namespace C710.Punctured

open Orbit Finset C710.Directed Triangle Numeric

theorem ne : neighbour ≠ 0 := by simp [neighbour]

theorem right_mem : neighbour ∈ near ∅ 0 :=
  mem_near.mpr ⟨by rw [sub_zero]; exact unit_mem 0,notMem_empty _⟩

theorem cut_left : near cut 0 = (near ∅ 0).erase neighbour := by
  ext y
  simp [mem_near,cut,missing,Ne.symm ne,and_comm]

theorem cut_right : near cut neighbour = (near ∅ neighbour).erase 0 := by
  ext y
  simp [mem_near,cut,missing,and_comm]

theorem cut_away {x : Point} (hx : x ≠ 0) (he : x ≠ neighbour) :
    near cut x = near ∅ x := by
  ext y
  simp [mem_near,cut,missing,he,hx]

def atZero (f : Column) := (q*f neighbour - q^2*f 0)/(1-q^2)
def atEnd (f : Column) := (q*f 0 - q^2*f neighbour)/(1-q^2)

def shift (j : ℕ) (f : Column) := atZero f • F j 0 + atEnd f • F j neighbour

variable {n : ℕ} {f : Column}

theorem shift_dies (hn : n ≤ 4) (f : Column) : Dies (shift n f) :=
  ((F_dies hn _).scale _).add ((F_dies hn _).scale _)

theorem lower_shift (hn : n+1 ≤ 4) (f : Column) : L (shift (n+1) f) = shift n f := by
  simp only [shift,map_add,map_smul,lower_F hn]

/-- R14, line 640. The missing summand produces the off-diagonal
coefficient q/(1−q²). Local degree 19 gives the diagonal −q²/(1−q²). -/
theorem lower_U (hn : n+1 ≤ 4) : L (U (n+1)) = U n - shift 0 (U (n+1)) := by
  ext x
  have h := power_eq hn x
  simp only [L_eq,shift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,F_zero]
  by_cases hx : x = 0
  · subst x
    rw [cut_left,card_erase_of_mem right_mem,size_full,sum_erase_eq_sub right_mem] at h
    norm_num [alpha,atZero,atEnd,ne,Ne.symm ne,q,v] at h ⊢
    linarith
  by_cases he : x = neighbour
  · subst x
    have hm := reverse right_mem
    rw [cut_right,card_erase_of_mem hm,size_full,sum_erase_eq_sub hm] at h
    norm_num [alpha,atZero,atEnd,ne,q,v] at h ⊢
    linarith
  rw [cut_away hx he,size_full] at h
  norm_num [alpha,hx,he,q,v] at h ⊢
  linarith

/-- R15, lines 640–643. Three successive applications of the inverse
give the coefficients of the rank-two resolvent to second order. -/
theorem first_column : U 1 = F 1 neighbour - shift 1 (U 1) := by
  apply unique (U_dies (by decide)) ((F_dies (by decide) _).sub (shift_dies (by decide) _))
  rw [lower_U (n := 0) (by decide),U_zero,map_sub,lower_F (n := 0) (by decide),
    lower_shift (n := 0) (by decide)]

theorem second_column : U 2 = F 2 neighbour - shift 2 (U 1) - shift 1 (U 2) := by
  apply unique (U_dies (by decide))
    (((F_dies (by decide) _).sub (shift_dies (by decide) _)).sub (shift_dies (by decide) _))
  rw [lower_U (n := 1) (by decide),map_sub,map_sub,lower_F (n := 1) (by decide),
    lower_shift (n := 1) (by decide),lower_shift (n := 0) (by decide),← first_column]

theorem third_column :
    U 3 = F 3 neighbour - shift 3 (U 1) - shift 2 (U 2) - shift 1 (U 3) := by
  apply unique (U_dies (by decide)) ((((F_dies (by decide) _).sub
    (shift_dies (by decide) _)).sub (shift_dies (by decide) _)).sub (shift_dies (by decide) _))
  rw [lower_U (n := 2) (by decide),map_sub,map_sub,map_sub,lower_F (n := 2) (by decide),
    lower_shift (n := 2) (by decide),lower_shift (n := 1) (by decide),
    lower_shift (n := 0) (by decide),← second_column]

end C710.Punctured
