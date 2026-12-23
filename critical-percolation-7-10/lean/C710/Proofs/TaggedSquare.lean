module

public import C710.Proofs.TaggedLines

@[expose] public section


/-! Splitting the decorated crossing layer, with its exact identification. -/

noncomputable section
namespace C710.Isolation.Deco

open Blocks Marks Routes
open scoped ENNReal

variable {d n i : ℕ} (D : Deco d)

def quad (k : ℕ) (u v : Pair d) :=
  D.T (u.1-u.2) * D.edge (k,false) false (u.1-v.2) *
    D.edge (k,true) false (u.2-v.1) * D.T (v.1-v.2)

def hook (k : ℕ) (u : Pair d) (t w : Site d) :=
  D.T (u.2-w) * D.T (w-u.1) * D.T (w-t) * D.edge (k,false) false (u.1-t)

/-- L16, lines 189 and 201–209. If the leading tag is on v=s, the
identified part is exactly zero. A second tag there can be dropped. -/
def branch (k : ℕ) (u v : Pair d) : ℝ≥0∞ :=
  if u.2 = v.1 then
    if D.e = (k,true) then 0 else ∑' w, D.hook k u v.2 w
  else 0

/-- L16, lines 188–189 and 201–204. The two crossing displacements
determine the Q and H contributions to the marked block. -/
theorem split (hi : i < n) (u v : Pair d) :
    (D.chain n).Q i u v ≤ D.quad (2*i+2) u v + D.branch (2*i+2) u v := by
  have h : Routes.crosses n (2*i+2) := by unfold Routes.crosses; omega
  simp only [chain,placed,insertions,hits,original,exitPort,ite_eq_left h,Bool.not_false,
    Bool.not_true,site, Bool.false_eq_true, ↓reduceIte,second,mul_add]
  apply add_le_add
  · unfold quad square T edge
    simp only [Marks.ordinary,Bool.false_eq_true,↓reduceIte]
    exact le_of_eq (by ac_rfl)
  unfold identified branch
  split
  next he =>
    rw [← he,sub_self]
    by_cases hu : D.e = (2*i+2,true)
    · simp [hit,mark,hu]
    rw [ite_eq_right hu]
    have hh : D.hit (2*i+2,true) 0 ≤ 1 := by
      simp [hit,Ne.symm hu,mark]
      split <;> simp
    apply (mul_le_mul' (mul_le_of_le_one_right' hh) le_rfl).trans
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro w
    unfold hook T edge
    simp only [Marks.ordinary,Bool.false_eq_true,↓reduceIte]
    exact le_of_eq (by ac_rfl)
  simp

/-- L16, lines 193–195 and 201–204. Reflection and interchange of
ports preserve the two crossing tags including the glue tag. -/
theorem reverse_cross (h : Admissible D.S) (hi : i < n) (u v : Pair d) :
    (D.chain n).Q i v.swap u.swap = (D.chain n).Q i u v := by
  have hc : Routes.crosses n (2*i+2) := by unfold Routes.crosses; omega
  simp only [chain,placed,insertions,hits,original,exitPort,ite_eq_left hc,Bool.not_false,
    Bool.not_true,site,Bool.false_eq_true,↓reduceIte,Prod.fst_swap,Prod.snd_swap,
    reverse_second (even_lines h D.p).1,hit_flip D _ v.2 u.1,hit_flip D _ v.1 u.2]

end C710.Isolation.Deco
