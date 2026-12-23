module

public import C710.Proofs.TwoLines

@[expose] public section


/-! Exposed triangles, and a triangle joined to its adjacent first block. -/

noncomputable section
namespace C710.Isolation.Deco

open Marks Packing Routes Blocks
open scoped ENNReal

variable {d : ℕ} {D : Deco d} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

/-- L16, lines 220–226. Combine two levels of free coordinates. -/
theorem flatten {α β : Type} {P : Piece} (g : α → β → ℝ≥0∞)
    (h : D.represented dual s w P (∑' p : α × β, g p.1 p.2)) :
    D.represented dual s w P (∑' a, ∑' b, g a b) := by
  rw [ENNReal.tsum_prod'] at h
  exact h

/-- L16, lines 214–218 and 264–265. Translate the triangle root to zero.
Its two other sites remain independent. -/
theorem triangle_sum (hn : D.e ≠ D.f) (k : ℕ) (he : D.e.1 ≠ k) (o : Site d) :
    D.represented dual s w .a (∑' u, D.tri k o u) := by
  let z : Pair d → Rooted (Site d) (root .a) :=
    fun u => ⟨![0,u.1-o,u.2-o],rfl⟩
  apply encode (P := .a) hn [.inl (k,false),.inl (k,true),.inr 0] rfl (by simp) _
    (fun _ => false) (fun _ => 0) z
  · intro u v h
    exact Prod.ext (sub_left_inj.mp (congrArg (fun a => a.val ⟨1,by decide⟩) h))
      (sub_left_inj.mp (congrArg (fun a => a.val ⟨2,by decide⟩) h))
  · intro u
    erw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change _ = D.edge (k,false) false (0-(u.1-o)+0) *
      (D.edge (k,true) false (0-(u.2-o)+0) * (D.T (u.1-o-(u.2-o)+0) * 1))
    simp only [tri,add_zero,zero_sub,neg_sub,sub_sub_sub_cancel_right,mul_one,mul_assoc]
  · simp [valid,Piece.first,Prod.ext_iff,he]

/-- L16, lines 212–213 and 220–226. Place the two sites of the
triangle at vertices 2 and 3, leaving vertex 1 for the tested output. -/
theorem tri_rail (hn : D.e ≠ D.f) (k j : ℕ) (hkj : k ≠ j) (he : D.e.1 = k) (v : Pair d) :
    D.represented dual s w .ab (∑' x, testLine dual s w x *
      ∑' u, D.tri k 0 u * D.rail j false u (shift x v)) := by
  let z : Site d × Pair d → Rooted (Site d) (root .ab) :=
    fun y => ⟨![0,y.1,y.2.1,y.2.2],rfl⟩
  simp_rw [← ENNReal.tsum_mul_left]
  apply flatten
  apply encode (P := .ab) hn [.inl (k,false),.inl (k,true),.inr 0,.inl (j,false),.inl (j,true)]
    rfl (by simp [hkj]) _ (fun i => decide (i=4)) ![0,0,0,-v.1,-v.2,0] z
  · intro u v h
    exact Prod.ext (congrArg (fun a => a.val ⟨1,by decide⟩) h)
      (Prod.ext (congrArg (fun a => a.val ⟨2,by decide⟩) h)
        (congrArg (fun a => a.val ⟨3,by decide⟩) h))
  · rintro ⟨x,u⟩
    erw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change _ = D.edge (k,false) false (0-u.1+0) *
      (D.edge (k,true) false (0-u.2+0) * (D.T (u.1-u.2+0) *
      (D.edge (j,false) false (u.1-x+ -v.1) *
      (D.edge (j,true) true (u.2-x+ -v.2) * testLine dual s w (-(0-x+0))))))
    simp only [tri,rail,shift_fst,shift_snd,zero_sub,add_zero,neg_neg,Bool.not_false,
      show u.1-x+ -v.1 = u.1-(x+v.1) by abel,show u.2-x+ -v.2 = u.2-(x+v.2) by abel]
    ac_rfl
  · cases h : D.e.2
    · exact ⟨0,by decide,by simp,by simp [← he,← h]⟩
    exact ⟨1,by decide,by simp,by simp [← he,← h]⟩

end C710.Isolation.Deco
