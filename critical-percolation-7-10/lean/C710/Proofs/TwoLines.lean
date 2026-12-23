module

public import C710.Proofs.Labels

@[expose] public section


/-! The two-line graph of §2.2 with independently translated parallel edges. -/

noncomputable section
namespace C710.Isolation.Deco

open Marks Packing Routes Blocks
open scoped ENNReal

variable {d : ℕ} {D : Deco d} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

/-- L16, lines 187, 211–212 and 264–265. The output x supplies
the only free vertex in b. The two offsets are unrelated. -/
theorem parallel (hn : D.e ≠ D.f) (k : ℕ) (he : D.e.1 = k) (u v : Pair d) :
    D.represented dual s w .b (∑' x, testLine dual s w x * D.rail k false u (shift x v)) := by
  let z : Site d → Rooted (Site d) (root .b) := fun x => ⟨![0,x],rfl⟩
  apply encode (P := .b) hn [.inl (k,false),.inl (k,true)] rfl (by simp) _
    (fun i => decide (i=1)) ![u.1-v.1,u.2-v.2,0] z
  · intro x y h
    exact congrArg (fun a => a.val ⟨1,by decide⟩) h
  · intro x
    erw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change _ = D.edge (k,false) false (0-x+(u.1-v.1)) *
      (D.edge (k,true) true (0-x+(u.2-v.2)) * testLine dual s w (-(0-x+0)))
    simp only [rail,shift_fst,shift_snd,zero_sub,add_zero,neg_neg,Bool.not_false,
      show -x+(u.1-v.1) = u.1-(x+v.1) by abel,show -x+(u.2-v.2) = u.2-(x+v.2) by abel]
    ac_rfl
  · cases h : D.e.2
    · exact ⟨0,by decide,by simp,by simp [← he,← h]⟩
    exact ⟨1,by decide,by simp,by simp [← he,← h]⟩

end C710.Isolation.Deco
