module

public import C710.Proofs.EndGraphs
public import C710.Proofs.TaggedSquare

@[expose] public section


/-! The two-ended Q and H sums in §2.2. -/

noncomputable section
namespace C710.Isolation.Deco

open Marks Packing Routes Blocks
open scoped ENNReal

variable {d : ℕ} {D : Deco d} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

/-- L16, lines 188–189 and 264–275. Two-ended Q with two independent crossing edges. -/
theorem bqb_sum (hn : D.e ≠ D.f) (k j l : ℕ) (hkj : k ≠ j)
    (hkl : k ≠ l) (hjl : j ≠ l) (he : D.e.1 = j) (c b : Pair d) :
    D.represented dual s w .bqb (∑' x, ∑' u, ∑' v,
      testLine dual s w x * (D.rail k false c u * D.quad j u v * D.rail l false v (shift x b))) := by
  let m : (Site d × Pair d) × Pair d → Rooted (Site d) (root .bqb) :=
    fun y => ⟨![0,y.1.1,y.1.2.1,y.1.2.2,y.2.1,y.2.2],rfl⟩
  apply flatten
  apply flatten
  apply encode (P := .bqb) hn [.inl (k,false),.inl (k,true),.inr 0,.inl (j,false),.inl (j,true),.inr 1,
    .inl (l,false),.inl (l,true)]
    rfl (by simp [hkj,hkl,hjl]) _ (fun i => decide (i=1 ∨ i=7))
    ![c.1,c.2,0,0,0,0,-b.1,-b.2,0] m
  · intro u v h
    exact Prod.ext (Prod.ext (congrArg (fun a => a.val ⟨1,by decide⟩) h)
      (Prod.ext (congrArg (fun a => a.val ⟨2,by decide⟩) h)
      (congrArg (fun a => a.val ⟨3,by decide⟩) h)))
      (Prod.ext (congrArg (fun a => a.val ⟨4,by decide⟩) h)
      (congrArg (fun a => a.val ⟨5,by decide⟩) h))
  · rintro ⟨⟨x,u⟩,v⟩
    erw [Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change _ = D.edge (k,false) false (0-u.1+c.1) *
      (D.edge (k,true) true (0-u.2+c.2) *
      (D.T (u.1-u.2+0) *
      (D.edge (j,false) false (u.1-v.2+0) *
      (D.edge (j,true) false (u.2-v.1+0) *
      (D.T (v.1-v.2+0) *
      (D.edge (l,false) false (v.1-x+ -b.1) *
      (D.edge (l,true) true (v.2-x+ -b.2) * testLine dual s w (-(0-x+0)))))))))
    simp only [rail,quad,zero_sub,add_zero,shift_fst,shift_snd,neg_neg,Bool.not_false,
      show -u.1+c.1 = c.1-u.1 by abel,show -u.2+c.2 = c.2-u.2 by abel,
      show v.1-x+ -b.1 = v.1-(x+b.1) by abel,show v.2-x+ -b.2 = v.2-(x+b.2) by abel]
    ac_rfl
  · cases h : D.e.2
    · exact ⟨3,by decide,by simp,by simp [← he,← h]⟩
    exact ⟨4,by decide,by simp,by simp [← he,← h]⟩

/-- L16, lines 188–189 and 264–275. Two-ended H with the common site v=s and the extra vertex w. -/
theorem bhb_sum (hn : D.e ≠ D.f) (k j l : ℕ) (hkj : k ≠ j)
    (hkl : k ≠ l) (hjl : j ≠ l) (he : D.e = (j,false)) (c b : Pair d) :
    D.represented dual s w .bhb (∑' x, ∑' u, ∑' t, ∑' z,
      testLine dual s w x * (D.rail k false c u * D.hook j u t z * D.rail l false (u.2,t) (shift x b))) := by
  let m : ((Site d × Pair d) × Site d) × Site d → Rooted (Site d) (root .bhb) :=
    fun y => ⟨![0,y.1.1.1,y.1.1.2.1,y.1.1.2.2,y.2,y.1.2],rfl⟩
  apply flatten
  apply flatten
  apply flatten
  apply encode (P := .bhb) hn [.inl (k,false),.inl (k,true),.inr 0,.inr 1,.inr 2,.inl (j,false),
    .inl (l,false),.inl (l,true)]
    rfl (by simp [hkj,hkl,hjl]) _ (fun i => decide (i=1 ∨ i=7))
    ![c.1,c.2,0,0,0,0,-b.1,-b.2,0] m
  · intro u v h
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun a => a.val ⟨1,by decide⟩) h)
      (Prod.ext (congrArg (fun a => a.val ⟨2,by decide⟩) h)
      (congrArg (fun a => a.val ⟨3,by decide⟩) h)))
      (congrArg (fun a => a.val ⟨5,by decide⟩) h))
      (congrArg (fun a => a.val ⟨4,by decide⟩) h)
  · rintro ⟨⟨⟨x,u⟩,t⟩,z⟩
    erw [Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change _ = D.edge (k,false) false (0-u.1+c.1) *
      (D.edge (k,true) true (0-u.2+c.2) *
      (D.T (u.2-z+0) *
      (D.T (z-u.1+0) *
      (D.T (z-t+0) *
      (D.edge (j,false) false (u.1-t+0) *
      (D.edge (l,false) false (u.2-x+ -b.1) *
      (D.edge (l,true) true (t-x+ -b.2) * testLine dual s w (-(0-x+0)))))))))
    simp only [rail,hook,zero_sub,add_zero,shift_fst,shift_snd,neg_neg,Bool.not_false,
      show -u.1+c.1 = c.1-u.1 by abel,show -u.2+c.2 = c.2-u.2 by abel,
      show u.2-x+ -b.1 = u.2-(x+b.1) by abel,show t-x+ -b.2 = t-(x+b.2) by abel]
    ac_rfl
  · exact ⟨5,by decide,by simp,by simp [he]⟩

end C710.Isolation.Deco
