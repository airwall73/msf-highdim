module

public import C710.Proofs.EndGraphs
public import C710.Proofs.TaggedSquare

@[expose] public section


/-! The one-ended Q and H sums in §2.2. -/

noncomputable section
namespace C710.Isolation.Deco

open Marks Packing Routes Blocks
open scoped ENNReal

variable {d : ℕ} {D : Deco d} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

/-- L16, lines 188–189 and 264–275. One-ended Q with two independent crossing edges. -/
theorem bq_sum (hn : D.e ≠ D.f) (k j : ℕ) (hkj : k ≠ j)
    (hk : D.e.1 ≠ k) (hj : D.e.1 ≠ j) (r : Bool) (c : Pair d) :
    D.represented dual s w .bq (∑' u, ∑' v,
      D.rail k r c u * D.quad j u v) := by
  let m : Pair d × Pair d → Rooted (Site d) (root .bq) :=
    fun y => ⟨![0,y.1.1,y.1.2,y.2.1,y.2.2],rfl⟩
  apply flatten
  apply encode (P := .bq) hn [.inl (k,r),.inl (k,(!r)),.inr 0,.inl (j,false),.inl (j,true),.inr 1]
    rfl (by cases r <;> simp [hkj]) _ (fun i => if i=0 then r else if i=1 then !r else false)
    ![c.1,c.2,0,0,0,0,0] m
  · intro u v h
    exact Prod.ext (Prod.ext (congrArg (fun a => a.val ⟨1,by decide⟩) h)
      (congrArg (fun a => a.val ⟨2,by decide⟩) h))
      (Prod.ext (congrArg (fun a => a.val ⟨3,by decide⟩) h)
      (congrArg (fun a => a.val ⟨4,by decide⟩) h))
  · rintro ⟨u,v⟩
    erw [Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change _ = D.edge (k,r) r (0-u.1+c.1) *
      (D.edge (k,(!r)) (!r) (0-u.2+c.2) *
      (D.T (u.1-u.2+0) *
      (D.edge (j,false) false (u.1-v.2+0) *
      (D.edge (j,true) false (u.2-v.1+0) *
      (D.T (v.1-v.2+0) * 1)))))
    simp only [rail,quad,zero_sub,add_zero,mul_one,
      show -u.1+c.1 = c.1-u.1 by abel,show -u.2+c.2 = c.2-u.2 by abel]
    ac_rfl
  · simp [valid,Piece.first,Prod.ext_iff,hk,hj]

/-- L16, lines 188–189 and 264–275. One-ended H with the common site v=s and the extra vertex w. -/
theorem bh_sum (hn : D.e ≠ D.f) (k j : ℕ) (hkj : k ≠ j)
    (hk : D.e.1 ≠ k) (hj : D.e.1 ≠ j) (r : Bool) (c : Pair d) :
    D.represented dual s w .bh (∑' u, ∑' t, ∑' z,
      D.rail k r c u * D.hook j u t z) := by
  let m : (Pair d × Site d) × Site d → Rooted (Site d) (root .bh) :=
    fun y => ⟨![0,y.1.1.1,y.1.1.2,y.2,y.1.2],rfl⟩
  apply flatten
  apply flatten
  apply encode (P := .bh) hn [.inl (k,r),.inl (k,(!r)),.inr 0,.inr 1,.inr 2,.inl (j,false)]
    rfl (by cases r <;> simp [hkj]) _ (fun i => if i=0 then r else if i=1 then !r else false)
    ![c.1,c.2,0,0,0,0,0] m
  · intro u v h
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun a => a.val ⟨1,by decide⟩) h)
      (congrArg (fun a => a.val ⟨2,by decide⟩) h))
      (congrArg (fun a => a.val ⟨4,by decide⟩) h))
      (congrArg (fun a => a.val ⟨3,by decide⟩) h)
  · rintro ⟨⟨u,t⟩,z⟩
    erw [Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
    change _ = D.edge (k,r) r (0-u.1+c.1) *
      (D.edge (k,(!r)) (!r) (0-u.2+c.2) *
      (D.T (u.2-z+0) *
      (D.T (z-u.1+0) *
      (D.T (z-t+0) *
      (D.edge (j,false) false (u.1-t+0) * 1)))))
    simp only [rail,hook,zero_sub,add_zero,mul_one,
      show -u.1+c.1 = c.1-u.1 by abel,show -u.2+c.2 = c.2-u.2 by abel]
    ac_rfl
  · simp [valid,Piece.first,Prod.ext_iff,hk,hj]

end C710.Isolation.Deco
