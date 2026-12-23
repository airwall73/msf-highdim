module

public import Insertion.CutFlow

@[expose] public section


/-! M13, line 1556. Find two directed unit flows sharing no arc.
The second flow is allowed to cross a used bond in reverse. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Flow
open Percolation Orbit Finset SimpleGraph
open Classical

variable {x y : Point} {w : Config} {A B : Arcs}

theorem crossing (h : Conn w x y) {S : Vert} (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ s(a,b) ∈ w := by
  by_contra! hn
  exact hy (follow (P:=fun a => a ∈ S) h hx fun a b ha he => by
    by_contra hb
    exact hn a b ha hb he)

theorem survives (h : Early w {x} x y) (u v : Point) : Conn (drop w u v) x y := by
  by_contra hy
  let S := side w x u v
  obtain ⟨a,b,ha,hb,e⟩ := crossing h.1.1 (S:=S) (mem_openCluster_self _ _) hy
  have he : s(a,b) = s(u,v) := by
    by_contra hh
    exact hb (Reachable.trans ha (link ⟨e,hh⟩))
  have hh : side w x a b = S := by unfold S side drop; rw [he]
  exact h.2 a b ⟨e,hh.symm ▸ ha,by rw [hh]; exact hb,by rw [hh]; exact hy,
    extend Set.sdiff_subset ha,.inl rfl⟩

theorem residual (h : Early w {x} x y)
    (r : Route (fun t => bond t ∈ w) x y A) (S : Vert) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ (bond (a,b) ∈ w ∧ (a,b) ∉ A) := by
  by_contra! hn
  obtain ⟨a,b,ha,hb,e⟩ := crossing h.1.1 hx hy
  obtain ⟨c,d,hc,hd,g⟩ := crossing (survives h a b) hx hy
  have h₁ := hn a b ha hb e
  have h₂ := hn c d hc hd g.1
  have he : (a,b) ≠ (c,d) := by
    rintro h
    exact g.2 (congrArg bond h.symm)
  have hsub : {(a,b),(c,d)} ⊆ A := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact h₁
    exact h₂
  have ht : 2 ≤ flux A S := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=changeAt S) hsub ?_)
    · simp [sum_pair he,changeAt,flag,ha,hb,hc,hd]
    rintro ⟨i,j⟩ hj _
    have H : j ∈ S → i ∈ S := fun h => by
      by_contra hi
      have hw : s(j,i) ∈ w := by rw [Sym2.eq_swap]; exact r.allowed _ hj
      exact r.simple _ hj (hn j i h hi hw)
    simp only [changeAt,flag]
    split_ifs <;> norm_num
    all_goals tauto
  rw [r.net] at ht
  simp [flag,hx,hy] at ht

theorem reduce (A : Arcs) :
    ∃ F ⊆ A, Oriented F ∧ ∀ S, flux F S = flux A S := by
  let C := A.filter fun t => t.swap ∈ A
  have he (S : Vert) : flux C S = 0 := by
    have eq : (∑ t ∈ C, changeAt S t) = ∑ t ∈ C, -changeAt S t := by
      apply sum_nbij' Prod.swap Prod.swap
      · intro t ht; simp [C] at ht ⊢; exact ht.symm
      · intro t ht; simp [C] at ht ⊢; exact ht.symm
      · simp
      · simp
      intro t _
      simp [changeAt]
    rw [sum_neg_distrib] at eq
    unfold flux
    omega
  refine ⟨A \ C,sdiff_subset,?_,fun S => ?_⟩
  · intro t ht hs
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,(mem_sdiff.mp hs).1⟩)
  have hs := sum_sdiff (show C ⊆ A from filter_subset _ _) (f:=changeAt S)
  rw [← flux,← flux,he,add_zero] at hs
  exact hs

theorem augment (h : Early w {x} x y) :
    ∃ F : Arcs, (∀ t ∈ F, bond t ∈ w) ∧ Oriented F ∧
      ∀ S, flux F S = 2*(flag S x - flag S y) := by
  obtain ⟨A,r⟩ := route_of_crossing (R:=fun t => bond t ∈ w) (x:=x) (y:=y)
    (fun _ hx hy => crossing h.1.1 hx hy)
  obtain ⟨B,t⟩ := route_of_crossing (R:=fun e => bond e ∈ w ∧ e ∉ A) (residual h r)
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb => (t.allowed _ hb).2 ha)
  obtain ⟨F,hf,ho,he⟩ := reduce (A ∪ B)
  refine ⟨F,fun e h => (mem_union.mp (hf h)).elim (r.allowed e) (fun g => (t.allowed e g).1),
    ho,fun S => ?_⟩
  rw [he,flux,sum_union hd,← flux,← flux,r.net,t.net,two_mul]

end C710.NoBLE.Directed.Spatial.Cut.Flow
