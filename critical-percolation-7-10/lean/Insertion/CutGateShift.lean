module

public import Insertion.CutGateLaw

@[expose] public section


/-! M14, line 1556. Translate the second event back to the root. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Gate

theorem early_map (a : Equiv.Perm Point) {w r : Config}
    (h : ∀ x y, s(a x,a y) ∈ r ↔ s(x,y) ∈ w) (x y : Point) :
    Early r {a x} (a x) (a y) ↔ Early w {x} x y := by
  have conn {w r : Config} (g : ∀ i j, s(a i,a j) ∈ r ↔ s(i,j) ∈ w) (i j) :
      Conn r (a i) (a j) ↔ Conn w i j := by
    let e : openGraph w ≃g openGraph r :=
      { toEquiv := a
        map_rel_iff' := by
          intro u v
          rw [openGraph_adj,openGraph_adj]
          exact and_congr (g u v) a.injective.ne_iff }
    exact SimpleGraph.Iso.reachable_iff (φ:=e)
  have hh (u v) : Hit r {a x} (a x) (a y) (a u) (a v) ↔ Hit w {x} x y u v := by
    have hd (i j) : s(a i,a j) ∈ drop r (a u) (a v) ↔ s(i,j) ∈ drop w u v := by
      simp only [drop,Set.mem_sdiff,h,Set.mem_singleton_iff,Sym2.eq_iff,a.injective.eq_iff]
    have e := conn hd x
    exact ⟨fun b => ⟨(h u v).mp b.occ,(e u).mp b.left,mt (e v).mpr b.right,
      mt (e y).mpr b.cuts,(conn h x u).mp b.good.1,.inl rfl⟩,
      fun b => ⟨(h u v).mpr b.occ,(e u).mpr b.left,mt (e v).mp b.right,
      mt (e y).mp b.cuts,(conn h x u).mpr b.good.1,.inl rfl⟩⟩
  refine ⟨fun b => ⟨⟨(conn h _ _).mp b.1.1,.inl rfl⟩,
    fun u v g => b.2 _ _ ((hh u v).mpr g)⟩,
    fun b => ⟨⟨(conn h _ _).mpr b.1.1,.inl rfl⟩,?_⟩⟩
  intro u v
  obtain ⟨i,rfl⟩ := a.surjective u
  obtain ⟨k,rfl⟩ := a.surjective v
  exact mt (hh i k).mp (b.2 _ _)

theorem recenter (p : unitInterval) (a y : Point) :
    (law p).real {w | Early w {a} a y} = X p root (y-a) := by
  let b := Equiv.addLeft a
  let g : (graph nnSteps) ≃g (graph nnSteps) :=
    { toEquiv := b
      map_rel_iff' := by
        intro i j
        simp only [graph_adj nn.nonzero nn.symmetric]
        change a + j - (a + i) ∈ nnSteps ↔ _
        rw [add_sub_add_left_eq_sub] }
  let r := BondConfig.relabel (sym2Equiv b)
  have he : r ⁻¹' {w | Early w {a} a y} = stop ∅ {0} 0 (y-a) := by
    ext w
    have h (u v) : s(b u,b v) ∈ r w ↔ s(u,v) ∈ w := by
      rw [show r = BondConfig.relabel (sym2Equiv b) by rfl,BondConfig.mem_relabel_iff,
        sym2Equiv_symm,sym2Equiv_mk,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    have hh := early_map b h 0 (y-a)
    rw [show b 0 = a from add_zero _,show b (y-a) = y from add_sub_cancel _ _] at hh
    simpa only [stop,Set.mem_ofPred_eq,Set.mem_preimage,Set.sdiff_empty] using hh
  change _ = (law p).real (stop ∅ {0} 0 (y-a))
  rw [← he]
  exact (bondPercolation_real_preimage_relabel_iso g p _).symm

theorem directed_le (hp : p < pc nnSteps) (i : Dir) (x : Point) :
    |((actual hp 0).directed i).fn x| ≤
      u0 p * |((tree hp none 0).stopped hp).fn (x-edge i)| := by
  rw [abs_directed]
  change (Batch.singleton p (start i)).stopAt x ≤
    u0 p * |(Batch.singleton p root).stopAt (x-edge i)|
  rw [abs_of_nonneg (Batch.stop_nn _ _),Batch.single_stop,Batch.single_stop,
    ← blocked hp i,← recenter]
  exact gate_law _ _ hp (Plaquette.ne_zero i)

end Gate

end C710.NoBLE.Directed.Spatial.Cut
