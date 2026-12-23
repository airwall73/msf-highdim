module

public import Insertion.CutPartition

@[expose] public section


/-! N29, line 749. Translate the deleted site and retain the reversed incoming direction. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

theorem touch_one (x : Point) (e : Bond) : e ∈ touch {x} ↔ x ∈ e := by
  simp [touch]

def removed (x u y : Point) : Event := {w | Conn (off w {u}) x y}

theorem removed_zero (p : unitInterval) (i : Dir) (y : Point) :
    (law p).real (removed 0 (edge i) y) = restricted p i y := by
  have he (w : Config) : off w {edge i} = {a ∈ w | edge i ∉ a} := by
    ext e
    simp only [off,Set.mem_sdiff,Set.mem_ofPred_eq,touch_one]
  simp only [removed,he]
  rfl

theorem translation (p : unitInterval) (v t y : Point) :
    (law p).real (removed v (v + t) y) = (law p).real (removed 0 t (y-v)) := by
  let a := Equiv.addLeft v
  let g : (graph nnSteps) ≃g (graph nnSteps) :=
    { toEquiv := a
      map_rel_iff' := by
        intro i j
        simp only [graph_adj nn.nonzero nn.symmetric]
        change v + j - (v + i) ∈ nnSteps ↔ _
        rw [add_sub_add_left_eq_sub] }
  let r := BondConfig.relabel (sym2Equiv a)
  have he (w : Config) : off (r w) {v+t} = r (off w {t}) := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [r,off,Set.mem_sdiff,touch_one,BondConfig.mem_relabel_iff,
        sym2Equiv_symm,sym2Equiv_mk,Sym2.mem_iff]
      rw [a.eq_symm_apply,a.eq_symm_apply]
      rfl
  have hpre : r ⁻¹' (removed v (v+t) y) = removed 0 t (y-v) := by
    ext w
    change Conn (off (r w) {v+t}) v y ↔ Conn (off w {t}) 0 (y-v)
    rw [he]
    let e : openGraph (off w {t}) ≃g openGraph (r (off w {t})) :=
      { toEquiv := a
        map_rel_iff' := openGraph_relabel_adj_iff a _ _ _ }
    have h0 : e 0 = v := add_zero v
    have hy : e (y-v) = y := add_sub_cancel _ _
    have h := SimpleGraph.Iso.reachable_iff (φ:=e) (u:=0) (v:=y-v)
    rw [h0,hy] at h
    exact h
  rw [← hpre]
  exact (bondPercolation_real_preimage_relabel_iso g p _).symm

theorem removed_next {p : unitInterval} (hp : p < pc nnSteps) (i : Dir) (u y : Point) :
    (law p).real (removed (next i u) u y) = (shifted hp i).fn (y-u) := by
  have he := translation p (next i u) (edge i) y
  rw [show next i u + edge i = u from sub_add_cancel _ _,removed_zero] at he
  rw [he]
  change restricted p i _ = restricted p i (y-u-edge (rev i))
  rw [opposite,next]
  congr 1
  abel

end Cut

end C710.NoBLE.Directed.Spatial
