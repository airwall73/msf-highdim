module

public import Insertion.TollView

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Transport restricted connections and both fixed profiles by rotations about any pivot. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

namespace Pivot

variable (i : Dir) (r : Point)

def act : Equiv.Perm Point := (Equiv.subRight r).trans
  ((align i).a.toEquiv.trans (Equiv.addRight r))

theorem act_eq (x : Point) : act i r x = (align i).a (x-r) + r := rfl

theorem sub (x y : Point) : act i r x - act i r y = (align i).a (x-y) := by
  rw [act_eq,act_eq,add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right]

theorem move (k : Dir) (x : Point) :
    next ((align i).dir k) (act i r x) = act i r (next k x) := by
  rw [next,Motion.aligned,act_eq,act_eq,next,show x-edge k-r=x-r-edge k by abel]
  simp only [map_sub]
  abel

theorem fix : act i r r = r := by simp [act_eq]

def Agrees (B D : Config) := ∀ x y, s(act i r x,act i r y) ∈ D ↔ s(x,y) ∈ B

theorem empty : Agrees i r ∅ ∅ := fun _ _ => Iff.rfl

theorem one (x : Point) : Agrees i r (touch {x}) (touch {act i r x}) := by
  intro u v
  simp [touch,Sym2.mem_iff,(act i r).injective.eq_iff]

variable {i r} {B D : Config}

theorem Agrees.add (h : Agrees i r B D) (x : Point) :
    Agrees i r (B ∪ touch {x}) (D ∪ touch {act i r x}) :=
  fun u v => or_congr (h u v) (one i r x u v)

theorem Agrees.res (h : Agrees i r B D) (p : unitInterval) (x y : Point) :
    restricted p D (act i r x) (act i r y) = restricted p B x y := by
  let f := act i r
  let φ : graph nnSteps ≃g graph nnSteps :=
    { toEquiv := f
      map_rel_iff' := by
        intro u v
        rw [graph_adj nn.nonzero nn.symmetric,graph_adj nn.nonzero nn.symmetric]
        change act i r v - act i r u ∈ nnSteps ↔ _
        rw [sub,Motion.preserves] }
  let L := BondConfig.relabel (sym2Equiv f)
  have he (w : Config) (u v : Point) : s(f u,f v) ∈ L w ↔ s(u,v) ∈ w := by
    unfold L
    rw [BondConfig.mem_relabel_iff,sym2Equiv_symm,sym2Equiv_mk,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hh : L ⁻¹' {w | Conn (w \ D) (f x) (f y)} = {w | Conn (w \ B) x y} := by
    ext w
    let a : openGraph (w \ B) ≃g openGraph (L w \ D) :=
      { toEquiv := f
        map_rel_iff' := by
          intro u v
          rw [openGraph_adj,openGraph_adj]
          exact and_congr (and_congr (he w u v) (not_congr (h u v))) f.injective.ne_iff }
    exact SimpleGraph.Iso.reachable_iff (φ:=a)
  rw [restricted,restricted,← hh]
  exact (bondPercolation_real_preimage_relabel_iso φ p _).symm

variable (i r)

theorem reduced_map (p : unitInterval) (n : ℕ) (x : Point) :
    reduced p n ((align i).a x) = reduced p n x := by
  apply congrArg ENNReal.toReal
  apply Prefixes.invariant_power
  intro y
  by_cases he : y = 0
  · simp [he]
  have ht := Rotations.tau_invariant Bootstrap.nn_admissible p (align i).a
    (align i).preserves y
  simp only [U,puncture,map_eq_zero_iff _ (align i).a.injective,ite_eq_right he]
  exact ht

def stable (H : Feed) := ∀ k u a, H ((align i).dir k) (act i r u) (act i r a) = H k u a

theorem limb_map (p : unitInterval) (n : ℕ) : stable i r (limb p n) := by
  intro k u a
  simp only [limb,(act i r).injective.eq_iff,move,(one i r u).res,sub,reduced_map]

theorem values (p : unitInterval) (v : Factors) : stable i r (v.value p) := by
  intro k u a
  simp only [Factors.value,combineRows,limb_map i r p 0 k u a,limb_map i r p 1 k u a,
    limb_map i r p 2 k u a,limb_map i r p 3 k u a]

end Pivot

end C710.NoBLE.Directed.Spatial.Cut.Strip
