module

public import Insertion.StripShortcut
public import Insertion.StripRoll

@[expose] public section


/-! C21 (1159–1173), M13 (1556). Keep both deleted bonds in the
second witness when exposing the first two steps of the first arm. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def splitAt (x : Point) (i k : Dir) :=
  occurs (Witness.join {bonds i k} (Witness.join (leg (edge i+edge k) k x) (avoidPair i k x)))

theorem split_order (p : unitInterval) (x : Point) (i : Dir) (hi : edge i ≠ x) :
    ordered x (rev i) ≤ᵐ[law p] ⋃ k ∈ univ.erase (rev i), splitAt x i k := by
  filter_upwards [ae_edges p] with w hw
  intro ht
  obtain ⟨A,hA,B,hB,hd,ha,hb⟩ := joined_mem.mp ht
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hB
  have hconn : Conn ↑B 0 x := (link hj.1).trans (extend Set.sdiff_subset hj.2)
  let e := s(0,edge i)
  have he : e ∈ A ∧ Conn (↑(A.erase e)) (edge i) x := by
    simpa only [arc,Set.mem_ofPred_eq,zero_add,e,coe_erase,drop] using arm_arc x i hA
  have hh : (↑(A.erase e) : Config) ⊆ (graph nnSteps).edgeSet :=
    fun _ hh => hw (ha (mem_erase.mp hh).2)
  obtain ⟨k,hk⟩ := depart hi hh he.2
  let b := s(edge i,edge i+edge k)
  have hn : k ≠ rev i := by
    rintro rfl
    have h := hk.1
    rw [opposite,add_neg_cancel,Sym2.eq_swap] at h
    exact notMem_erase _ _ h
  let C := (A.erase e).erase b
  have hC : C ∈ leg (edge i+edge k) k x := by
    refine ⟨by rw [add_sub_cancel_right]; exact notMem_erase _ _,?_⟩
    rw [show C = (A.erase e).erase b from rfl,coe_erase]
    exact hk.2
  have hCA : C ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hu : bonds i k ⊆ A := by
    intro t ht
    rcases mem_insert.mp ht with rfl|h
    · exact he.1
    rw [mem_singleton.mp h]
    exact (mem_erase.mp hk.1).2
  have hv := hd.mono_left hu
  refine Set.mem_biUnion (mem_erase.mpr ⟨hn,mem_univ _⟩ : k ∈ univ.erase (rev i))
    (joined_mem.mpr ⟨_,rfl,_,⟨C,hC,B,⟨hv,hconn⟩,hd.mono_left hCA,rfl⟩,?_,
      fun _ hh => ha (hu hh),fun _ hh =>
        (mem_union.mp hh).elim (fun ht => ha (hCA ht)) (fun ht => hb ht)⟩)
  refine Finset.disjoint_union_right.mpr ⟨?_,hv⟩
  refine Finset.disjoint_left.mpr fun t ht hc => ?_
  rcases mem_insert.mp ht with rfl|h
  · exact notMem_erase _ _ (mem_erase.mp hc).2
  rw [mem_singleton.mp h] at hc
  exact notMem_erase _ _ hc

theorem split_cost (hp : (p:ℝ) ≤ 1/2) (x : Point) {i k : Dir} (hk : k ≠ rev i) :
    (law p).real (splitAt x i k) ≤ (p:ℝ)^2 *
      (partialSum p k 4 (x-edge i-edge k)*hit p (avoidPair i k x)) := by
  have ho : hit p {bonds i k} ≤ (p:ℝ)^2 := by
    rw [← two hk,← open_prob (valid i k)]
    refine measureReal_mono ?_
    rintro w ⟨A,hA,hs⟩
    have he : A = bonds i k := hA
    subst A
    exact fun _ hh => (hs hh).1
  rw [← sub_add_eq_sub_sub]
  exact (bk hp _ _).trans (mul_le_mul ho (expand hp _ 4 k _ _) measureReal_nonneg (sq_nonneg _))
end C710.NoBLE.Directed.Spatial.Cut.Strip
