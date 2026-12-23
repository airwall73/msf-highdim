module

public import Insertion.StripPeel

@[expose] public section


/-! C20–C21 (1156–1173), M13 (1556). When a witness has reached
its endpoint in two steps, both of its bonds are unavailable to
the other arm. Deduct the event opened by those two bonds alone. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
variable {i k : Dir}

def bonds (i k : Dir) : Finset Bond := {s(0,edge i),s(edge i,edge i+edge k)}

theorem valid (i k : Dir) : (bonds i k:Config) ⊆ (graph nnSteps).edgeSet := by
  intro e he
  rcases mem_insert.mp he with rfl|h
  · simpa using Plaquette.near i 0
  rw [mem_singleton.mp h]
  exact Plaquette.near _ _

theorem two (hk : k ≠ rev i) : (bonds i k).card = 2 := by
  have hn : edge i + edge k ≠ 0 := by
    intro he
    apply hk
    apply edge_inj
    rw [opposite]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  have he : s(0,edge i) ≠ s(edge i,edge i+edge k) := by
    rw [Ne,Sym2.eq_iff]
    exact fun h => h.elim (fun a => Plaquette.ne_zero i a.1.symm) (fun a => hn a.1.symm)
  simp [bonds,he]

def avoidPair (i k : Dir) (x : Point) : Witness.Family :=
  {B | Disjoint (bonds i k) B ∧ Conn ↑B 0 x}

def tip (p : unitInterval) (x : Point) := T p x - (p:ℝ)^2*(1-T p x)

theorem avoid_le (p : unitInterval) (i k : Dir) (x : Point) :
    hit p (avoidPair i k x) ≤ T p x :=
  measureReal_mono fun _ ⟨_,hA,ho⟩ => extend (fun _ ht => (ho ht).1) hA.2

theorem shortcut (p : unitInterval) (hk : k ≠ rev i) {x : Point} (hx : edge i+edge k = x) :
    hit p (avoidPair i k x) ≤ tip p x := by
  let K := bonds i k
  let F := {w : Config | Conn (w \ (K:Config)) 0 x}
  have hm : MeasurableSet F := ((conn_meas _ _).comp (mask_meas _)).setOf
  have hl : DeterminedBy F (K:Config)ᶜ := by
    rw [determinedBy_iff]
    intro w r H
    change Conn (w ∩ (K:Config)ᶜ) _ _ ↔ Conn (r ∩ (K:Config)ᶜ) _ _
    rw [H]
  have he : (law p).real (opened K ∩ F) = (law p).real (opened K)*(law p).real F := by
    unfold law bondLaw
    exact bondPercolation_real_inter_of_disjoint _ _ disjoint_compl_right (local_open K) hl
      (local_open K).measurableSet_of_finset hm
  have hu : (law p).real (opened K ∪ F) ≤ T p x := by
    refine measureReal_mono ?_
    rintro w (hw|hw)
    · subst x
      exact (link (x:=0) (y:=edge i) (hw (by simp [K,bonds]))).trans
        (link (hw (by simp [K,bonds])))
    exact extend Set.sdiff_subset hw
  have hs : occurs (avoidPair i k x) ⊆ F := by
    rintro w ⟨B,⟨hd,hc⟩,hg⟩
    exact extend (r:=(B:Config)) (fun e hh =>
      ⟨(hg hh).1,fun h => Finset.disjoint_left.mp hd h hh⟩) hc
  apply (measureReal_mono hs).trans
  have ha : (law p).real F ≤ T p x := measureReal_mono fun _ h => extend Set.sdiff_subset h
  have hv := measureReal_union_add_inter (μ:=law p) (s:=opened K) hm
  rw [he,open_prob (valid i k),two hk] at hv
  unfold tip
  linarith only [hv,hu,mul_le_mul_of_nonneg_left ha (sq_nonneg (p:ℝ))]
end C710.NoBLE.Directed.Spatial.Cut.Strip
