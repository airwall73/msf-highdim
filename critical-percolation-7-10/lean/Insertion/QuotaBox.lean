module

public import Insertion.QuotaCheck

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A single finite set suffices for testing both price profiles, including both marked sums. -/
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

variable {A D K Z : Finset Point} {H : Feed} {b : ℝ}

theorem box_arrive (hn : 0 ≤ H) (ha : A ⊆ D) (p : unitInterval)
    (B : Config) (u z : Point) (i : Dir) : arrive p A H B u z i ≤ arrive p D H B u z i := by
  unfold arrive
  exact sum_le_sum_of_subset_of_nonneg ha fun x _ _ =>
    ite_nonneg le_rfl (mul_nonneg (res_nn _ _ _ _) (hn _ _ _))

theorem box_visit (hn : 0 ≤ H) (ha : A ⊆ D) (p : unitInterval) (B : Config) (u z : Point) :
    visit p A H B u z ≤ visit p D H B u z :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => box_arrive hn ha p B u z i) p.property.1

theorem box_toll (hn : 0 ≤ H) (ha : A ⊆ D) (hz : Z ⊆ D)
    {o : Node} {e : MarkPrice} {m : ℝ} {f : Test}
    (he : PriceCap e m f) (g r u : Point) :
    lineToll p A H g o r u e Z ≤ lineToll p D H g o r u e D := by
  have hh : previous p A H u r ≤ previous p D H u r :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg ha
      fun x _ _ => ite_nonneg (hn _ _ _) le_rfl) p.property.1
  have hv (z) : 0 ≤ pointPrice e o.origin z :=
    le_min zero_le_one (ite_nonneg he.pn (he.mn _))
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (shiftFee_nn _ _ _)) he.pn) ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hz fun z _ _ =>
    mul_nonneg (hv z) (mul_nonneg (shiftFee_nn _ _ _) (visit_nn hn _ _ _ _ _)))
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (box_visit hn ha _ _ _ _) (shiftFee_nn _ _ _)) (hv z)

theorem box_branch_nn (hn : 0 ≤ H) (g : Point) (o : Node) (r a u t : Point) (Z : Finset Point) :
    0 ≤ forkToll p A H g o r a u t Z := by
  rw [forkToll]
  split
  · exact lineToll_nonneg hn (split_frame _ _ _ _ _) _ _ _ _
  exact le_rfl

theorem box_impulse (h : Zone p j) (hn : 0 ≤ H) (ha : A ⊆ D) (hk : K ⊆ D)
    (hz : Z ⊆ D) (g : Point) : impulse p A H g K Z ≤ impulse p D H g D D := by
  intro i r a
  rw [impulse,impulse]
  split
  · exact le_rfl
  refine add_le_add ?_ (div_le_div_of_nonneg_right ?_ (by norm_num))
  · rw [jointToll,jointToll]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ha fun u _ _ =>
      lineToll_nonneg hn (common_frame h _ _ _) _ _ _ _)
    exact sum_le_sum fun u _ => box_toll hn ha hz (common_frame h _ _ _) _ _ _
  rw [branchToll,branchToll]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset_erase a hk) fun t _ _ =>
    sum_nonneg fun u _ => box_branch_nn hn _ _ _ _ _ _ _)
  refine sum_le_sum fun t _ => ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ha fun u _ _ =>
    box_branch_nn hn _ _ _ _ _ _ _)
  refine sum_le_sum fun u _ => ?_
  rw [forkToll,forkToll]
  split
  · exact box_toll hn ha hz (split_frame _ _ _ _ _) _ _ _
  exact le_rfl

theorem box_arrival (h : Zone p j) (hn : 0 ≤ H) (ha : A ⊆ D) (hk : K ⊆ D)
    (hz : Z ⊆ D) (g u z : Point) (i : Dir) :
    arrive p A (impulse p A H g K Z) ∅ u z i ≤ arrive p D (impulse p D H g D D) ∅ u z i := by
  apply (box_arrive (impulse_nonneg h hn A g K Z) ha p ∅ u z i).trans
  rw [leg_unfold,leg_unfold]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (box_impulse h hn ha hk hz g i u a)
    (res_nn _ _ _ _)

def boxExcess (p : unitInterval) (D : Finset Point) (H : Feed) (b : ℝ) :=
  ∃ u, (∃ i, b/20 < (p:ℝ)*arrive p D (impulse p D H u D D) ∅ u u i) ∨
    ∃ z g, z ≠ u ∧ (g = u ∨ g = z) ∧ b < visit p D (impulse p D H g D D) ∅ u z

theorem box_excess (h : Zone p j) (hn : 0 ≤ H) (he : excess p A H b) :
    ∃ D, A ⊆ D ∧ boxExcess p D H b := by
  obtain ⟨K,Z,u,he⟩ := he
  let D := A ∪ (K ∪ Z)
  have ha : A ⊆ D := subset_union_left
  have hk : K ⊆ D := Subset.trans subset_union_left subset_union_right
  have hz : Z ⊆ D := Subset.trans subset_union_right subset_union_right
  refine ⟨D,ha,u,?_⟩
  rcases he with ⟨i,hi⟩|⟨z,g,hu,hg,hx⟩
  · exact .inl ⟨i,hi.trans_le (mul_le_mul_of_nonneg_left (box_arrival h hn ha hk hz u u u i)
      p.property.1)⟩
  exact .inr ⟨z,g,hu,hg,hx.trans_le (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    box_arrival h hn ha hk hz g u z i) p.property.1)⟩

def localExcess (p : unitInterval) (j : Fin 6) :=
  ∃ D : Finset Point, 0 ∈ D ∧
    (boxExcess p D (massEnd p j) (3/1000) ∨ boxExcess p D (steady p j) (recurring j))

theorem localize (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    (n : ℕ) : TraceAt h.sub j n ∨ n < threshold j ∧ localExcess p j := by
  by_cases hh : TraceAt h.sub j n
  · exact .inl hh
  obtain ⟨hs,A,hz,he⟩ := trace_failure h hw hr ha n hh
  right
  refine ⟨hs,?_⟩
  rcases he with he|he
  · have ht : 0 ≤ massEnd p j := (massAtEnd_nn h A ∅ 0).trans (end_dom h A ∅)
    obtain ⟨D,hd,hh⟩ := box_excess h ht ((charge_excess h ht).mp he)
    exact ⟨D,hd hz,.inl hh⟩
  have ht := (steady_caps h hw hr A).nn
  obtain ⟨D,hd,hh⟩ := box_excess h ht ((charge_excess h ht).mp he)
  exact ⟨D,hd hz,.inr hh⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem event_or_excess :
    EventEstimates ∨ localExcess StartingPoint.start 0 ∨
      ∃ i, Earlier i ∧ ∃ p, OnRow i p ∧ Segment i p ∧ localExcess p i.succ := by
  by_cases he : localExcess StartingPoint.start 0
  · exact .inr (.inl he)
  by_cases hh : ∃ i, Earlier i ∧ ∃ p, OnRow i p ∧ Segment i p ∧ localExcess p i.succ
  · exact .inr (.inr hh)
  left
  apply event_estimates_iff_traces.mpr
  refine ⟨fun n => ?_,fun i hi p hp hs n => ?_⟩
  · exact (localize Zone.start pin_start strong_start avg_start n).resolve_right (fun h => he h.2)
  exact (localize (Zone.row hp hs) (pin_row hp hs) (strong_row hp hs) (avg_row hp hs) n).resolve_right
    (fun h => hh ⟨i,hi,p,hp,hs,h.2⟩)

end C710.NoBLE.Directed.Spatial.Cut
