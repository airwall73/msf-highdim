module

public import Insertion.PivotImpulse

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Rotate the entire box and enlarge once. A diagonal violation forces a full visit violation on a finite set. -/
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

variable {H : Feed} {b : ℝ}

theorem expand (h : Zone p j) (hn : 0 ≤ H) (hs : ∀ i r, stable i r H)
    (D : Finset Point) (r : Point) (i : Dir) :
    ∃ E : Finset Point, 0 ∈ E ∧
      20 * ((p:ℝ)*arrive p D (impulse p D H r D D) ∅ r r i) ≤
        visit p E (impulse p E H r E E) ∅ r r := by
  let A := D.map (act i r).symm.toEmbedding
  have hc : carry i r A = D := by
    ext u
    simp [A,carry]
  let E := insert 0 (univ.biUnion fun k => carry k r A)
  have hk (k : Dir) : carry k r A ⊆ E :=
    fun _ hv => mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_univ _,hv⟩)
  have he (k : Dir) : arrive p D (impulse p D H r D D) ∅ r r i ≤
      arrive p E (impulse p E H r E E) ∅ r r k := by
    refine le_trans ?_ (box_arrival h hn (hk k) (hk k) (hk k) r r r k)
    rw [(hs k r).diagonal,← (hs i r).diagonal p A,hc]
  refine ⟨E,mem_insert_self _ _,?_⟩
  rw [visit,mul_sum]
  have ht := sum_le_sum (s:=univ) fun k _ => mul_le_mul_of_nonneg_left (he k) p.property.1
  rwa [sum_const,nsmul_eq_mul,dir_count] at ht

def visitExcess (p : unitInterval) (H : Feed) (b : ℝ) :=
  ∃ D : Finset Point, 0 ∈ D ∧ ∃ r w g, (g = w ∨ g = r) ∧
    b < visit p D (impulse p D H g D D) ∅ r w

theorem over_of_box (h : Zone p j) (hn : 0 ≤ H) (hs : ∀ i r, stable i r H)
    {D : Finset Point} (hz : 0 ∈ D) (he : boxExcess p D H b) : visitExcess p H b := by
  obtain ⟨r,⟨i,hi⟩|⟨w,g,_,hg,hx⟩⟩ := he
  · obtain ⟨E,hz,he⟩ := expand h hn hs D r i
    exact ⟨E,hz,r,r,r,Or.inl rfl,lt_of_lt_of_le (by linarith only [hi]) he⟩
  exact ⟨D,hz,r,w,g,hg.symm,hx⟩

def failure (p : unitInterval) (j : Fin 6) :=
  visitExcess p (massEnd p j) (3/1000) ∨ visitExcess p (steady p j) (recurring j)

theorem simplify (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (he : localExcess p j) : failure p j := by
  obtain ⟨D,hz,he|he⟩ := he
  · have ht : 0 ≤ massEnd p j := (massAtEnd_nn h D ∅ 0).trans (end_dom h D ∅)
    exact .inl (over_of_box h ht (by rw [← Factors.last_value]; exact fun i r => values i r p _) hz he)
  exact .inr (over_of_box h (steady_caps h hw hr D).nn (fun i r => values i r p _) hz he)

theorem charges_iff (h : Zone p j) (hn : 0 ≤ H) (hs : ∀ i r, stable i r H) :
    (∀ D : Finset Point, 0 ∈ D → Charges p D H b b b) ↔ ¬ visitExcess p H b := by
  constructor
  · rintro hh ⟨D,hz,r,w,g,hg,hx⟩
    apply hx.not_ge
    by_cases he : w = r
    · subst w
      rw [hg.elim id id,visit,mul_sum]
      have ht := sum_le_sum (s:=univ) fun i _ => (hh D hz).same D D ∅ r i
      rw [sum_const,nsmul_eq_mul,dir_count] at ht
      exact ht.trans_eq (by ring)
    exact (hh D hz).apart D D ∅ r w g he hg.symm
  intro he D hz
  by_contra hh
  obtain ⟨E,hD,ht⟩ := box_excess h hn ((charge_excess h hn).mp hh)
  exact he (over_of_box h hn hs (hD hz) ht)

end Pivot

end C710.NoBLE.Directed.Spatial.Cut.Strip

namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Continuation Lace Percolation Continuation.Derivative Strip

theorem event_or_visit :
    EventEstimates ∨ Pivot.failure StartingPoint.start 0 ∨
      ∃ i, Earlier i ∧ ∃ p, OnRow i p ∧ Segment i p ∧ Pivot.failure p i.succ := by
  rcases event_or_excess with he|he|⟨i,hi,p,hp,hs,he⟩
  · exact .inl he
  · exact .inr (.inl (Pivot.simplify Zone.start pin_start strong_start he))
  exact .inr (.inr ⟨i,hi,p,hp,hs,Pivot.simplify (Zone.row hp hs) (pin_row hp hs)
    (strong_row hp hs) he⟩)

end C710.NoBLE.Directed.Spatial.Cut
