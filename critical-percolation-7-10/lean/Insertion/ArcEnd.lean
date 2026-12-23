module

public import Insertion.ArcRay

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Average all three terms at the terminal fork with the one-, two- and three-line estimates. -/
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

namespace Arc

theorem arch_average (h : Zone p j) (hr : Strong p j) {x : Point} (hx : x ≠ 0) :
    adj (openF p) x ≤ 20*(costU j+2*costQ j+costC j) := by
  obtain ⟨hu,hq,hc,_⟩ := adj_cost h hr hx
  have he (y : Point) : openF p y = lineN p 1 y + 2*lineN p 2 y + lineN p 3 y := by
    by_cases hy : y = 0 <;> simp [lineN,openF,hy,sidesCost,reduce_one]
  simp only [adj,he,sum_add_distrib,← mul_sum] at *
  linarith only [hu,hq,hc]

def offEnd (j : Fin 6) := zMax * (pAverage j * tD j +
  mD j * (avgCap j + ((4*openCap j+161/1000)/20)) +
  3*((costU j+2*costQ j+costC j) * (slim j+21/1000) + fullCap j * closedPrice j)/2)

theorem end_visit (h : Zone p j) (hv : avgBound p j) (hr : Strong p j) (A Y : Finset Point) (B : Config)
    {u z a : Point} (hz : z ≠ u) (ha : a = u ∨ a = z) :
    visit p A (weightedEnds p Y a) B u z ≤ offEnd j := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => end_apart h hv A Y B i hz ha)
    p.property.1).trans
  apply (mul_le_mul_of_nonneg_right h.rate (sum_nonneg fun i _ => atFirst_nn h _ i)).trans
  have hx := sub_ne_zero.mpr hz.symm
  have hp : adj (pathPair p) (u-z) ≤ 20*pAverage j := pair_average h hx
  have hm := mul_le_mul_of_nonneg_right hp (tD_nn j)
  have ho := mul_le_mul_of_nonneg_left (folded_avg h hv hx) (mD_nn j)
  have hf := mul_le_mul_of_nonneg_right (arch_average h hr hx)
    (add_nonneg (slim_nn j) (by norm_num : (0:ℝ) ≤ 21/1000))
  simp only [adj,offEnd,zMax,atFirst,ray,sum_add_distrib,← sum_mul,← mul_sum,← sum_div,
    project_sum hx,sum_const,nsmul_eq_mul,dir_count] at hm ho hf ⊢
  push_cast
  linarith only [hm,ho,hf]


theorem terminal_visit (h : Zone p j) (hw : pinned p j) (hv : avgBound p j) (hr : Strong p j)
    (A S : Finset Point) : Travel p A S 0 (pinEnd j) (offEnd j) (max (pinEnd j) (offEnd j)) ∧
      atPivot p A S 0 (pinEnd j) := by
  have he (g : Point) : energy p A S 0 g = weightedEnds p S g := by
    funext i u b
    simp only [energy,Nat.cast_zero,zero_add,div_one]
    rfl
  have hd (B : Config) (u : Point) :
      visit p A (weightedEnds p S u) B u u ≤ pinEnd j := by
    rw [visit,mul_sum]
    have ht := sum_le_sum (s:=univ) fun i _ => end_same h hw A S B u i
    rw [sum_const,nsmul_eq_mul,dir_count] at ht
    exact ht.trans_eq (by ring)
  have hn := (visit_nn (weighted_nn p S 0) p A ∅ 0 0).trans (hd ∅ 0)
  have hh := (visit_nn (weighted_nn p S 0) p A ∅ 0 (edge firstDir)).trans
    (end_visit h hv hr A S ∅ (Plaquette.ne_zero _) (.inl rfl))
  have ha (B : Config) (u z g : Point) (hg : g = u ∨ g = z) :
      visit p A (energy p A S 0 g) B u z ≤ perVisit (pinEnd j) (offEnd j) u z := by
    rw [he,perVisit]
    split
    · subst z
      rw [hg.elim id id]
      exact hd B u
    exact end_visit h hv hr A S B (by assumption) hg
  refine ⟨⟨hn,hh,hn.trans (le_max_left _ _),ha,?_⟩,?_⟩
  · intro u z g hg
    apply ((previous_le (energy_nn h A S 0 g) p A u z).trans (ha ∅ u z g hg)).trans
    rw [perVisit]
    split
    · exact le_max_left _ _
    exact le_max_right _ _
  intro B u i
  rw [he]
  exact end_same h hw A S B u i

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
