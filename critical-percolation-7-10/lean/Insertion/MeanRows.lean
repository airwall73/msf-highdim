module

public import Insertion.MeanBare
public import Insertion.MeanRise

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Average after deleting the zero term
in each of the first three powers. -/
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

theorem washed_le {n : ℕ} (hn : n ≤ 4) (x : Point) : washed n x ≤ bare n x := by
  rw [washed,bare]
  split
  · exact le_rfl
  exact clean_le hn _

theorem washed_avg {x : Point} (hx : x ≠ 0) :
    adj (washed 1) x ≤ 20*(681/10^5) ∧ adj (washed 2) x ≤ 20*(1107/10^5) ∧
    adj (washed 3) x ≤ 20*(1685/10^5) ∧
    adj (washed 1) x + adj (washed 2) x ≤ 20*(1283/10^5) +
      (if l1 x = 1 then 19*(19/10*pTwo^2) else 0) := by
  have ha := sum_le_sum (s:=univ) fun i _ => (cut_down (x-edge i)).1
  have hb := sum_le_sum (s:=univ) fun i _ => (cut_down (x-edge i)).2
  simp only [sum_add_distrib,← mul_sum] at ha hb
  rw [← adj,← adj,← adj,bare_adj 1 (by decide),bare_adj 2 (by decide)] at ha
  rw [← adj,← adj,← adj,← adj,bare_adj 1 (by decide),bare_adj 2 (by decide),
    bare_adj 3 (by decide)] at hb
  rw [first_clean,bare_adj 1 (by decide)]
  by_cases he : l1 x = 1
  · obtain ⟨i,rfl⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    obtain ⟨a,b,c,d,e⟩ := near_bare i
    rw [ite_eq_left he]
    unfold pTwo
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d,e,ha,hb]
  have hn := mt l1_eq_zero.mp hx
  obtain ⟨a,b,_⟩ := outer_green (x:=x) (by omega)
  have hc := (adj_mono (washed_le (by decide : 3 ≤ 4)) x).trans_eq (bare_adj 3 (by decide) x)
  have hd := (adj_mono (washed_le (by decide : 2 ≤ 4)) x).trans_eq (bare_adj 2 (by decide) x)
  have e := outer_three (x:=x) (by omega)
  rw [ite_eq_right he]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,e,ha,hc,hd]

def incU (j : Fin 6) := stepFee j 0 (38837/10^6)
def incQ (j : Fin 6) := stepFee j 1 (43007/10^6)
def incC (j : Fin 6) := stepFee j 2 (144875/10^6)
def costU (j : Fin 6) := 681/100000 + incU j
def costQ (j : Fin 6) := 1107/100000 + incQ j
def costC (j : Fin 6) := 1685/100000 + incC j
def costP (j : Fin 6) := 1283/100000 + incU j + incQ j

theorem adj_cost (h : Zone p j) (hs : Strong p j) {x : Point} (hx : x ≠ 0) :
    adj (lineN p 1) x ≤ 20 * costU j ∧ adj (lineN p 2) x ≤ 20 * costQ j ∧
    adj (lineN p 3) x ≤ 20 * costC j ∧
    adj (lineN p 1) x + adj (lineN p 2) x ≤
      20*costP j + (if l1 x = 1 then 19*(19/10*pTwo^2) else 0) := by
  have h₁ : adj (lineN p 1) x ≤ adj (washed 1) x + 20*incU j :=
    rolled h hs (n:=0) (by decide) (by norm_num) ((c221 hx).trans (by norm_num [Finite.val]))
  have h₂ : adj (lineN p 2) x ≤ adj (washed 2) x + 20*incQ j :=
    rolled h hs (n:=1) (by decide) (by norm_num) ((c331 hx).trans (by norm_num [Finite.val]))
  have h₃ : adj (lineN p 3) x ≤ adj (washed 3) x + 20*incC j :=
    rolled h hs (n:=2) (by decide) (by norm_num) ((c441 hx).trans (by norm_num [Finite.val]))
  obtain ⟨a,b,c,d⟩ := washed_avg hx
  unfold costU costQ costC costP
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,a,b,c,d]

end C710.NoBLE.Directed.Spatial.Cut.Strip
