module

public import Insertion.BoundAverage

@[expose] public section


/-! M14–M19 (1558–1575). Closure of a punctured triangle.
The price at zero uses the odd return interval. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open ReturnCertificate.Sharp

def tripleRise (j : Fin 6) := 3*(1064/1000)^2*(d j*(L^4 * (391947/10^6)))
def closedPrice (j : Fin 6) := alpha^3*(69984/10^6) + tripleRise j
def farPrice (j : Fin 6) := alpha^3*(87465/10^6) + tripleRise j
def nearPrice (j : Fin 6) := alpha^3*(43007/10^6) + tripleRise j

theorem cube_cost (h : Zone p j) (x : Point) :
    reduced p 3 x ≤ alpha^3*coeff 3 3 x + tripleRise j := by
  have ht := reduced_increase h (n:=2) (by decide) x
  have ha := v_step h.sub h.hi h.ir (n:=4) (l:=3) (by decide) (by decide : 2*1 ≤ 3)
    (b:=391947/10^6) ((interval 4 2 (by decide) (by decide)).2.trans (by norm_num [high])) x
  norm_num [tripleRise] at ha ht ⊢
  linarith

theorem cube_origin (h : Zone p j) : reduced p 3 0 ≤ closedPrice j :=
  (cube_cost h 0).trans (add_le_add (mul_le_mul_of_nonneg_left
    ((interval 3 3 (by decide) (by decide)).2.trans (by norm_num [high]))
    (pow_nonneg alpha_nn _)) le_rfl)

theorem cube_edge (h : Zone p j) {x : Point} (hx : x ∈ nnSteps) :
    reduced p 3 x ≤ nearPrice j := by
  have ht := cube_cost h x
  rw [edge_green (by decide) _ hx] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((interval 3 4 (by decide) (by decide)).2.trans (by norm_num [high]))
    (pow_nonneg alpha_nn _)) le_rfl)

theorem cube_far (h : Zone p j) {x : Point} (hx : x ≠ 0) : reduced p 3 x ≤ farPrice j := by
  have hn : l1 x ≠ 0 := mt l1_eq_zero.mp hx
  by_cases he : l1 x = 1
  · apply (cube_edge h (x:=x) ⟨by omega,by omega⟩).trans
    exact add_le_add (by norm_num [alpha]) le_rfl
  have hs := shell_loss (by decide : 1 ≤ 3) (by decide) (by decide : 2 ≤ 10)
    (show 2 ≤ l1 x by omega)
  have hu : coeff 3 3 x ≤ 87465/10^6 := by
    have hm (l : ℕ) : coeff 3 (l+1) x ≤ coeff 3 l x := by
      rw [Orbit.recursion (by decide : 2+1 ≤ 4)]
      exact sub_le_self _ (ReturnCertificate.green_pos (by decide) _ _)
    apply ((hm 2).trans ((hm 1).trans ((hm 0).trans hs))).trans
    norm_num [shellCap,Shell.bound,Shell.row]
  exact (cube_cost h x).trans (add_le_add (mul_le_mul_of_nonneg_left hu (pow_nonneg alpha_nn _))
    le_rfl)

theorem bubble_zero (h : Zone p j) : reduced p 2 0 ≤ 9/100 := by
  have ht := reduced_increase h (n:=1) (by decide) 0
  have ha := v_step h.sub h.hi h.ir (n:=3) (l:=2) (by decide) (by decide : 2*1 ≤ 2)
    (b:=156504/10^6) ((interval 3 2 (by decide) (by decide)).2.trans (by norm_num [high])) 0
  have hb := (interval 2 2 (by decide) (by decide)).2
  have hd : d j ≤ 787/10^5 := by fin_cases j <;> norm_num [d,Numeric.endpoint,pTwo,width]
  norm_num [L,high,alpha] at ht ha hb
  linarith

end C710.NoBLE.Directed.Spatial.Cut.Strip
