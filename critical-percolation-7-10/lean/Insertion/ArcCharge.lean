module

public import Insertion.ArcLine
public import Insertion.ArcPath

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The joint and split estimates give a uniform bound on an arbitrary finite visit, including both endpoints. -/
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
open Local
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}
def amount (j : Fin 6) (r w : Point) (k l : ℝ) :=
  zMax * (onPath j r w k l + previousBill j r w k l + branch j r w k l/2)

def diag (j : Fin 6) (k l : ℝ) := amount j 0 0 k l
def away (j : Fin 6) (k l : ℝ) := amount j 0 east k l

theorem bound_eq (j : Fin 6) (r w : Point) (k l : ℝ) :
    amount j r w k l = if w = r then diag j k l else away j k l := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  by_cases hw : w = r
  · subst w
    simp only [diag,amount,onPath,loadRate,regular,high,rareCost,size,previousBill,carried,branch,seed,first,second,Local.front,firstSum,secondSum,ite_true]
  simp only [ite_eq_right hw,away,amount,onPath,loadRate,regular,high,rareCost,size,previousBill,carried,branch,seed,first,second,Local.front,firstSum,
    secondSum,ite_eq_right he,ite_eq_right (Ne.symm hw)]

theorem estimate (q : SpreadCost p A H k l) (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hg : g = r ∨ g = w) (hn : 0 ≤ H) (K Z : Finset Point) (B : Config) :
    visit p A (impulse p A H g K Z) B r w ≤ amount j r w k l := by
  have hh := sum_nonneg (s:=univ) fun i _ =>
    arrive_pos (impulse_nonneg h hn A g K Z) p A B r w i
  have hs : ∑ i, arrive p A (impulse p A H g K Z) B r w i ≤
      20 * (onPath j r w k l + previousBill j r w k l + branch j r w k l/2) := by
    apply (sum_le_sum fun i _ => Arc.collect q h ha hn r w g K Z B i).trans
    have hc := old_sum h hr ha hg A q.k0 q.l0
    have hx := path_sum q h hr ha hg A (differences A A) (differences Z A)
    have hb := Arc.branch_total q hg h hr ha hn K Z
    simp only [ticket,sum_add_distrib,← sum_div]
    linarith only [hc,hx,hb]
  exact (mul_le_mul h.rate hs hh (by norm_num)).trans_eq (by unfold amount zMax; ring)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
