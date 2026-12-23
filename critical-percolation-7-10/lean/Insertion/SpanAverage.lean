module

public import Insertion.SpanCost

@[expose] public section


/-! M15–M16, line 1569. Use the bootstrap column W₁,₁ after
summing directions. The zero displacement uses W₁,₀ at a neighbour. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def avgCap : Fin 6 → ℝ :=
  ![Continuation.initial 3,Continuation.limits 0 3,Continuation.limits 1 3,
    Continuation.limits 2 3,Continuation.limits 3 3,Continuation.limits 4 3]

def avgBound (p : unitInterval) (j : Fin 6) := weights p 3 ≤ ENNReal.ofReal (avgCap j)

theorem avg_start : avgBound StartingPoint.start 0 :=
  Continuation.checked_shells.columns.weights_le 3

theorem avg_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    avgBound p i.succ := by
  have hc : avgCap i.succ = Continuation.limits i 3 := by fin_cases i <;> rfl
  rw [avgBound,hc]
  exact ((s p ⟨h.1,le_rfl⟩).2 3).2

theorem avg_nn (j : Fin 6) : 0 ≤ avgCap j := by
  fin_cases j <;> norm_num [avgCap,Continuation.initial,Continuation.limits]

theorem folded_avg (h : Zone p j) (hw : avgBound p j) {x : Point} (hx : x ≠ 0) :
    adj (folded p) x ≤ 20*avgCap j := by
  have hh : W p 1 1 x ≤ ENNReal.ofReal (avgCap j) :=
    (le_iSup₂ (f:=fun t (_ : t ≠ 0) => W p 1 1 t) x hx).trans hw
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) (avg_nn _)),
    ENNReal.ofReal_mul (by norm_num)]
  simpa only [walk,pow_one] using (walk_weight h.sub 1 x).le.trans
    (mul_le_mul_right hh (ENNReal.ofReal ((20:ℝ)^1)))

def pAverage (j : Fin 6) := 181/10000 + pairRise j
def fAverage (j : Fin 6) := 2*pAverage j + farPrice j
def fSame (j : Fin 6) := 2*(neighborPair j + 7/100) + nearPrice j

theorem openF_le (h : Zone p j) (q : Point) :
    openF p q ≤ 2*pathPair p q + farPrice j := by
  by_cases he : q = 0
  · simp only [openF,pathPair,he,ite_true,mul_zero,zero_add]
    exact (reduced_nn _ _ _).trans (cube_far h (Plaquette.ne_zero firstDir))
  simp only [openF,pathPair,ite_eq_right he,sidesCost]
  linarith only [cube_far h he,show 0 ≤ puncture p q from puncture_nn _ _]

theorem openF_avg (h : Zone p j) {x : Point} (hx : x ≠ 0) :
    adj (openF p) x ≤ 20*fAverage j := by
  apply (sum_le_sum (s:=univ) fun i _ => openF_le h (x-edge i)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,dir_count,fAverage,pAverage]
  have ht := pair_average h hx
  unfold adj at ht
  push_cast
  linarith only [ht]

theorem direct_Q (p : unitInterval) {x : Point} (hx : x ≠ 0) (q : Point) :
    directU p x q + openQ p q = pathPair p q := by
  by_cases he : q = 0
  · simp [directU,openQ,pathPair,hx,he,puncture]
  simp [directU,openQ,pathPair,hx,he]

theorem same_caps (h : Zone p j) (i : Dir) :
    folded p (0-edge i) ≤ fullCap j ∧
    directU p 0 (0-edge i) + openQ p (0-edge i) ≤ neighborPair j ∧
    openF p (0-edge i) ≤ fSame j := by
  rw [zero_sub,← opposite]
  have hn := Plaquette.ne_zero (rev i)
  have ht := paired_neighbor h (rev i)
  have hu := cube_edge h (edge_mem (rev i))
  refine ⟨(open_fold h.sub h.weight hn).trans ?_,?_,?_⟩
  · unfold fullCap
    linarith only [cap_nn j]
  · rw [directU,ite_eq_left rfl,openQ,ite_eq_right hn,zero_add]
    exact ht
  have hv : T p (edge (rev i)) ≤ 7/100 := h.win.small _ _ hn.symm
  rw [openF,ite_eq_right hn,sidesCost,puncture,ite_eq_right hn,fSame]
  linarith only [hv,hu,ht]

end C710.NoBLE.Directed.Spatial.Cut.Strip
