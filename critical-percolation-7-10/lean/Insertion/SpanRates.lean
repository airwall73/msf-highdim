module

public import Insertion.SpanAverage

@[expose] public section


/-! M15–M16 (1569). The constant and the two displacement prices
in the sum over directions. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def baseRate (j : Fin 6) (w b f : ℝ) :=
  1064/1000*(w * mD j + b * tD j + (f + closedPrice j) * (fullCap j / 2))
def moveRate (j : Fin 6) (b f : ℝ) := 1064/1000*(b * mD j + f * (15/1000))

def offBase (j : Fin 6) := baseRate j (avgCap j) (pAverage j) (fAverage j)
def onBase (j : Fin 6) := baseRate j (fullCap j) (neighborPair j) (fSame j)
def offMove (j : Fin 6) := moveRate j (pAverage j) (fAverage j)
def onMove (j : Fin 6) := moveRate j (neighborPair j) (fSame j)

def ground (p : unitInterval) (j : Fin 6) (d : Point) :=
  (p:ℝ)*∑ i, localPrice p j d (d-edge i)

def travel (p : unitInterval) (j : Fin 6) (d : Point) :=
  (p:ℝ)*∑ i, atStep p j d (d-edge i)

theorem ground_nn (h : Zone p j) (d : Point) : 0 ≤ ground p j d :=
  mul_nonneg p.property.1 (sum_nonneg fun _ _ => local_nn h _ _)
theorem travel_nn (p : unitInterval) (j : Fin 6) (d : Point) : 0 ≤ travel p j d :=
  mul_nonneg p.property.1 (sum_nonneg fun _ _ => add_nonneg (atVisit_nn _ _ _ _) (atMiddle_nn _ _ _))

theorem charge_rates (h : Zone p j) (d : Point) {w b f : ℝ}
    (hw : adj (folded p) d ≤ 20*w)
    (hb : (∑ i, (directU p d (d-edge i)+openQ p (d-edge i))) ≤ 20*b)
    (hf : adj (openF p) d ≤ 20*f) :
    ground p j d ≤ baseRate j w b f ∧ travel p j d ≤ moveRate j b f := by
  have hv := mul_le_mul_of_nonneg_right hw (mD_nn j)
  have hu := mul_le_mul_of_nonneg_right hf (div_nonneg (full_nn j) (by norm_num : (0:ℝ) ≤ 2))
  have hm := mul_le_mul_of_nonneg_right hb (mD_nn j)
  have ht := mul_le_mul_of_nonneg_right hb (tD_nn j)
  simp only [adj,sum_add_distrib] at hv hu hm ht hf
  constructor
  · apply (mul_le_mul_of_nonneg_right h.rate
      (sum_nonneg (s:=univ) fun i _ => local_nn h d (d-edge i))).trans
    simp only [baseRate,localPrice,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,dir_count]
    push_cast
    linarith only [hv,hu,ht]
  apply (mul_le_mul_of_nonneg_right h.rate
    (sum_nonneg (s:=univ) fun i _ => add_nonneg (atVisit_nn p j d (d-edge i))
      (atMiddle_nn p j (d-edge i)))).trans
  simp only [moveRate,atVisit,atMiddle,sum_add_distrib,← sum_mul]
  linarith only [hm,hf]

theorem rates_off (h : Zone p j) (hw : avgBound p j) {d : Point} (hd : d ≠ 0) :
    ground p j d ≤ offBase j ∧ travel p j d ≤ offMove j := by
  apply charge_rates h d (folded_avg h hw hd) _ (openF_avg h hd)
  simp only [direct_Q p hd]
  exact pair_average h hd

theorem rates_on (h : Zone p j) : ground p j 0 ≤ onBase j ∧ travel p j 0 ≤ onMove j := by
  apply charge_rates h 0
  · apply (sum_le_sum (s:=univ) fun i _ => (same_caps h i).1).trans
    simp
  · apply (sum_le_sum (s:=univ) fun i _ => (same_caps h i).2.1).trans
    simp
  apply (sum_le_sum (s:=univ) fun i _ => (same_caps h i).2.2).trans
  simp

theorem onBase_nn (h : Zone p j) : 0 ≤ onBase j := (ground_nn h _).trans (rates_on h).1
theorem onMove_nn (h : Zone p j) : 0 ≤ onMove j := (travel_nn _ _ _).trans (rates_on h).2
theorem offBase_nn (h : Zone p j) (hw : avgBound p j) : 0 ≤ offBase j :=
  (ground_nn h _).trans (rates_off h hw (Plaquette.ne_zero firstDir)).1
theorem offMove_nn (h : Zone p j) (hw : avgBound p j) : 0 ≤ offMove j :=
  (travel_nn _ _ _).trans (rates_off h hw (Plaquette.ne_zero firstDir)).2

end C710.NoBLE.Directed.Spatial.Cut.Strip
