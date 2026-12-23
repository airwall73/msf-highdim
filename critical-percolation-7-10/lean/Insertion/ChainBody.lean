module

public import Insertion.ChainCommon
public import Insertion.ChainSplit

@[expose] public section


/-! M17–M19 (1159–1205, 1571–1575). Combine the common and
distinct arm charges at each incoming node. Keep the half factor
for ordered distinct marks. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open Filter Topology
variable {A : Finset Point} {H : Feed} {s d c : ℝ}

theorem mark_zero (h : Zone p j) (i : Dir) (r u v b : Point) :
    markedCost p (incoming i r) r u v b = 0 := by
  let q := incoming i r
  have ho : q.old ≠ ∅ := Set.singleton_ne_empty r
  have hc := (prices.common h.half q r u).ceiling h.sub h.half q v b
  have hm : (commonLine p q r u).plain = 0 := by
    change restricted p (touch {r}) (next i r) r * X p root (u-r) = 0
    rw [blocked_end _ (next_ne i r),zero_mul]
  have hx := le_antisymm (hc.2.trans_eq hm) hc.1
  have he (t) : viaSplit p q r u v b t = 0 := by
    have ht := split_cap h.sub h.half q r u v b t
    apply le_antisymm (ht.2.trans _) (measureReal_nonneg.trans ht.1)
    simp only [forkTerm,show (tagged q r).block = touch {r} from rfl,
      show (tagged q r).via = {r} from rfl,Set.mem_singleton_iff]
    split
    · rename_i h'
      simp [blocked_end p h'.2.1]
    exact le_rfl
  change markedCost p q r u v b = _
  simp [markedCost,ho,hx,splitCost,he]

theorem body_zero (h : Zone p j) (i : Dir) (r : Point) :
    transfer A (body p i r r) H = 0 := by
  simp only [transfer,body,upperLink,mark_zero h,mul_zero,ite_self,zero_mul,sum_const_zero]

theorem line_point (h : Zone p j) (hn : 0 ≤ H) {q : Node} (ho : q.old ≠ ∅)
    (a : Point) (i : Dir) (u b : Point) :
    upperLink p q a i u b * H i u b ≤
      (if b = next i u then 0 else (p:ℝ)*charged p (commonLine p q a u) q (next i u) b * H i u b) +
      (if b = next i u then 0 else (p:ℝ)*splitCost p q a u (next i u) b * H i u b)/2 := by
  rw [upperLink]
  split
  · rename_i he
    simp only [markedCost,ho,false_and,ite_false,ite_eq_right he.2.1]
    exact le_of_eq (by ring)
  rw [zero_mul]
  split
  · norm_num
  have hh := (prices.common h.half q a u).ceiling h.sub h.half q (next i u) b
  exact add_nonneg (mul_nonneg (mul_nonneg p.property.1 hh.1) (hn _ _ _))
    (div_nonneg (mul_nonneg (mul_nonneg p.property.1
      (tsum_nonneg (split_price_nn h _ _ _ _ _))) (hn _ _ _)) (by norm_num))

theorem Response.total (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a : Point) :
    transfer A (upperLink p q a) H ≤ commonPart p j q a s d c +
      legCost s d c (totalMass p (a-q.origin)) (totalMarks p j (a-q.origin))/2 := by
  have he : q.old ≠ ∅ := ho ▸ Set.singleton_ne_empty _
  rw [transfer,sum_comm]
  apply (sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=A) fun b _ => line_point h hh.nn he a i u b).trans
  simp only [sum_add_distrib,← sum_div]
  exact add_le_add (hh.common h ho a)
    (div_le_div_of_nonneg_right (hh.split_total h ho a) (by norm_num))

def splitBase (j : Fin 6) (s d c : ℝ) :=
  15/1000*(s+c+3*d) + tripleOff j*d

def paid (p : unitInterval) (j : Fin 6) (s d c : ℝ) : Feed := fun i r a =>
  if a = r then 0 else
    restricted p (touch {r}) (next i r) a * commonBase j s d c +
    puncture p (a-next i r)*splitBase j s d c +
    reduced p 2 (a-next i r)*(splitBase j s d c+(mD j+15/1000)*d) +
    reduced p 3 (a-next i r)*(3/100*d)

def nextFeed (p : unitInterval) (A : Finset Point) (H : Feed) : Feed :=
  fun i r a => transfer A (body p i r a) H

theorem Response.step (hh : Response p A H s d c) (h : Zone p j) :
    nextFeed p A H ≤ paid p j s d c := by
  intro i r a
  rw [paid,nextFeed]
  split
  · subst a
    exact (body_zero h i r).le
  have ho : (incoming i r).old = {r} := rfl
  apply (hh.total h ho a).trans_eq
  rw [commonPart,legCost,totalMass,totalMarks,
    show (incoming i r).origin = next i r from rfl,
    show (incoming i r).block = touch {r} from rfl,splitBase]
  ring

end C710.NoBLE.Directed.Spatial.Cut.Strip
