module

public import Insertion.BoundShell

@[expose] public section


/-! M14–M19 (1558–1575). In an average outside the nearest
shell, at most two neighbours can be on the first shell. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

theorem g_middle {x : Point} (hx : 2 ≤ l1 x) : gOpen x ≤ 33/1000 := by
  unfold gOpen
  split
  · norm_num
  exact (g_far 2 (by decide) hx).trans (by norm_num [shellCap,Shell.bound,Shell.row,alpha])

theorem g_outer {x : Point} (hx : 3 ≤ l1 x) : gOpen x ≤ 83/10000 := by
  unfold gOpen
  split
  · norm_num
  exact (g_far 3 (by decide) hx).trans (by norm_num [shellCap,Shell.bound,Shell.row,alpha])

theorem dir_count : (univ : Finset Dir).card = 20 := by decide

theorem avg_all {x : Point} (hx : x ≠ 0) : adj gOpen x ≤ 20*(181/10000) := by
  have hn : l1 x ≠ 0 := mt l1_eq_zero.mp hx
  by_cases he : l1 x = 1
  · obtain ⟨i,h⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    rw [← h]
    exact avg_near _
  by_cases ht : l1 x = 2
  · have hd := down_level (k:=1) ht
    have hr (i : Dir) : gOpen (x-edge i) ≤ 83/10000 + 81/1000 * level 1 (x-edge i) := by
      have hh := unit_change x i
      by_cases hs : l1 (x-edge i) = 1
      · have h₁ := (g_step (x:=x-edge i) ⟨by omega,by omega⟩).1
        rw [gOpen,ite_eq_right (show x-edge i ≠ 0 from fun h => by rw [h,l1_zero] at hs; omega)]
        norm_num [level,hs]
        linarith
      simpa [level,hs] using g_outer (x:=x-edge i) (by omega)
    apply (sum_le_sum (s:=univ) fun i _ => hr i).trans
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,dir_count]
    unfold adj at hd
    norm_num at hd ⊢
    linarith
  have hd : adj (level 2) x ≤ 3 := by
    by_cases hh : l1 x = 3
    · convert down_level (k:=2) hh using 1
      norm_num
    have hm : adj (level 2) x = 0 := sum_eq_zero fun i _ =>
      ite_eq_right (by have := unit_change x i; omega)
    norm_num [hm]
  have hr (i : Dir) : gOpen (x-edge i) ≤ 83/10000 + 33/1000 * level 2 (x-edge i) := by
    have hh := unit_change x i
    by_cases hs : l1 (x-edge i) = 2
    · norm_num [level,hs]
      linarith [g_middle hs.ge]
    simpa [level,hs] using g_outer (x:=x-edge i) (by omega)
  apply (sum_le_sum (s:=univ) fun i _ => hr i).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,dir_count]
  unfold adj at hd
  norm_num
  linarith

def pairRise (j : Fin 6) := d j * (L^2 * (86520/10^6) + 2*(1064/1000)*L^3 * (82042/10^6))
def neighborPair (j : Fin 6) := alpha^2*(26977/10^6) + d j*(2*(1064/1000)*L^3 * (82042/10^6))

theorem off_pair (h : Zone p j) {x : Point} (hx : x ≠ 0) :
    reduced p 2 x ≤ alpha^2 * coeff 2 2 x + d j*(2*(1064/1000)*L^3 * (82042/10^6)) := by
  have ht := reduced_increase h (n:=1) (by decide) x
  have ha := off_cost h (n:=3) (l:=2) (x:=x) (by decide)
    (by norm_num : (0:ℝ) ≤ 82042/10^6) ((c321 hx).trans (by norm_num [Finite.val]))
  norm_num at ht ha ⊢
  linarith

theorem paired_neighbor (h : Zone p j) (i : Dir) : reduced p 2 (edge i) ≤ neighborPair j :=
  (off_pair h (Plaquette.ne_zero i)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (g_step (edge_mem i)).2 (sq_nonneg _)) le_rfl)

def pathPair (p : unitInterval) (x : Point) :=
  if x = 0 then 0 else puncture p x + reduced p 2 x

theorem pair_price (h : Zone p j) (x : Point) : pathPair p x ≤ gOpen x + pairRise j := by
  by_cases hx : x = 0
  · simp only [pathPair,gOpen,hx,ite_true,zero_add]
    exact mul_nonneg (d_nn _) (by norm_num [L,alpha])
  rw [pathPair,gOpen,ite_eq_right hx,ite_eq_right hx,greenPair,pairRise]
  have ht := reduced_increase h (n:=0) (by decide) x
  have ha := off_cost h (n:=2) (l:=1) (x:=x) (by decide)
    (by norm_num : (0:ℝ) ≤ 86520/10^6) ((c211 hx).trans (by norm_num [Finite.val]))
  have hb := off_pair h hx
  norm_num [reduced,Spread.pow_one,U,ENNReal.toReal_ofReal (puncture_nn _ _)] at ht
  linarith

theorem pair_average (h : Zone p j) {x : Point} (hx : x ≠ 0) :
    adj (pathPair p) x ≤ 20*(181/10000 + pairRise j) := by
  apply (sum_le_sum (s:=univ) fun i _ => pair_price h (x-edge i)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,dir_count,mul_add]
  exact add_le_add (avg_all hx) (by norm_num)

end C710.NoBLE.Directed.Spatial.Cut.Strip
