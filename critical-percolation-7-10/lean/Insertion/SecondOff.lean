module

public import Insertion.SecondShortcut
public import Insertion.ThirdPower
public import Insertion.SecondAdd

@[expose] public section


/-! M17–M19, 1571–1575. Apply all four incoming row bounds
away from the new source. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

theorem gain_total (x : Point) :
    ∑ i, gain i x = if l1 x = 1 then 19*(19/10*pTwo^2) else 0 := by
  by_cases he : l1 x = 1
  · obtain ⟨i,hi⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hh (k) (hk : k ∈ univ.erase i) : gain k x = 19/10*pTwo^2 :=
      ite_eq_left ⟨he,by rw [← hi]; exact edge_inj.ne (mem_erase.mp hk).1.symm⟩
    rw [sum_congr rfl hh,sum_const,card_erase_of_mem (mem_univ i),dir_count]
    norm_num [gain,he,hi]
  simp [gain,he]

theorem price_zero (h : Zone p j) (hw : pinned p j) (A : Finset Point) :
    TwoPrices p A (limb p 0) (coreMass j) (zMax*rowP j) := by
  refine ⟨limb_nn _ _,diagonal_zero h hw A,?_⟩
  intro B u z hz
  have ht := sum_le_sum (s:=univ) fun i _ => limb_deleted h A B u z i
  rw [sum_add_distrib,sum_add_distrib,gain_total] at ht
  have ha := (adj_open h (sub_ne_zero.mpr hz.symm)).2.2.2
  have hs := le_of_add_le_add_right (ht.trans ha)
  exact (mul_le_mul h.rate hs (sum_nonneg fun i _ => arrive_pos (limb_nn _ _) _ _ _ _ _ _)
    (by norm_num)).trans_eq (by unfold zMax; ring)

theorem limb_open (h : Zone p j) (A : Finset Point) (B : Config) (u z : Point) (i : Dir)
    {n : ℕ} (hn : n ≠ 0) :
    arrive p A (limb p n) B u z i ≤
      lineN p n (u-z-edge i) + lineN p (n+1) (u-z-edge i) := by
  rw [show u-z-edge i = next i u-z by rw [next]; abel]
  by_cases he : next i u = z
  · subst z
    simp [no_arrival,lineN]
  rw [lineN,lineN,ite_eq_right (sub_ne_zero.mpr he),ite_eq_right (sub_ne_zero.mpr he)]
  apply le_trans _ (fold_full h.sub n A z (next i u))
  refine sum_le_sum fun b _ => ?_
  have hv := mul_nonneg (show 0 ≤ T p (b-z) from T_nn _ _) (reduced_nn p n (next i u-b))
  split
  · exact hv
  rw [limb,ite_eq_right hn]
  split
  · rw [mul_zero]; exact hv
  exact mul_le_mul_of_nonneg_right ((res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _))
    (reduced_nn _ _ _)

theorem price_open (h : Zone p j) {A : Finset Point} {n : ℕ} (hn : n ≠ 0)
    {s a b : ℝ} (hs : diagonal p A (limb p n) s)
    (ha : ∀ {x}, x ≠ 0 → adj (lineN p n) x ≤ 20*a)
    (hb : ∀ {x}, x ≠ 0 → adj (lineN p (n+1)) x ≤ 20*b) :
    TwoPrices p A (limb p n) s (zMax*(a+b)) := by
  refine ⟨limb_nn _ _,hs,?_⟩
  intro B u z hz
  have ht := sum_le_sum (s:=univ) fun i _ => limb_open h A B u z i hn
  rw [sum_add_distrib] at ht
  have hx := sub_ne_zero.mpr hz.symm
  exact (mul_le_mul h.rate (ht.trans (add_le_add (ha hx) (hb hx)))
    (sum_nonneg fun i _ => arrive_pos (limb_nn _ _) _ _ _ _ _ _) (by norm_num)).trans_eq
    (by unfold zMax; ring)

theorem price_one (h : Zone p j) (A : Finset Point) :
    TwoPrices p A (limb p 1) (zMax*neighborPair j) (zMax*(rowU j+rowQ j)) :=
  price_open h (by decide) (diagonal_one h A) (fun hx => (adj_open h hx).1)
    (fun hx => (adj_open h hx).2.1)

theorem price_two (h : Zone p j) (A : Finset Point) :
    TwoPrices p A (limb p 2) (zMax*pairClean j) (zMax*(rowQ j+rowC j)) :=
  price_open h (by decide) (diagonal_two h A) (fun hx => (adj_open h hx).2.1)
    (fun hx => (adj_open h hx).2.2.1)

theorem price_three (h : Zone p j) (hs : Strong p j) (A : Finset Point) :
    TwoPrices p A (limb p 3) (zMax*shortFour j) (zMax*(rowC j+wideFour j)) := by
  have hd : diagonal p A (limb p 3) (zMax*shortFour j) :=
    diagonal_test h A (by decide) fun i => (four_short h hs i).trans
      (le_add_of_nonneg_right (mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)))
  apply price_open h (by decide) hd (fun hx => (adj_open h hx).2.2.1)
  intro x _
  have ht (y : Point) : lineN p 4 y ≤ wideFour j := by
    by_cases he : y = 0
    · rw [lineN,ite_eq_left he]
      fin_cases j <;> norm_num [wideFour,shortFour]
    exact four_wide h hs he
  apply (sum_le_sum (s:=univ) fun i _ => ht (x-edge i)).trans
  rw [sum_const,nsmul_eq_mul,dir_count]
  norm_num

end C710.NoBLE.Directed.Spatial.Cut.Strip
