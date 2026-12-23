module

public import Insertion.GapFourth

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Fill the removed term at zero and average the unrestricted convolutions. -/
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

def bigC (j : Fin 6) := costCube j + 293/100000
def bigQ (j : Fin 6) := costPair j
def bigF (j : Fin 6) := shortFour j + 21/1000

theorem fill_origin (p : unitInterval) (n : ℕ) (x : Point) :
    adj (reduced p n) x ≤ adj (lineN p n) x + reduced p n 0 := by
  have he (i) : reduced p n (x-edge i) = lineN p n (x-edge i) +
      (if edge i = x then reduced p n 0 else 0) := by
    by_cases hi : edge i = x
    · simp [hi,lineN]
    simp [lineN,hi,sub_ne_zero.mpr (Ne.symm hi)]
  rw [adj,sum_congr rfl (g:=fun i => lineN p n (x-edge i)+
    (if edge i = x then reduced p n 0 else 0)) (fun i _ => he i),sum_add_distrib]
  apply add_le_add le_rfl
  by_cases hx : ∃ i, edge i = x
  · obtain ⟨i,rfl⟩ := hx
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => ite_eq_right (edge_inj.ne hk)),ite_eq_left rfl]
  simp only [not_exists] at hx
  simpa [hx] using reduced_nn p n 0

set_option maxHeartbeats 3000000 in
theorem big_num (j : Fin 6) :
    20*costQ j + 9/100 ≤ 20*bigQ j ∧
    20*costC j + closedPrice j ≤ 20*bigC j ∧
    20*meanFour j + 42/100 ≤ 20*bigF j := by
  fin_cases j <;> norm_num [bigQ,bigC,bigF,costPair,costCube,costQ,costC,incQ,incC,stepFee,
    zMax,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,meanFour,shortFour]

theorem big_edge (h : Zone p j) (hs : Strong p j) (i : Dir) :
    reduced p 2 (edge i) ≤ bigQ j ∧ reduced p 3 (edge i) ≤ bigC j := by
  constructor
  · have hi := clean_increase h (n:=1) (by decide) (edge i)
    have hv := row_cost h hs (n:=3) (l:=2) (by decide) (by norm_num : (0:ℝ) ≤ 82042/10^6)
      ((c321 (Plaquette.ne_zero i)).trans (by norm_num [Finite.val]))
    norm_num [bigQ,costPair,stepFee,zMax] at hi hv ⊢
    linarith only [hi,hv,(clean_edge i).1]
  · have hi := clean_increase h (n:=2) (by decide) (edge i)
    have hv := row_cost h hs (n:=4) (l:=3) (by decide) (by norm_num : (0:ℝ) ≤ 174238/10^6)
      ((c431 (Plaquette.ne_zero i)).trans (by norm_num [Finite.val]))
    norm_num [bigC,costCube,stepFee,zMax] at hi hv ⊢
    linarith only [hi,hv,(clean_edge i).2]

theorem big_means (h : Zone p j) (hr : Strong p j) (x : Point) :
    adj (reduced p 2) x ≤ 20*bigQ j ∧ adj (reduced p 3) x ≤ 20*bigC j ∧
      adj (reduced p 4) x ≤ 20*bigF j := by
  by_cases hx : x = 0
  · subst x
    have ht (n : ℕ) (b : ℝ) (hb : ∀ i, reduced p n (edge i) ≤ b) :
        adj (reduced p n) 0 ≤ 20*b := by
      apply (sum_le_sum (s:=univ) (f:=fun i => reduced p n (0-edge i)) fun i _ =>
        show _ ≤ b by rw [zero_sub,← opposite]; exact hb _).trans
      norm_num [sum_const,nsmul_eq_mul,dir_count]
    refine ⟨ht 2 _ (fun i => (big_edge h hr i).1),ht 3 _ (fun i => (big_edge h hr i).2),?_⟩
    exact ht 4 _ fun i => (four_short h hr i).trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨ha,hb,hc⟩ := big_num j
  obtain ⟨_,hq,hu,_⟩ := adj_cost h hr hx
  exact ⟨(fill_origin p 2 x).trans ((add_le_add hq (bubble_zero h)).trans ha),
    (fill_origin p 3 x).trans ((add_le_add hu (cube_origin h)).trans hb),
    (fill_origin p 4 x).trans ((add_le_add (mean_four h hr hx) (four_origin h)).trans hc)⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
