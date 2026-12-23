module

public import Insertion.MeanClean

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Control the binomial corrections by rational
coefficients before bounding the individual positions. -/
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

theorem small_return : 56409/10^6 ≤ returnPart ∧ returnPart ≤ 56410/10^6 := by
  obtain ⟨ha,hb⟩ := interval 1 1 (by decide) (by decide)
  norm_num [low,high] at ha hb
  norm_num [returnPart,refPower,alpha]
  constructor <;> linarith only [ha,hb]

theorem washed_nn (n : ℕ) (x : Point) : 0 ≤ washed n x :=
  ite_nonneg le_rfl (clean_nn _ _)

theorem cut_down (x : Point) :
    washed 2 x + 1128/10000 * bare 1 x ≤ bare 2 x ∧
    washed 3 x + 1692/10000 * bare 2 x ≤ bare 3 x + 96/10000 * bare 1 x := by
  have ha := mul_le_mul_of_nonneg_right small_return.1 (washed_nn 1 x)
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ return_nn small_return.2 2) (washed_nn 1 x)
  have h₁ := washed_nn 1 x
  have h₂ := washed_nn 2 x
  rw [← first_clean]
  constructor
  · linarith only [second_clean x,ha,h₁]
  have hg : 3 * returnPart * bare 2 x = 3 * returnPart * washed 2 x +
      6 * returnPart ^ 2 * washed 1 x := by
    rw [← second_clean]; ring
  have hd := mul_le_mul_of_nonneg_right small_return.1 (by
    rw [← second_clean]
    have := return_nn
    positivity : 0 ≤ bare 2 x)
  linarith only [third_clean x,hg,hc,hd,h₁,second_clean x,h₂,ha]

theorem bare_edge (i : Dir) :
    56409/10^6 ≤ bare 1 (edge i) ∧ bare 1 (edge i) ≤ 56410/10^6 ∧
    24211/10^6 ≤ bare 2 (edge i) ∧ bare 2 (edge i) ≤ 24212/10^6 ∧
    bare 3 (edge i) ≤ 36568/10^6 := by
  have ht (n : ℕ) (hn : n ≤ 4) : bare n (edge i) = alpha ^ n * coeff n (n+1) 0 := by
    rw [bare,ite_eq_right (Plaquette.ne_zero i),refPower,edge_green hn _ (edge_mem i)]
  have ha := interval 1 2 (by decide) (by decide)
  have hb := interval 2 3 (by decide) (by decide)
  have hc := interval 3 4 (by decide) (by decide)
  rw [ht 1 (by decide),ht 2 (by decide),ht 3 (by decide)]
  norm_num [high,low,alpha] at ha hb hc ⊢
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem clean_edge (i : Dir) :
    cleanPower 2 (edge i) ≤ 1785/10^5 ∧ cleanPower 3 (edge i) ≤ 3302/10^5 := by
  obtain ⟨ha,hb⟩ := cut_down (edge i)
  obtain ⟨hc,hd,he,hf,hg⟩ := bare_edge i
  rw [washed,ite_eq_right (Plaquette.ne_zero i)] at ha hb
  constructor <;> linarith only [ha,hb,hc,hd,he,hf,hg]

end C710.NoBLE.Directed.Spatial.Cut.Strip
