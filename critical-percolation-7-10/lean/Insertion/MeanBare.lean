module

public import Insertion.MeanEdge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Off-origin prices at a neighbour and
outside the nearest shell. -/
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

theorem bare_adj (n : ℕ) (hn : n ≤ 4) (x : Point) :
    adj (bare n) x = 20 * offGreen n x := by
  have he (y : Point) : bare n y = alpha^n * coeff n n y - alpha^n*coeff n n 0 * atom y := by
    by_cases hy : y = 0 <;> simp [bare,hy,refPower,atom]
  simp only [adj,he,sum_sub_distrib,← mul_sum]
  rw [← adj,← adj,adj_eq (coeff _ _),← ReturnCertificate.advance hn]
  unfold offGreen
  ring

theorem near_bare (i : Dir) :
    6220/10^6 ≤ offGreen 1 (edge i) ∧ offGreen 1 (edge i) ≤ 6221/10^6 ∧
    11763/10^6 ≤ offGreen 2 (edge i) ∧ offGreen 2 (edge i) ≤ 11764/10^6 ∧
    offGreen 3 (edge i) ≤ 18770/10^6 := by
  have he (n : ℕ) (hn : n ≤ 3) :
      alpha^n*low n (n+2) - alpha^n*high n n/20 ≤ offGreen n (edge i) ∧
      offGreen n (edge i) ≤ alpha^n*high n (n+2) - alpha^n*low n n/20 := by
    rw [offGreen,adj_atom_near,mul_one,edge_green (by omega) _ (edge_mem i)]
    have h₁ := interval n (n+2) (by omega) (by omega)
    have h₂ := interval n n (by omega) (by omega)
    have hr := pow_nonneg alpha_nn n
    exact ⟨sub_le_sub (mul_le_mul_of_nonneg_left h₁.1 hr)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂.2 hr) (by norm_num)),
      sub_le_sub (mul_le_mul_of_nonneg_left h₁.2 hr)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂.1 hr) (by norm_num))⟩
  have h₁ := he 1 (by decide)
  have h₂ := he 2 (by decide)
  have h₃ := he 3 (by decide)
  norm_num [low,high,alpha] at h₁ h₂ h₃
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 4700000 in
theorem outer_three {x : Point} (hx : 2 ≤ l1 x) : offGreen 3 x ≤ 16124/10^6 := by
  apply (offGreen_le 3 (by decide) _).trans
  by_cases he : 4 ≤ l1 x
  · exact (mul_le_mul_of_nonneg_left (green_loose (by decide : 1 ≤ 3)
      (by decide) 4 he) (pow_nonneg alpha_nn _)).trans (by norm_num [shellCap,Shell.bound,Shell.row,alpha])
  apply (mul_le_mul_of_nonneg_left (delayed_le (by decide : 1 ≤ 3) (by decide) 4 x
    (by omega)) (pow_nonneg alpha_nn _)).trans
  rcases show l1 x = 2 ∨ l1 x = 3 by omega with hl|hl <;>
    norm_num [hl,delayed,shellCap,Shell.bound,Shell.row,high,max_def,alpha]

end C710.NoBLE.Directed.Spatial.Cut.Strip
