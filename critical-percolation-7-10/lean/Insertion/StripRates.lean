module

public import Insertion.StripGreen
public import Insertion.SharpDelay

@[expose] public section


/-! M13 (1091–1128, 1556). Even returns through eight steps,
and signed nonbacktracking polynomials at the ten-step cutoff. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open ReturnCertificate

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem returns :
    walk 4 atom 0 = 1140 ∧ nb 4 atom 0 = 360 ∧ nb 5 atom 0 = 0 ∧
    nb 6 atom 0 = 30600 ∧ nb 7 atom 0 = 0 ∧ nb 8 atom 0 = 3539160 ∧ nb 9 atom 0 = 0 := by
  have he : atom = coeff 0 0 := funext fun x => (Triangle.delta x).symm
  have p0 := even_rate 0 1 (by decide +kernel)
  have p1 := odd_rate 1 (by decide +kernel)
  have p2 := even_rate 1 20 (by decide +kernel)
  have p3 := odd_rate 3 (by decide +kernel)
  have p4 := even_rate 2 1140 (by decide +kernel)
  have p5 := odd_rate 5 (by decide +kernel)
  have p6 := even_rate 3 102800 (by decide +kernel)
  have p7 := odd_rate 7 (by decide +kernel)
  have p8 := even_rate 4 12310900 (by decide +kernel)
  have p9 := odd_rate 9 (by decide +kernel)
  norm_num at p0 p2 p4 p6 p8
  simp only [he,nb4,nb5,nb6,nb7,nb8,nb9,walk_coeff (by decide : 0 ≤ 4)]
  norm_num [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9]

open Sharp

set_option maxHeartbeats 1700000 in
theorem bound1 : nb 10 (coeff 1 0) 0 ≤ 20^10 * (104875/10^9) := by
  have h0 := (interval 1 0 (by decide) (by decide)).1
  have h2 := (interval 1 2 (by decide) (by decide)).2
  have h4 := (interval 1 4 (by decide) (by decide)).1
  have h6 := (interval 1 6 (by decide) (by decide)).2
  have h8 := (interval 1 8 (by decide) (by decide)).1
  have h10 := (interval 1 10 (by decide) (by decide)).2
  rw [nb10]
  simp only [walk_coeff (by decide : 1 ≤ 4)]
  norm_num [low,high] at h0 h2 h4 h6 h8 h10 ⊢
  linarith

set_option maxHeartbeats 1700000 in
theorem bound2 : nb 10 (coeff 2 0) 0 ≤ 20^10 * (421767/10^9) := by
  have h0 := (interval 2 0 (by decide) (by decide)).1
  have h2 := (interval 2 2 (by decide) (by decide)).2
  have h4 := (interval 2 4 (by decide) (by decide)).1
  have h6 := (interval 2 6 (by decide) (by decide)).2
  have h8 := (interval 2 8 (by decide) (by decide)).1
  have h10 := (interval 2 10 (by decide) (by decide)).2
  rw [nb10]
  simp only [walk_coeff (by decide : 2 ≤ 4)]
  norm_num [low,high] at h0 h2 h4 h6 h8 h10 ⊢
  linarith

theorem bound2_10 : coeff 2 10 0 ≤ 1095/10^6 :=
  (interval 2 10 (by decide) (by decide)).2.trans (by norm_num [high])

theorem bound3_10 : coeff 3 10 0 ≤ 5500/10^6 :=
  (interval 3 10 (by decide) (by decide)).2.trans (by norm_num [high])

theorem bound3_2 : coeff 3 2 0 ≤ 156504/10^6 :=
  (interval 3 2 (by decide) (by decide)).2.trans (by norm_num [high])

set_option maxHeartbeats 800000 in
theorem charge_eq (p : unitInterval) :
    charge p 6 = 360*(p:ℝ)^4 + 91800*(p:ℝ)^6 + 17695800*(p:ℝ)^8 +
      (p:ℝ)^10*(6*nb 10 (T p) 0 + nb 10 (pair p) 0) := by
  obtain ⟨_,h4,h5,h6,h7,h8,h9⟩ := returns
  simp only [charge,Nat.reduceAdd,Nat.reduceSub,sum_range_succ,range_zero,sum_empty,
    h4,h5,h6,h7,h8,h9]
  ring
end C710.NoBLE.Directed.Spatial.Cut.Strip
