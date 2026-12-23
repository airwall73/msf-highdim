module

public import Insertion.StripDown

@[expose] public section


/-! M13 (1556). Weighted inner-shell counts at lengths four and five. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem walk_layer2 : walk 2 (layer 2) 0 = 800 := by
  have he : walk 2 (layer 2) 0 = walk 2 R 0 := by
    refine walk_equal _ fun y hl hp => ?_
    rcases (show l1 y = 0 ∨ l1 y = 2 by omega) with h|h
    · rw [l1_eq_zero.mp h]; simp [layer,l1_zero,R_zero]
    simp [layer,h]
  norm_num [he,walk_R]

theorem walk_layer3 : walk 3 (layer 3) 0 = 22860 := by
  have he : walk 3 (layer 3) 0 = walk 3 (R-level 1) 0 := by
    refine walk_equal _ fun y hl hp => ?_
    rcases (show l1 y = 1 ∨ l1 y = 3 by omega) with h|h
    · simp [layer,level,h,R_one h]
    simp [layer,level,h]
  norm_num [he,walk_sub,walk_R,unit_returns]

theorem four_layer : walk 4 (layer 2) 0 ≤ 93600 := by
  let f : Test := (fun x => 3*(R-unit) x) + (fun x => 40*level 1 x)
  have hu : walk 4 (layer 2) 0 ≤ walk 3 f 0 := by
    rw [← adj_walk]
    refine local_walk _ _ fun y hy => ?_
    rw [Reach,l1_zero,zero_add] at hy
    rcases (show l1 y = 1 ∨ l1 y = 3 by omega) with h|h
    · apply (adj_layer 2 y).trans
      norm_num [f,level,unit,h,R_one h]
    apply (down_layer (k:=2) h).trans
    norm_num [f,level,unit,h]
  apply hu.trans
  simp only [f,walk_add,walk_mul,walk_sub]
  norm_num [walk_R,walk_unit,unit_returns]

theorem four_level : walk 4 (level 2) 0 ≤ 46800 := by
  let f : Test := (fun x => 3*unit x) + (fun x => 20*level 1 x)
  have hu : walk 4 (level 2) 0 ≤ walk 3 f 0 := by
    rw [← adj_walk]
    refine local_walk _ _ fun y hy => ?_
    rw [Reach,l1_zero,zero_add] at hy
    rcases (show l1 y = 1 ∨ l1 y = 3 by omega) with h|h
    · apply (adj_level 2 y).trans
      norm_num [f,level,unit,h]
    apply (down_level (k:=2) h).trans
    norm_num [f,level,unit,h]
  apply hu.trans
  norm_num [f,walk_add,walk_mul,walk_unit,unit_returns]

theorem no_three : adj (layer 3) 0 = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have h := unit_change 0 i
  rw [l1_zero] at h
  exact ite_eq_right (by omega)

theorem five_layer : walk 5 (layer 3) 0 ≤ 4732560 := by
  let f : Test := (fun x => 4*(R-unit+atom) x) + (fun x => 20*(layer 2+level 2) x)
  have hu : walk 5 (layer 3) 0 ≤ walk 4 f 0 := by
    rw [← adj_walk]
    refine local_walk _ _ fun y hy => ?_
    rw [Reach,l1_zero,zero_add] at hy
    rcases (show l1 y = 0 ∨ l1 y = 2 ∨ l1 y = 4 by omega) with h|h|h
    · rw [l1_eq_zero.mp h,no_three]
      norm_num [f,layer,level,unit,atom,R_zero,l1_zero]
    · apply (adj_layer 3 y).trans
      have hn : y ≠ 0 := fun he => by rw [he,l1_zero] at h; omega
      simp only [f,layer,level,h,unit,atom,hn,ite_false,ite_true,Pi.add_apply,Pi.sub_apply]
      linarith [show 1 ≤ R y from sq_lower hn]
    have hn : y ≠ 0 := fun he => by rw [he,l1_zero] at h; omega
    apply (down_layer (k:=3) h).trans
    norm_num [f,layer,level,h,unit,atom,hn]
  apply hu.trans
  simp only [f,walk_add,walk_mul,walk_sub]
  simp only [Pi.add_apply,Pi.sub_apply,walk_R,walk_unit,returns.1]
  push_cast
  linarith only [four_layer,four_level]

theorem small_layers : nb 4 (layer 2) 0 ≤ 47200 ∧ nb 5 (layer 3) 0 ≤ 2972340 := by
  rw [nb4,nb5,walk_layer2,walk_layer3,show walk 0 (layer 2) 0 = 0 by simp [walk,layer,l1_zero],
    show walk 1 (layer 3) 0 = 0 from no_three]
  constructor <;> linarith only [four_layer,five_layer]
end C710.NoBLE.Directed.Spatial.Cut.Strip
