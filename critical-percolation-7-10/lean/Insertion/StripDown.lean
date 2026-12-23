module

public import Insertion.StripSquare

@[expose] public section


/-! M13 (1556). At most one of the two signs of a coordinate can
lead to the inner shell. Every such step reduces squared length. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem down {k : ℕ} {x : Point} (hx : l1 x = k+1)
    (f : Test) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ i, l1 (x-edge i) = k → f (x-edge i) ≤ c) :
    adj (fun y => if l1 y = k then f y else 0) x ≤ ((k:ℝ)+1)*c := by
  have hu (j : Fin 10) :
      (if l1 (x-edge (false,j)) = k then f (x-edge (false,j)) else 0) +
      (if l1 (x-edge (true,j)) = k then f (x-edge (true,j)) else 0) ≤
        ((x j).natAbs:ℝ)*c := by
    have ha := shift_l1 x (false,j)
    have hb := shift_l1 x (true,j)
    have hfa : l1 (x-edge (false,j)) + (x j).natAbs = l1 x + (x j-1).natAbs := by
      simpa [edge] using ha
    have hfb : l1 (x-edge (true,j)) + (x j).natAbs = l1 x + (x j- -1).natAbs := by
      simpa [edge] using hb
    have hk (h : 1 ≤ (x j).natAbs) := le_mul_of_one_le_left hc
      (show (1:ℝ) ≤ (x j).natAbs by exact_mod_cast h)
    split_ifs with h₁ h₂ h₃
    · omega
    · rw [add_zero]; exact (hf _ h₁).trans (hk (by omega))
    · rw [zero_add]; exact (hf _ h₃).trans (hk (by omega))
    · rw [add_zero]; positivity
  rw [adj,Fintype.sum_prod_type,Fintype.sum_bool,add_comm,← sum_add_distrib]
  apply (sum_le_sum fun j _ => hu j).trans_eq
  rw [← sum_mul,← Nat.cast_sum,← l1, hx]
  push_cast
  rfl

theorem down_layer {k : ℕ} {x : Point} (hx : l1 x = k+1) :
    adj (layer k) x ≤ ((k:ℝ)+1)*(R x-1) := by
  have hn : x ≠ 0 := fun he => by rw [he,l1_zero] at hx; omega
  exact down hx R _ (sub_nonneg.mpr (sq_lower hn)) fun i hi =>
    (descend x i (by omega)).1

theorem down_level {k : ℕ} {x : Point} (hx : l1 x = k+1) :
    adj (level k) x ≤ (k:ℝ)+1 := by
  have ht := down hx unit 1 zero_le_one (fun _ _ => le_rfl)
  rw [mul_one] at ht
  exact ht

theorem adj_layer (k : ℕ) (x : Point) : adj (layer k) x ≤ 20*(R x+1) := by
  have he : layer k ≤ R := by intro y; unfold layer; split; exact le_rfl; exact R_nn _
  exact (adj_mono he x).trans_eq (congrFun adj_R x)

theorem adj_level (k : ℕ) (x : Point) : adj (level k) x ≤ 20 := by
  have he : level k ≤ unit := by intro y; simp [level,unit]; split <;> norm_num
  exact (adj_mono he x).trans_eq (by norm_num [adj,unit,Dir])
end C710.NoBLE.Directed.Spatial.Cut.Strip
