module

public import Insertion.RouteFaces
public import Insertion.LoopCS

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Cut the remaining triangle into two quadratic sums. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

def energy (X F : PositiveKernel d) (a : Site d) :=
  ∑' i, ∑' u, X i * X u * (F (a+i+u))^2

def cubic (X R B : PositiveKernel d) (a q : Site d) :=
  ∑' u, ∑' i, ∑' j, X u * X i * X j * B (i+j) * R (a-i+u) * R (j+u-q)

theorem cubic_sq (hx : ∀ i, X (-i) = X i) (R B : PositiveKernel d) (a q : Site d) :
    cubic X R B a q ^ 2 ≤ energy X B 0 * (energy X R a * energy X R (-q)) := by
  let A := fun (i : Site d) => ∑' u, X u * R (a-i+u)^2
  let C := fun (j : Site d) => ∑' u, X u * R (j+u-q)^2
  let H := fun (i j : Site d) => ∑' u, X u * R (a-i+u) * R (j+u-q)
  have hi (i j) : (H i j)^2 ≤ A i * C j := by
    refine schwarz _ _ _ fun u => le_of_eq ?_
    ring
  have he (i j) :
      (X i * X j * B (i+j) * H i j)^2 ≤
        (X i * X j * B (0+i+j)^2) * (X i * A i * (X j * C j)) := by
    rw [zero_add,mul_pow]
    apply (mul_le_mul_right (hi i j) _).trans_eq
    ring
  have hs := schwarz (fun v : Pair d => X v.1 * X v.2 * B (0+v.1+v.2)^2)
    (fun v => X v.1 * A v.1 * (X v.2 * C v.2))
    (fun v => X v.1 * X v.2 * B (v.1+v.2) * H v.1 v.2) (fun v => he v.1 v.2)
  simp only [ENNReal.tsum_prod',ENNReal.tsum_mul_left,ENNReal.tsum_mul_right] at hs
  have ha : (∑' i, X i * A i) = energy X R a := by
    unfold energy
    rw [← (Equiv.neg _).tsum_eq (fun i => ∑' u, X i * X u * R (a+i+u)^2)]
    simp only [A,Equiv.neg_apply,hx,← sub_eq_add_neg,mul_assoc,ENNReal.tsum_mul_left]
  have hc : (∑' j, X j * C j) = energy X R (-q) := by
    simp only [C,energy,mul_assoc,ENNReal.tsum_mul_left,show ∀ j u : Site d,
      -q+j+u = j+u-q from fun j u => by abel]
  rw [ha,hc] at hs
  apply le_trans _ hs
  apply le_of_eq
  congr 1
  unfold cubic
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  unfold H
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun u => by ac_rfl

end C710.HKS.Gap
