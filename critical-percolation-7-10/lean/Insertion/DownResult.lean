module

public import Insertion.DownCheck

@[expose] public section


/-! M17–M19 (1529–1533 and 1571–1575). Translate the integer comparisons into the exact real column bounds. -/
namespace C710.NoBLE.Finite.Down
open Finset
open scoped NNReal

noncomputable section

def cost (v : Vec) (n : ℕ) :=
  ((v.x:ℝ) + (n:ℝ)*v.y + (n:ℝ)*n*v.z)/10^10

def envelope (j : Fin 6) (v : Vec) (n : ℕ) :=
  cost v n * ((speed j:ℝ) / 10^7)^n

theorem translate (j : Fin 6) (v : Vec) (n w : ℕ)
    (h : poly v n * speed j ^ n * scale ≤ w * (10^10 * (10^7)^n)) :
    envelope j v n ≤ (units w:ℝ) := by
  unfold envelope cost units
  push_cast
  rw [div_pow,div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by norm_num [scale])).mpr
  unfold poly at h
  exact_mod_cast h

theorem both (j : Fin 6) {n : ℕ} (hc : pays j n = true) :
    envelope j (topR j) n ≤ (atOrder (inputs j) n 2:ℝ) ∧
    envelope j (topD j) n ≤ (atOrder (inputs j) n 3:ℝ) := by
  simp only [pays,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hr,hd⟩ := bounds (inputs j) n
  exact ⟨(translate _ _ _ _ hc.1).trans (NNReal.coe_le_coe.mpr hr),
    (translate _ _ _ _ hc.2).trans (NNReal.coe_le_coe.mpr hd)⟩

end

end C710.NoBLE.Finite.Down
