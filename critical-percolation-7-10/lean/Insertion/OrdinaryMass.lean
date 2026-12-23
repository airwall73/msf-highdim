module

public import Insertion.HKSStage
public import Insertion.BoxOrders

@[expose] public section


/-! S12 and S14, lines 176–195 and 450–506. Charge the terminal
pair by keeping the two legs on its right as a bubble. This uses
only the original finite BCHSS upper diagram. -/
noncomputable section
namespace C710.HKS.Ordinary
open Blocks Spread Diagrams Exhaustion
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}
  {V : Finset (Site d)} {a : ℕ → Site d → ℝ}

theorem ending {T : PositiveKernel d} (ht : ∀ x, T (-x) = T x) (b : Pair d) :
    ∑' x, triangle T x b = bubble T (b.2-b.1) := by
  rw [bubble,← bridge]
  simp only [triangle,flip ht b.1 b.2,ENNReal.tsum_mul_right]
  rw [mul_comm]
  congr 1
  apply tsum_congr
  intro x
  rw [flip ht b.2 x]
  ac_rfl

theorem terminal {T X : PositiveKernel d} (ht : ∀ x, T (-x) = T x)
    (a : Pair d) :
    ∑' x, chain T X 0 a x = conv (conv X T) (bubble T) (a.2-a.1) := by
  simp only [chain]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left,ending ht]
  rw [entering ht,conv_assoc,conv_comm (bubble T),← conv_assoc]

def R : ℝ≥0∞ := ENNReal.ofReal (4530/10^6)
def U : ℝ≥0∞ := ENNReal.ofReal (1016260/10^6)

theorem last (h : Admissible S) (hs : Stage S p) (a : Pair d) :
    ∑' x, chain (positiveTau S p) (smeared S p) 0 a x ≤ R*U := by
  have ht := (even_lines h p).1
  rw [terminal ht,conv_comm,conv]
  apply (ENNReal.tsum_le_tsum fun y =>
    mul_le_mul_right (show conv (smeared S p) (positiveTau S p) (a.2-a.1-y) ≤ R from
      hs.cross h _) (bubble (positiveTau S p) y)).trans
  rw [ENNReal.tsum_mul_right,bubble_sum ht,mul_comm]
  exact mul_le_mul_right ((le_iSup (convPow (positiveTau S p) 3) 0).trans (hs.cap h)) _

theorem chain_cap (h : Admissible S) (hs : Stage S p) {ρ : ℝ≥0∞}
    (hb : blockBound S p ρ) (n : ℕ) (a : Pair d) :
    ∑' x, chain (positiveTau S p) (smeared S p) n a x ≤ ρ^n * (R*U) := by
  induction n generalizing a with
  | zero => simpa using last h hs a
  | succ n ih =>
    simp only [chain]
    rw [ENNReal.tsum_comm,pow_succ',mul_assoc]
    simp only [ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b) _).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul_left ((intact h hb).1 a) _

theorem majorant_cap (h : Admissible S) (hs : Stage S p) {ρ : ℝ≥0∞}
    (hb : blockBound S p ρ) (n : ℕ) :
    (∑' x, majorant S p n x) ≤ U * (ρ^n * (R*U)) := by
  unfold majorant
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (chain_cap h hs hb n b) _).trans ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left (((intact h hb).2.2 0).trans (hs.cap h)) _

def rate : ℝ := 197/10000

theorem blocks (h : Admissible S) (hs : Stage S p) :
    blockBound S p (ENNReal.ofReal rate) := by
  have hv : vDiagram S p ≤ ENNReal.ofReal (9670/10^6) := iSup_le (hs.triple h)
  refine (mul_le_mul' (mul_le_mul' (le_refl (2:ℝ≥0∞)) hv) (hs.cap h)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,rate]

theorem all_mass (h : Admissible S) (hs : Stage S p) (ha : FiniteOrders h.finite p V a)
    (n : ℕ) : ∑ x ∈ V, a (n+1) x ≤ 4680/10^6 * rate^n := by
  have hr : 0 ≤ rate := by norm_num [rate]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4680/10^6 * rate^n),
    ENNReal.ofReal_sum_of_nonneg (fun x _ => ha.nonneg _ x)]
  apply (Finset.sum_le_sum fun x _ => (ha.positive n x).trans (diagram_le h p _ n x)).trans
  apply (ENNReal.sum_le_tsum _).trans
  refine (majorant_cap h hs (blocks h hs) n).trans ?_
  unfold U R
  rw [← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (pow_nonneg hr _),← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [pow_nonneg hr n])

theorem one_mass (h : Admissible S) (hs : Stage S p)
    (ha : FiniteOrders h.finite p V a) :
    ∑ x ∈ V, a 1 x ≤ Cost.C^2*Cost.r := by
  have ht := all_mass h hs ha 0
  rw [_root_.pow_zero,mul_one] at ht
  exact ht.trans (by norm_num [Cost.C,Cost.r,Cost.T,Cost.B,Cost.k,Cost.l,
    Cost.e₁,Cost.e₂,Cost.e₃,Cost.η])

end C710.HKS.Ordinary
