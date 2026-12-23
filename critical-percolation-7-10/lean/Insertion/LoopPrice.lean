module

public import Insertion.LoopLimit

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. The three nonzero displacements and the full identified price. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

def thirdPrice (G : ℝ≥0∞) := cost (45/10^5)*G
def idPrice (G : ℝ≥0∞) := basePrice G + sidePrice G + sidePrice G + thirdPrice G

theorem third (h : Lines T X D k G)
    (hh : Quadratic X (conv T X) (lost k X) G) (a q : Site d) :
    cubic X (conv T X) (lost k X) a q ≤ thirdPrice G := by
  apply le_square
  apply (cubic_sq h.even _ _ a q).trans
  apply (mul_le_mul' hh.mark (mul_le_mul' (hh.ret _) (hh.ret _))).trans
  unfold markPrice thirdPrice
  rw [mul_right_comm,mul_pow]
  apply mul_le_mul_left
  unfold pairPrice cost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow]
  norm_num

theorem Lines.id_price (h : Lines T X D k G)
    (hh : Quadratic X (conv T X) (lost k X) G) (a : Pair d) (q : Site d) :
    inside T X k q a true (identified T) ≤ idPrice G := by
  let K := kernel3 T X k (sep a) q
  let Y := fun u i j => X u * X i * X j * lost k X (i+j) *
    conv T X (sep a-i+u) * conv T X (j+u-q)
  have hu (u i j : Site d) : K u i j ≤
      (if u = 0 then K u i j else 0) + (if i = 0 then K u i j else 0) +
      (if j = 0 then K u i j else 0) + Y u i j := by
    by_cases e : u = 0
    · simp only [e,ite_true]; exact ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)).trans
        (le_add_of_nonneg_right bot_le)
    by_cases f : i = 0
    · simp only [e,f,ite_true,ite_false,zero_add]
      exact (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
    by_cases g : j = 0
    · simp only [e,f,g,ite_true,ite_false,zero_add]
      exact le_add_of_nonneg_right bot_le
    apply le_trans _ (le_add_of_nonneg_left bot_le)
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul'
      (mul_le_mul' (mul_le_mul' (h.first u e) (h.first i f)) (h.first j g)) (h.dom (i+j))) _) _
  rw [id_eq h.flipT]
  apply (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun i =>
    ENNReal.tsum_le_tsum (hu u i)).trans
  have h0 (P : Prop) [Decidable P] (f : Site d → ℝ≥0∞) :
      (∑' x, if P then f x else 0) = if P then ∑' x, f x else 0 := by
    by_cases hp : P <;> simp [hp]
  simp only [ENNReal.tsum_add,h0,tsum_ite_eq]
  exact add_le_add (add_le_add (add_le_add (h.face_u (sep a) q) (h.face_i (sep a) q))
    (h.face_j (sep a) q)) (third h hh (sep a) q)

end C710.HKS.Gap
