module

public import Insertion.RouteSquare

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Split a marked link at its entering vertex. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

theorem marked_link (T X : PositiveKernel d) (k : Frequency d) (a : Pair d) (q : Site d)
    (e : Bool) (p m : Pair d → Site d) (A B : ℝ≥0∞)
    (hh : ∀ b c, w k (p c) ≤ A * w k (spanLeg e b c) + B * w k (m b)) :
    (∑' c, Blocks.pair T T X a c * w k (p c) * conv T X (sep c-q)) ≤
      A * (inside T X k q a e (square T) + inside T X k q a e (identified T)) +
        B * front T X k q a m := by
  have he (b : Pair d) : follow T X q (sep b) =
      ∑' c, Blocks.second T b c * conv T X (sep c-q) :=
    (step_eq b (fun y => conv T X (y-q))).symm
  have hu : inside T X k q a e (square T) + inside T X k q a e (identified T) =
      inside T X k q a e (Blocks.second T) := by
    simp only [inside,Blocks.second,add_mul,ENNReal.tsum_add,mul_add]
  rw [hu]
  simp only [Blocks.pair,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [inside,front,he,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum fun c => ?_
  apply (mul_le_mul_left (mul_le_mul_right (hh b c) _) _).trans_eq
  rw [mul_add,add_mul]
  congr 1 <;> ac_rfl

theorem reverse_price : cost (9/2) * sqPrice G + cost (9/7) * enterX G ≤
    reverseCap * G := by
  have he : cost (9/2) * sqPrice G + cost (9/7) * enterX G =
      (cost (9/2) * sqPrice 1 + cost (9/7) * enterX 1) * G := by
    unfold sqPrice enterX V; ring
  rw [he]
  apply mul_le_mul_left
  unfold sqPrice enterX V reverseCap triCap mixedCap zcap maxEntry rate Ordinary.U Ordinary.rate
    remCap r cost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

theorem Lines.back (h : Lines T X D k G) (a : Pair d) (q : Site d) :
    (∑' c, Blocks.pair T T X a c * w k (c.1-a.2) * conv T X (sep c-q)) ≤ reverseCap * G := by
  apply (marked_link T X k a q false (fun c => c.1-a.2) (fun b => b.2-a.2)
    (cost (9/2)) (cost (9/7)) ?_).trans
  · rw [id_zero,add_zero]
    exact (add_le_add (mul_le_mul_right (h.sq_price false a q) _)
      (mul_le_mul_right (h.enterX_price a q) _)).trans reverse_price
  intro b c
  have hh := (split_loss k (c.1-b.2) (b.2-a.2)).1
  rw [sub_add_sub_cancel] at hh
  exact hh

end C710.HKS.Gap
