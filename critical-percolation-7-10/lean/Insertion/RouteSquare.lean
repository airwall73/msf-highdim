module

public import Insertion.RouteFront

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. The two marked square terms have the same upper bound. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

def spanLeg (e : Bool) (b c : Pair d) :=
  if e then c.2-b.1 else c.1-b.2

def inside (T X : PositiveKernel d) (k : Frequency d) (q : Site d)
    (a : Pair d) (e : Bool) (B : Pair d → Pair d → ℝ≥0∞) :=
  ∑' b, first T X a b * ∑' c, B b c * w k (spanLeg e b c) * conv T X (sep c-q)

def sqPrice (G : ℝ≥0∞) := triCap * (triCap * (mixedCap * G))

theorem Lines.mirror (h : Lines T X D k G) (x y : Site d) :
    conv T X (x-y) = conv T X (y-x) :=
  flip (T := conv T X) (Rotations.conv_invariant (AddEquiv.neg _) h.flipT h.even) x y

theorem Lines.sq_row (h : Lines T X D k G) (e : Bool) (b : Pair d) (y : Site d) :
    (∑' u, square T b (u,y+u) * w k (spanLeg e b (u,y+u))) ≤
      T (sep b) * T y * (mixedCap * G) := by
  have he (u : Site d) :
      square T b (u,y+u) = T (sep b) * T y * (T (b.1-y-u) * T (u-b.2)) := by
    simp only [square,sep]
    rw [flip h.flipT b.1 b.2,flip h.flipT b.2 u,flip h.flipT u (y+u),
      add_sub_cancel_right,sub_add_eq_sub_sub]
    rw [mul_comm _ (T y),mul_left_comm (T y),mul_assoc,mul_assoc,mul_left_comm _ (T y)]
  have hb (A B : PositiveKernel d) (hp : ∀ i, conv A B i ≤ mixedCap * G)
      (hh : ∀ u, T (b.1-y-u) * T (u-b.2) * w k (spanLeg e b (u,y+u)) =
        A (b.1-y-u) * B (u-b.2)) :
      (∑' u, square T b (u,y+u) * w k (spanLeg e b (u,y+u))) ≤
        T (sep b) * T y * (mixedCap * G) := by
    apply le_trans _ (mul_le_mul_right (hp (b.1-y-b.2)) _)
    rw [← bridge,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun u => by rw [he,mul_assoc (T (sep b) * T y),hh]
  cases e with
  | false =>
    apply hb T (lost k T) (by rw [conv_comm]; exact h.mixedT)
    exact fun u => mul_assoc _ _ _
  | true =>
    apply hb (lost k T) T h.mixedT
    intro u
    simp only [spanLeg,ite_true]
    rw [w_flip,sub_add_eq_sub_sub]
    exact mul_right_comm _ _ _

theorem Lines.sq_inner (h : Lines T X D k G) (e : Bool) (b : Pair d) (q : Site d) :
    (∑' c, square T b c * w k (spanLeg e b c) * conv T X (sep c-q)) ≤
      T (sep b) * (triCap * (mixedCap * G)) := by
  rw [← Ends.enter.tsum_eq, ENNReal.tsum_prod']
  have ht : (∑' y, T y * conv T X (y-q)) ≤ triCap := by
    simp_rw [fun y => h.mirror y q]
    exact h.crossed q
  apply le_trans _ (mul_le_mul_right (mul_le_mul_left ht _) _)
  simp only [Ends.enter,Equiv.coe_fn_mk,sep,add_sub_cancel_right,
    ← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (h.sq_row e b y) _).trans_eq ?_
  unfold sep
  ac_rfl

theorem Lines.sq_price (h : Lines T X D k G) (e : Bool) (a : Pair d) (q : Site d) :
    inside T X k q a e (square T) ≤ sqPrice G := by
  apply (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h.sq_inner e b q)
    (first T X a b)).trans
  simp_rw [← mul_assoc _ _ (triCap * (mixedCap * G)),ENNReal.tsum_mul_right,enter_gap h.flipT]
  exact mul_le_mul_left (h.crossed (sep a)) _

theorem id_zero (T X : PositiveKernel d) (k : Frequency d) (a : Pair d) (q : Site d) :
    inside T X k q a false (identified T) = 0 := by
  have hz (b c : Pair d) : identified T b c * w k (spanLeg false b c) = 0 := by
    by_cases h : b.2 = c.1
    · simp [spanLeg,h,w_zero]
    simp [identified,h]
  simp [inside,hz]

end C710.HKS.Gap
