module

public import Insertion.MatrixContraction

@[expose] public section


/-! M17–M19, lines 1571–1575. The omitted-order bound on each exact matrix recurrence. -/
namespace C710.NoBLE.Finite

noncomputable section
open scoped NNReal
open Finset
structure Decay (v : Exact) (a : ℝ≥0) : Prop where
  p : Bounded v.p (2*a)
  i : Bounded v.i (2*a)
  w : Bounded v.w (40*a)
  e : Bounded v.e (40*a)
  o : Bounded v.o (40*a)

variable {m : Inputs}

theorem decay (ht : test m) (n : ℕ) : Decay (exactState m n) ((1/4)^n) := by
  obtain ⟨b,d,c1,c2,a,_,_,_,p,i,_,s,_,h⟩ := ht
  induction n with
  | zero =>
    simp only [exactState,start,pow_zero]
    have hw := h.bound.weaken (by norm_num : (2:ℝ≥0) ≤ 40)
    exact ⟨p.bound.weaken (by norm_num),i.bound.weaken (by norm_num),
      (s.bound.pass a).weaken (by norm_num),hw.weaken (by norm_num),hw.weaken (by norm_num)⟩
  | succ n ih =>
    let C := if n%2 = 0 then m.C1 else m.C2
    have hc : shortRows (tr C) := by unfold C; split <;> assumption
    have hp : ∀ r : ℝ≥0, 1/5*(2*r) ≤ 2*(r*(1/4)) := by
      intro r
      rw [← mul_assoc,mul_comm r,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [← NNReal.coe_le_coe]; norm_num) zero_le
    have hw : ∀ r : ℝ≥0, 1/5*(40*r)+2*r ≤ 40*(r*(1/4)) := fun r => le_of_eq (by ring)
    rw [exactState,pow_succ]
    refine ⟨(ih.p.decay b).weaken (hp _),(ih.i.decay b).weaken (hp _),
      ((ih.w.decay d).plus (ih.p.pass hc)).weaken (hw _),?_,
      ((ih.o.decay d).plus (ih.i.pass hc)).weaken (hw _)⟩
    simp only [step]
    split
    · exact (ih.e.decay d).weaken ((le_add_of_nonneg_right zero_le).trans (hw _))
    exact ((ih.e.decay d).plus (ih.i.pass hc)).weaken (hw _)

set_option maxHeartbeats 1200000 in
theorem order_direct (ht : test m) (n : ℕ) (i : Fin 5) :
    (atOrder m n i : ℝ) ≤ 300*((n:ℝ)+4)*(1/4 : ℝ)^(n+1) := by
  have h := decay ht (n+1)
  obtain ⟨_,_,_,_,ha,hb,h2,h3,_,_,e,_,he,_⟩ := ht
  let H := if (n+2)%2 = 0 then m.H3 else m.H2
  have hh : shortRows H := by unfold H; split <;> assumption
  have y := e.bound.pass hb
  have w := (e.bound.pass hh).plus (he.bound.pass ha)
  have ho : Bounded (if (n+2)%2 = 0 then (exactState m (n+1)).e else (exactState m (n+1)).o)
      (40*((1/4)^(n+1))) := by split; exact h.e; exact h.o
  have up (a b c d e r : ℝ≥0) (ha : a ≤ 3*(2*r*2)) (hb : b ≤ 3*(2*r*2))
      (hc : c ≤ ((n+2+2:ℕ):ℝ≥0) * (3*(40*r*2)+3*(2*r*(2+2))))
      (hd : d ≤ ((n+2+1:ℕ):ℝ≥0) * (3*(40*r*2)+3*(2*r*(2+2))))
      (he : e ≤ ((n+2+2:ℕ):ℝ≥0) * (3*(40*r*2)+3*(2*r*(2+2))+3*(2*r*2))) :
      ((![a,b,c,d,e] : Amount) i : ℝ) ≤ 300*((n:ℝ)+4)*r := by
    have hi : ∀ x y : ℝ≥0, x ≤ y → (x:ℝ) ≤ y := fun _ _ h => h
    have hx := hi _ _ ha
    have hy := hi _ _ hb
    have hz := hi _ _ hc
    have hu := hi _ _ hd
    have hv := hi _ _ he
    push_cast at hx hy hz hu hv
    fin_cases i <;> simp <;>
      linarith only [hx,hy,hz,hu,hv,r.coe_nonneg,mul_nonneg (Nat.cast_nonneg n) r.coe_nonneg]
  apply le_trans (up _ _ _ _ _ _ (h.p.pair y) (h.i.pair y)
    (mul_le_mul_of_nonneg_left (add_le_add (h.w.pair e.bound) (h.p.pair w)) zero_le)
    (mul_le_mul_of_nonneg_left (add_le_add (h.e.pair e.bound) (h.i.pair w)) zero_le)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (ho.pair e.bound) (h.i.pair w))
      (h.i.pair y)) zero_le))
  simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,le_refl]

theorem order_price (ht : test m) (n : ℕ) (i : Fin 5) :
    (atOrder m n i : ℝ) ≤ envelope (n+2) := by
  apply (order_direct ht n i).trans
  simp only [envelope,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat]
  rw [pow_succ _ n,mul_comm _ (1/4:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (n:ℝ)]

end
end C710.NoBLE.Finite
