module

public import Insertion.Choices
public import Insertion.Resolvent

@[expose] public section


/-! The q-weight of every stack at one genuine vertex, lines 554, 610. -/
noncomputable section
namespace C710.Squares

open Finset C710.Directed Numeric
open scoped ENNReal Classical

variable {h : List V} {x w : V} {D : Cuts} {n k : ℕ}

def consEquiv (α : Type) : Unit ⊕ (List α × α) ≃ List α where
  toFun
    | .inl _ => []
    | .inr (l,a) => a::l
  invFun
    | [] => .inl ()
    | a::l => .inr (l,a)
  left_inv := by rintro (_ | ⟨l,a⟩) <;> rfl
  right_inv := by intro l; cases l <;> rfl

theorem split_list {α : Type} (f : List α → ℝ≥0∞) :
    ∑' s, f s = f [] + ∑' s, ∑' t, f (t::s) := by
  rw [← (consEquiv α).tsum_eq f,Summable.tsum_sum ENNReal.summable ENNReal.summable,
    ENNReal.tsum_prod',tsum_fintype]
  simp [consEquiv]

abbrev Q := ENNReal.ofReal q

def term (D : Cuts) (x w : V) (G : List Tile → Prop) (s : List Tile) :=
  if Stack D x w s ∧ G s then (Q^4)^s.length else 0

def total (D : Cuts) (x w : V) (G : List Tile → Prop) := ∑' s, term D x w G s

/-- Keep the empty stack and group the others by their suffix. -/
theorem Selection.lower {G : List Tile → Prop} (hg : G []) (hs : Selection G D x w k) :
    1 + k * Q^4 * total D x w (fun _ => True) ≤ total D x w G := by
  unfold total
  rw [split_list (term D x w G),← ENNReal.tsum_mul_left]
  apply add_le_add (by simp [term,Stack,hg])
  refine ENNReal.tsum_le_tsum fun s => ?_
  by_cases h : Stack D x w s
  · obtain ⟨F,hc,hF⟩ := hs s h
    refine le_trans ?_ (ENNReal.sum_le_tsum F)
    have he (t) (ht : t ∈ F) : term D x w G (t::s) = (Q^4)^(s.length+1) := by
      rw [term,ite_eq_left (hF t ht),List.length_cons]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul,term,ite_eq_left ⟨h,trivial⟩,pow_succ' (Q^4) s.length,
      mul_assoc]
    exact mul_le_mul_left (show (k:ℝ≥0∞) ≤ F.card from Nat.cast_le.mpr hc) _
  simp [term,h]

/-- The monotone lower recurrence gives the geometric bound even
without assuming the stack sum finite. -/
theorem geometric_lower {a : ℝ} {m : ℝ≥0∞} (ha : 0 ≤ a) (ha' : a < 1)
    (hm : 1 + ENNReal.ofReal a * m ≤ m) :
    ENNReal.ofReal ((1-a)⁻¹) ≤ m := by
  by_cases ht : m = ⊤
  · simp [ht]
  have hh := ENNReal.toReal_mono ht hm
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht),
    ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at hh
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-a)]
  linarith

theorem cast_factor (k : ℕ) :
    (k:ℝ≥0∞)*Q^4 = ENNReal.ofReal ((k:ℝ)*q^4) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_pow qpos.le,ENNReal.ofReal_natCast]

/-- N07–N08 and R09, lines 554 and 610–614. The count is for the actual
first square and arbitrary suffixes at a fixed base, even with deletions. -/
theorem stack_lower (p : Past h x) (hb : Blocked D x n) (hn : n ≤ 36) (w : V) :
    ENNReal.ofReal (decorationFactor (initialCount h x) n) ≤ total D x w (Guard h x) := by
  have hn' : n ≤ initialCount h x := by unfold initialCount; split <;> omega
  have hf := (first_selection p hb w).lower (by trivial)
  have hl := (later_selection hb w).lower trivial
  rw [cast_factor] at hf hl
  have hq := qpos
  have hr : ((342-n : ℕ):ℝ) * q^4 < 1 := by
    rw [Nat.cast_sub (by omega : n ≤ 342)]
    norm_num [q,v]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb' := geometric_lower (by positivity) hr hl
  apply le_trans _ hf
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right hb' _))
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by norm_num) (by
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hr.le)))]
  apply le_of_eq
  congr 1
  rw [Nat.cast_sub hn',Nat.cast_sub (by omega : n ≤ 342)]
  have he : 1 - ((342:ℝ)-n)*q^4 = (v^4-H+n)*q^4 := by
    norm_num [q,v,H]
    ring
  unfold decorationFactor
  rw [Nat.cast_ofNat,he,mul_inv,div_eq_mul_inv]
  rw [mul_mul_mul_comm]
  simp [hq.ne']

end C710.Squares
