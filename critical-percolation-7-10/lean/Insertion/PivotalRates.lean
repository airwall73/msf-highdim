module

public import Insertion.RateRows
public import C710.Proofs.TrianglePivotal

@[expose] public section


/-! N24 and P11–P15, lines 655–660, 707–738, 769–792.
A finite-interval version of the positive Russo bound. All factors
in the rate are evaluated at the upper parameter. -/
noncomputable section
namespace C710.Continuation

open Triangle Orbit Diagrams Numeric StartingPoint
open scoped ENNReal

variable {p q : unitInterval} {j : Fin 5}

def radial (f : PositiveKernel 10) : PositiveKernel 10 :=
  fun x => ENNReal.ofReal (euclidean x ^ 2) * f x

def inserted (p : unitInterval) : PositiveKernel 10 :=
  conv J (convPow (positiveTau nnSteps p) 2)

def markedRate (p : unitInterval) (n l : ℕ) :=
  conv (conv (radial (inserted p)) (convPow (positiveTau nnSteps p) n)) (convPow J l)

def pivotPrice (p : unitInterval) (n l : ℕ) (x : Point) : ℝ≥0∞ :=
  markedRate p n l x + n * W p (n+1) (l+1) x

theorem add_conv (f g u : PositiveKernel 10) :
    conv (f+g) u = conv f u + conv g u := by
  rw [conv_comm,Spread.conv_add,conv_comm u,conv_comm u g]

theorem inside (hp : p ≤ q) (hb : Tails.ConnectionBK nnSteps q) (n : ℕ) (hn : n ≤ 1) :
    conv (radial (positiveTau nnSteps q)) (convPow (positiveTau nnSteps q) n) ≤
    conv (radial (positiveTau nnSteps p)) (convPow (positiveTau nnSteps p) n) +
    fun x => amount p q * (conv (radial (inserted q)) (convPow (positiveTau nnSteps q) n) x +
      n * conv (radial (positiveTau nnSteps q))
        (conv J (convPow (positiveTau nnSteps q) (n+1))) x) := by
  have ht : positiveTau nnSteps q ≤ positiveTau nnSteps p + fun x =>
      amount p q * inserted q x := pivotal hb p
  have hm : radial (positiveTau nnSteps q) ≤ radial (positiveTau nnSteps p) + fun x =>
      amount p q * radial (inserted q) x := by
    intro x
    refine (mul_le_mul_right (ht x) (ENNReal.ofReal (euclidean x ^ 2))).trans_eq ?_
    simp only [radial,Pi.add_apply,mul_add]
    ac_rfl
  interval_cases n
  · simpa only [show ∀ f : PositiveKernel 10, conv f (convPow (positiveTau nnSteps q) 0) = f
        from fun f => Spread.conv_atom_right f,show convPow (positiveTau nnSteps p) 0 =
          convPow (positiveTau nnSteps q) 0 from rfl,Nat.cast_zero,zero_mul,add_zero] using hm
  · simp only [Spread.pow_one,Nat.cast_one,one_mul]
    apply (conv_mono hm (le_refl (positiveTau nnSteps q))).trans
    rw [add_conv,conv_scale]
    have hmid := conv_mono (le_refl (radial (positiveTau nnSteps p))) ht
    rw [Spread.conv_add,conv_comm _ (fun x => amount p q * inserted q x),conv_scale,
      conv_comm (inserted q)] at hmid
    have hmo : radial (positiveTau nnSteps p) ≤ radial (positiveTau nnSteps q) :=
      fun x => mul_le_mul_right (Diagrams.tau_mono hp x) _
    intro x
    refine (add_le_add (hmid x) le_rfl).trans ?_
    simp only [Pi.add_apply,mul_add]
    rw [add_assoc,add_comm (amount p q * _)]
    exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right (conv_mono hmo le_rfl x) _))

theorem pivotal_increment (hp : p ≤ q) (hb : Tails.ConnectionBK nnSteps q)
    (n l : ℕ) (hn : n ≤ 1) (x : Point) :
    W q n l x ≤ W p n l x + amount p q * pivotPrice q n l x := by
  have hi := conv_mono (inside hp hb n hn) (le_refl (convPow J l))
  rw [add_conv,conv_scale] at hi
  let A := conv (radial (positiveTau nnSteps q))
    (conv J (convPow (positiveTau nnSteps q) (n+1)))
  have ha : conv A (convPow J l) = W q (n+1) (l+1) := by
    change conv (conv _ (conv J _)) (convPow J l) = conv (conv _ _) (convPow J (l+1))
    rw [conv_comm J,← conv_assoc,conv_assoc _ J,conv_comm J]
    rfl
  have hz : (fun y => conv (radial (inserted q)) (convPow (positiveTau nnSteps q) n) y +
      n * A y) = conv (radial (inserted q)) (convPow (positiveTau nnSteps q) n) +
      (fun y => n * A y) := rfl
  rw [hz,add_conv,conv_scale,ha] at hi
  exact hi x

/-- Remaining spatial estimates, lines 717–738 and 769–792. No
derivative, integral in p, or left endpoint is part of this input. -/
def PivotPrices : Prop :=
  ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    pivotPrice p 1 6 0 ≤ ENNReal.ofReal (allowance j 0) ∧
    (∀ x ≠ 0, pivotPrice p 0 0 x ≤ ENNReal.ofReal (allowance j 1)) ∧
    ∀ l : Fin 4, ∀ x ≠ 0, pivotPrice p 1 l.val x ≤ ENNReal.ofReal (allowance j l.succ.succ)

theorem advance_price (hb : Tails.ConnectionBK nnSteps p) (hp : OnRow j p)
    {i : Fin 6} {n l : ℕ} {x : Point} (hn : n ≤ 1)
    (hr : pivotPrice p n l x ≤ ENNReal.ofReal (allowance j i))
    (hs : W (left j) n l x ≤ ENNReal.ofReal (seed j i)) :
    W p n l x ≤ ENNReal.ofReal (smaller j i) := by
  have he : 20 * (right j - (left j:ℝ)) = 1574/10^6 := endpoint_increment j.val
  have ha : amount (left j) p ≤ ENNReal.ofReal (1574/10^6) :=
    ENNReal.ofReal_le_ofReal (by linarith [hp.2.1])
  have hd := margins j i
  refine (pivotal_increment hp.1 hb n l hn x).trans
    ((add_le_add hs (mul_le_mul' ha hr)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add hd.1
    (mul_nonneg (by norm_num) hd.2)]
  congr 1
  unfold allowance
  ring

theorem PivotPrices.rows (h : PivotPrices) (bk : ∀ p, Tails.ConnectionBK nnSteps p)
    (hi : Initial) : WeightRows := by
  intro j hj p hp hs
  have h₀ := at_left hi j hj (hp.1.trans_lt hp.2.2)
  obtain ⟨hu,hv,hw⟩ := h j hj p hp hs
  refine ⟨advance_price (bk p) hp (by decide) hu (h₀ 0),
    fun x hx => advance_price (bk p) hp (by decide) (hv x hx) ?_,
    fun l x hx => advance_price (bk p) hp (by decide) (hw l x hx) ?_⟩
  · apply le_trans _ (h₀ 1)
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · apply le_trans _ (h₀ l.succ.succ)
    have he : weights (left j) l.succ.succ = offOriginSup (W (left j) 1 l.val) := by
      fin_cases l <;> rfl
    rw [he]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

end C710.Continuation
