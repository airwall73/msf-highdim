module

public import Insertion.DoubleWalk

@[expose] public section


/-! S12, S14, lines 450–456, 477–486 and 491–506. Deduce
the order-zero row from the ordinary expansion. The remaining
Fourier comparison in V₀ is precisely the two-step term. -/
noncomputable section
namespace C710.HKS.Double

open Criterion Lace CubeStep Diagrams Numeric Tails Finset
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a R : ℕ → Site d → ℝ}

def pairLine (S : Set (Site d)) (p : unitInterval) (x : Site d) :=
  ENNReal.ofReal (z S p) * conv (positiveStep S) (smeared S p) x

/-- The integral comparison HKS (5.104)–(5.105) and its initial
version, lines 454–456 and 491–498. -/
def TwoStepLoss (S : Set (Site d)) (p : unitInterval) : Prop :=
  ∀ k ∈ torusBox d, ∀ s : Finset (Site d),
    ∑ x ∈ s, pairLine S p x * smeared S p x * ENNReal.ofReal (weight k x) ≤
      ENNReal.ofReal ((5*Cost.k^2*Cost.l*Cost.g*Cost.e₃)*(1-stepSymbol S k))

theorem mass (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hi : z S p = 1 ∨ MarkedBounds S p) :
    conv (smeared S p) (smeared S p) 0 ≤ ENNReal.ofReal Cost.B := by
  rcases hi with hz|hm
  · refine (initial_mass h hu (by omega) hz).trans
      (ENNReal.ofReal_le_ofReal (hc.e2.trans ?_))
    norm_num [Cost.B,Cost.k,Cost.l,Cost.e₂]
  let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
  have he : smeared S p = conv A (positiveTau S p) := (conv_scale _ _ _).symm
  rw [he,conv_assoc,← conv_assoc (positiveTau S p),conv_comm (positiveTau S p),
    conv_assoc A (positiveTau S p),← Spread.pow_two]
  exact (hm 2 (by decide) (by decide) 0).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc.e2 (by norm_num)))

theorem weighted (h : Admissible S) (hne : S.Nonempty)
    (hc : neighbourCost S p ≤ ENNReal.ofReal (Cost.k^2*Cost.l*(1850/10^6)))
    (ht : TwoStepLoss S p) (k : Frequency d) (hk : k ∈ torusBox d) (s : Finset (Site d)) :
    ∑ x ∈ s, smeared S p x ^ 2 * ENNReal.ofReal (weight k x) ≤
      ENNReal.ofReal (Cost.v₀*(1-stepSymbol S k)) := by
  let c := Cost.k^2*Cost.l*(1850/10^6)
  have hn : 0 ≤ c := by norm_num [c,Cost.k,Cost.l]
  have hg := sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hne k)).2
  have he (x) : smeared S p x ^ 2 ≤ ENNReal.ofReal c * positiveStep S x +
      pairLine S p x * smeared S p x := by
    have hw : ENNReal.ofReal (z S p) * positiveStep S x * smeared S p x ≤
        ENNReal.ofReal c * positiveStep S x := by
      by_cases hx : x ∈ S
      · rw [mul_right_comm]
        refine mul_le_mul_left (le_trans ?_ hc) _
        unfold neighbourCost
        apply mul_le_mul_right
        exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
      simp [positiveStep,stepKernel,hx]
    have hz := mul_le_mul_right (conv_mono (le_refl (positiveStep S)) (Deletion.first_step h p) x)
      (ENNReal.ofReal (z S p))
    rw [Spread.conv_add,Pi.add_apply,Spread.conv_atom_right,mul_add] at hz
    rw [sq]
    apply le_trans (mul_le_mul_left hz (smeared S p x))
    rw [add_mul]
    exact add_le_add hw le_rfl
  have hs : (∑ x ∈ s, ENNReal.ofReal c * positiveStep S x * ENNReal.ofReal (weight k x)) ≤
      ENNReal.ofReal (c*(1-stepSymbol S k)) := by
    have hD (x) : 0 ≤ stepKernel S x := by by_cases hx : x ∈ S <;> simp [stepKernel,hx]
    have hf : Summable (fun x => stepKernel S x * weight k x) := by
      apply summable_of_ne_finset_zero (s := h.finite.toFinset)
      intro x hx
      simp [stepKernel,show x ∉ S from fun he => hx (h.finite.mem_toFinset.mpr he)]
    simp only [positiveStep,mul_assoc,← ENNReal.ofReal_mul (hD _),← mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hD x) (weight_nonneg k x))]
    rw [← ENNReal.ofReal_mul hn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((hf.sum_le_tsum s (fun x _ => mul_nonneg (hD x) (weight_nonneg k x))).trans_eq
        (Symbol.cosine_loss h.finite hne k)) hn)
  refine (sum_le_sum fun x _ => mul_le_mul_left (he x) (ENNReal.ofReal (weight k x))).trans ?_
  simp only [add_mul,sum_add_distrib]
  refine (add_le_add hs (ht k hk s)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hn hg) (mul_nonneg (by norm_num
    [Cost.k,Cost.l,Cost.g,Cost.e₃]) hg),← add_mul]
  rfl

theorem zero (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hi : z S p = 1 ∨ MarkedBounds S p)
    (hb : ConnectionBK S p) (he : Expansion S p a R) (h0 : a 0 0 = 0)
    (hne : neighbourCost S p ≤ ENNReal.ofReal (Cost.k^2*Cost.l*(1850/10^6)))
    (ht : TwoStepLoss S p) : Row S (a 0) (Cost.B/2) (Cost.v₀/2) := by
  have ha (x) : 2 * ENNReal.ofReal (a 0 x) ≤ smeared S p x ^ 2 := by
    by_cases hx : x = 0
    · simp [hx,h0]
    apply le_trans _ (half h hb hx)
    apply mul_le_mul_right
    apply le_trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (he.zero x hx)))
    exact ENNReal.ofReal_toReal_le
  have check {f : Site d → ℝ} {b : ℝ} (hf : ∀ x, 0 ≤ f x) (s : Finset (Site d))
      (hs : ∑ x ∈ s, smeared S p x ^ 2 * ENNReal.ofReal (f x) ≤ ENNReal.ofReal b) (hb : 0 ≤ b) :
      ∑ x ∈ s, a 0 x * f x ≤ b/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← ENNReal.ofReal_le_ofReal_iff hb,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_sum_of_nonneg
        (fun x _ => mul_nonneg (he.nonneg 0 x) (hf x)),mul_sum]
    refine (sum_le_sum fun x _ => ?_).trans hs
    rw [ENNReal.ofReal_mul (he.nonneg 0 x),← mul_assoc]
    norm_num
    exact mul_le_mul_left (ha x) _
  constructor
  · intro s
    have hm : ∑ x ∈ s, smeared S p x ^ 2 ≤ ENNReal.ofReal Cost.B := by
      have hu' := mass hd h hu hc hi
      simp only [conv,zero_sub,(Blocks.even_lines h p).2,← sq] at hu'
      exact (ENNReal.sum_le_tsum _).trans hu'
    simpa using check (f := fun _ => 1) (fun _ => zero_le_one) s
      (b := Cost.B) (by simpa using hm) (by norm_num [Cost.B,Cost.k,Cost.l,Cost.e₂])
  intro k hk s
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  rw [div_mul_eq_mul_div]
  exact check (weight_nonneg k) s (weighted h hn hne ht k hk s)
    (mul_nonneg (by norm_num [Cost.v₀,Cost.k,Cost.l,Cost.g,Cost.e₃])
      (sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hn k)).2))

end C710.HKS.Double
