module

public import Insertion.ImageSum

@[expose] public section


/-! N08 and R09. The product comparison along each genuine path. -/
noncomputable section
namespace C710.Squares

open Finset C710.Directed Numeric
open scoped ENNReal Classical

variable {x y w : V} {h l : List V} {D : Cuts} {n : ℕ}

/-- The list excludes the starting point and includes the final point. -/
def Simple (D : Cuts) : List V → V → V → List V → Prop
  | _, x, y, [] => x = y
  | h, x, y, w::l => w ∈ near D x ∧ w ∉ h ∧ Simple D (x::h) w y l

def reserve (h : List V) (x : V) : ℝ := if Bent h x then pStar / pTwo else 1

def price (n : ℕ) : ℝ := 1 + n/129979

theorem reserve_le (h : List V) (x : V) : reserve h x ≤ 1 := by
  unfold reserve
  split <;> norm_num [pStar,pTwo]

theorem price_pos (n : ℕ) : 1 ≤ price n := by unfold price; simp; positivity

theorem refund (k : ℝ) (n : ℕ) :
    price n * decorationFactor k n = decorationFactor k 0 := by
  norm_num [price,decorationFactor,v,H]
  field_simp
  ring

/-- N08, line 554. A site with B must be followed by a site without B.
At a plain site retain the smaller of the two possible next factors.
The two rational tests are q L₁ = p_* and p₂² ≤ q² L₁ L₂. -/
theorem reserve_step (p : Past (x::h) w) :
    reserve h x * pTwo ≤ decorationFactor (initialCount h x) 0 * q * reserve (x::h) w := by
  by_cases hb : Bent h x
  · norm_num [reserve,initialCount,hb,p.isolated hb,pStar,pTwo,decorationFactor,q,v,H]
  unfold reserve initialCount
  rw [ite_eq_right hb,ite_eq_right hb]
  split <;> norm_num [pStar,pTwo,decorationFactor,q,v,H]

/-- R09, lines 610–614. Each price restores the corresponding
undamaged local factor exactly. -/
theorem local_credit (p : Past h x) (pw : Past (x::h) w)
    (hb : Blocked D x n) (hn : n ≤ 36) :
    ENNReal.ofReal (reserve h x) * ENNReal.ofReal pTwo ≤
      ENNReal.ofReal (price n) * (total D x w (Guard h x) * Q) *
        ENNReal.ofReal (reserve (x::h) w) := by
  have hk : n ≤ initialCount h x := by unfold initialCount; split <;> omega
  have hd : 0 ≤ decorationFactor (initialCount h x) n := by
    unfold decorationFactor
    have h1 : 0 ≤ (initialCount h x : ℝ)-n := sub_nonneg.mpr (Nat.cast_le.mpr hk)
    have h2 : 0 ≤ v^4-H+n := by norm_num [v,H]; positivity
    positivity
  have hp := (zero_le_one.trans (price_pos n))
  have hv : 0 ≤ reserve h x := by unfold reserve; split <;> norm_num [pStar,pTwo]
  have he := reserve_step pw
  rw [← refund _ n] at he
  have he' := ENNReal.ofReal_le_ofReal he
  have hq := qpos
  rw [ENNReal.ofReal_mul hv,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (mul_nonneg hp hd),ENNReal.ofReal_mul hp,mul_assoc _ _ (ENNReal.ofReal q)] at he'
  exact he'.trans (mul_le_mul_left (mul_le_mul_right
    (mul_le_mul_left (stack_lower p hb hn w) _) _) _)

def bill (f : V → ℕ) (R : Finset V) := ∏ u ∈ R, ENNReal.ofReal (price (f u))

theorem bill_one (f : V → ℕ) (R : Finset V) : 1 ≤ bill f R :=
  one_le_prod fun i _ => by simpa using ENNReal.ofReal_le_ofReal (price_pos (f i))

/-- N08, R09. Each affected base is removed from R on use. The terminal
case uses only reserve ≤ 1, including a possible final bent vertex. -/
theorem pay_path (f : V → ℕ) (R : Finset V)
    (hb : ∀ x, Blocked D x (f x)) (hn : ∀ x, f x ≤ 36)
    (hr : ∀ u, u ∉ h → u ∉ R → f u = 0)
    (p : Past h x) (hl : Simple D h x y l) :
    ENNReal.ofReal (reserve h x) * ENNReal.ofReal pTwo ^ l.length ≤
      bill f R * credit D h x y l := by
  induction l generalizing R x h with
  | nil =>
    change x = y at hl
    subst y
    simp only [List.length_nil,pow_zero,mul_one]
    exact le_trans (by simpa using ENNReal.ofReal_le_ofReal (reserve_le h x) :
      ENNReal.ofReal (reserve h x) ≤ 1) (one_le_mul_of_one_le_of_one_le
        (bill_one f R) (credit_nil D h x))
  | cons w l ih =>
    obtain ⟨hw,hf,hl⟩ := hl
    have pw := p.push (mem_near.mp hw).1 hf
    have ht := ih (R.erase x) (fun u hu hut => hr u (fun he =>
      hu (List.mem_cons.mpr (Or.inr he))) (fun he =>
        hut (mem_erase.mpr ⟨fun e => hu (List.mem_cons.mpr (Or.inl e)),he⟩))) pw hl
    have hr' : ENNReal.ofReal (price (f x)) * bill f (R.erase x) = bill f R := by
      by_cases hm : x ∈ R
      · exact mul_prod_erase R (fun u => ENNReal.ofReal (price (f u))) hm
      simp [hr x p.new hm,price,erase_eq_of_notMem hm]
    rw [List.length_cons,pow_succ',← mul_assoc]
    apply (mul_le_mul_left (local_credit p pw (hb x) (hn x)) _).trans
    rw [mul_assoc _ (ENNReal.ofReal (reserve (x::h) w))]
    apply (mul_le_mul_right ht _).trans
    rw [mul_mul_mul_comm,hr']
    exact mul_le_mul_right (credit_cons hw hf l y) _

end C710.Squares
