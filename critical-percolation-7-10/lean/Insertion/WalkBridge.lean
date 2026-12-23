module

public import C710.Proofs.TriangleInitial
public import Insertion.WeightedRows

@[expose] public section


/-! N12, revised lines 558–562. Mark one of the unit increments of
an ordinary nearest-neighbour walk. Translation commutes with the marked
step. The resulting bridge formula is multiplied by its endpoint mass,
so the calculation also applies to unreachable endpoints. -/

noncomputable section
namespace C710.WalkBridge
open Finset Orbit Triangle StartingPoint Diagrams
open scoped ENNReal

abbrev V := Site 10
local notation "E" => nn.finite.toFinset
local notation "η" => (degree nnSteps : ℝ)⁻¹

def P : ℕ → V → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | t+1 => Lace.average nnSteps (P t)

theorem P_pos (t : ℕ) (x : V) : 0 ≤ P t x := by
  induction t generalizing x with
  | zero => by_cases hx : x = 0 <;> simp [P,hx]
  | succ t ih =>
    rw [P,Lace.average_sum nn.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ih _)

theorem power (t : ℕ) : convPow J t = fun x => ENNReal.ofReal (P t x) := by
  induction t with
  | zero => funext x; by_cases hx : x = 0 <;> simp [P,convPow,hx]
  | succ t ih =>
    rw [convPow,conv_comm,ih]
    exact funext (average_real (P_pos t))

def marked (i : Fin 10) (f : V → ℝ) (x : V) : ℝ :=
  η * ∑ y ∈ E, (y i : ℝ) * f (x-y)

theorem exchange (i : Fin 10) (f : V → ℝ) (x : V) :
    marked i (Lace.average nnSteps f) x = Lace.average nnSteps (marked i f) x := by
  simp only [marked,Lace.average_sum nn.finite,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [sub_right_comm x y z]
  ring

theorem moment (t : ℕ) (i : Fin 10) (x : V) :
    ((t:ℝ)+1)*marked i (P t) x = (x i:ℝ)*P (t+1) x := by
  induction t generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,marked,P,Lace.average_sum nn.finite,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · subst y; ring
    · simp [sub_eq_zero,h]
  | succ t ih =>
    have h : marked i (P (t+1)) x = Lace.average nnSteps (marked i (P t)) x :=
      exchange i (P t) x
    rw [Nat.cast_succ,add_mul,one_mul]
    conv_lhs => lhs; rw [h]
    conv_rhs => rw [P]
    conv_lhs => rhs; rw [marked]
    simp only [Lace.average_sum nn.finite,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have ht := ih (x-y)
    rw [Pi.sub_apply,Int.cast_sub] at ht
    linear_combination η * ht

theorem unit (y : V) (hy : y ∈ E) : ∑ i, (y i : ℝ)^2 = 1 := by
  have h := nn.finite.mem_toFinset.mp hy
  rw [nnSteps,← Returns.step_image] at h
  obtain ⟨⟨i,b⟩,_,rfl⟩ := h
  cases b <;> simp [Returns.step, Pi.single_apply,apply_ite Int.cast]

theorem displacement (x y : V) (hy : y ∈ E) :
    euclidean (x-y)^2 = euclidean x^2 + 1 - 2 * ∑ i, (x i:ℝ) * (y i:ℝ) := by
  rw [euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),← unit y hy,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Int.cast_sub]
  ring

theorem mean_square (t : ℕ) (x : V) :
    ((t:ℝ)+1)*Lace.average nnSteps (fun u => euclidean u^2 * P t u) x =
      (((t:ℝ)-1)*euclidean x^2 + ((t:ℝ)+1))*P (t+1) x := by
  have h₁ : (∑ i, (x i:ℝ) * (((t:ℝ)+1)*marked i (P t) x)) =
      euclidean x^2 * P (t+1) x := by
    simp only [moment, euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have h₂ : ((t:ℝ)+1)*Lace.average nnSteps (fun u => euclidean u^2 * P t u) x =
      ((t:ℝ)+1)*(euclidean x^2+1)*P (t+1) x -
        2 * ∑ i, (x i:ℝ) * (((t:ℝ)+1)*marked i (P t) x) := by
    rw [P]
    simp only [Lace.average_sum nn.finite,marked,mul_sum]
    rw [sum_comm (s := univ),← sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [displacement x y hy]
    simp only [sub_mul,mul_sub]
    congr 1
    · ring
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [h₂,h₁]
  ring

def bridge (t : ℕ) (x : V) : ℝ :=
  ((t:ℝ)+1)*((t:ℝ)+2*euclidean x^2)/6 * P t x

/-- At each new step include the squared norm of the final endpoint. -/
theorem bridge_step (t : ℕ) (x : V) :
    bridge (t+1) x =
      Lace.average nnSteps (bridge t) x + euclidean x^2 * P (t+1) x := by
  have h : Lace.average nnSteps (bridge t) x =
      ((t:ℝ)+1)*t/6 * P (t+1) x +
      ((t:ℝ)+1)*Lace.average nnSteps (fun u => euclidean u^2 * P t u) x / 3 := by
    rw [P,div_eq_mul_inv]
    simp only [bridge,Lace.average_sum nn.finite,mul_sum,sum_div,← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [h,mean_square,bridge,Nat.cast_succ]
  ring

theorem triangle (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' i, ∑' j, f i j) = ∑' n, ∑ i ∈ range (n+1), f i (n-i) := by
  simp_rw [← Nat.sum_antidiagonal_eq_sum_range_succ f]
  rw [← ENNReal.tsum_prod,
    ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (fun p : ℕ × ℕ => f p.1 p.2),
    ENNReal.tsum_sigma']
  exact tsum_congr fun n => (Finset.tsum_subtype (antidiagonal n)
    (fun p => f p.1 p.2))

theorem recurrence (F G : ℕ → PositiveKernel 10) (h₀ : G 0 = F 0)
    (h : ∀ n x, G (n+1) x = conv J (G n) x + F (n+1) x) :
    conv walkGreen (fun x => ∑' t, F t x) = fun x => ∑' t, G t x := by
  have he (t : ℕ) (x : V) : (∑ i ∈ range (t+1), conv (convPow J i) (F (t-i)) x) = G t x := by
    induction t generalizing x with
    | zero =>
      rw [sum_range_one,Nat.sub_zero,h₀]
      exact congrFun (Spread.conv_atom (F 0)) x
    | succ t ih =>
      rw [sum_range_succ',h]
      have h1 (i : ℕ) : conv (convPow J (i+1)) (F (t+1-(i+1))) =
          conv J (conv (convPow J i) (F (t-i))) := by
        rw [convPow,conv_comm _ J,conv_assoc,Nat.succ_sub_succ_eq_sub]
      simp only [h1,Nat.sub_zero]
      congr 1
      · conv_rhs => rw [show G t = _ from (funext ih).symm]
        simp only [conv,mul_sum,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      · exact congrFun (Spread.conv_atom _) _
  funext x
  calc
    _ = ∑' i, ∑' j, conv (convPow J i) (F j) x := by
      simp only [conv,walkGreen,J,← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun i => ?_
      simp only [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
    _ = _ := (triangle (fun i j => conv (convPow J i) (F j) x)).trans (tsum_congr fun n => he n x)

def series (f : ℕ → V → ℝ) : PositiveKernel 10 :=
  fun x => ∑' n, ENNReal.ofReal (f n x)

theorem green_sum {f g : ℕ → V → ℝ} (hf : ∀ n x, 0 ≤ f n x)
    (hg : ∀ n x, 0 ≤ g n x) (h₀ : g 0 = f 0)
    (h : ∀ n x, g (n+1) x = Lace.average nnSteps (g n) x + f (n+1) x) :
    conv walkGreen (series f) = series g := by
  apply recurrence (fun n x => ENNReal.ofReal (f n x)) (fun n x => ENNReal.ofReal (g n x))
  · simp [h₀]
  intro n x
  have ha : 0 ≤ Lace.average nnSteps (g n) x := by
    rw [Lace.average_sum nn.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hg _ _)
  rw [h,average_real (hg n),ENNReal.ofReal_add ha (hf _ _)]

theorem green : walkGreen = series P := by
  funext x
  exact tsum_congr fun n => congrFun (power n) x

def weighted (n : ℕ) (x : V) := euclidean x^2 * P n x

theorem weighted_sum : walkDiagram 1 0 = series bridge := by
  have hp (n x) : 0 ≤ weighted n x := mul_nonneg (sq_nonneg _) (P_pos n x)
  have hb (n x) : 0 ≤ bridge n x := mul_nonneg (by positivity) (P_pos n x)
  have hw : (fun x => ENNReal.ofReal (euclidean x ^ 2) * walkGreen x) = series weighted := by
    funext x
    rw [green]
    simp only [series,weighted, ENNReal.ofReal_mul (sq_nonneg _),ENNReal.tsum_mul_left]
  rw [walkDiagram,Spread.pow_one,hw,show convPow (positiveStep nnSteps) 0 = Spread.atom 10 from rfl,
    Spread.conv_atom_right,conv_comm]
  apply green_sum hp hb _ bridge_step
  funext x
  by_cases hx : x = 0 <;> simp [bridge,weighted,P,hx,euclidean]

def twice (t : ℕ) (x : V) := ((t:ℝ)+1) * P t x
def thrice (t : ℕ) (x : V) := ((t:ℝ)+1)*((t:ℝ)+2)/2 * P t x

theorem twice_pos (t : ℕ) (x : V) : 0 ≤ twice t x :=
  mul_nonneg (by positivity) (P_pos t x)

theorem thrice_pos (t : ℕ) (x : V) : 0 ≤ thrice t x :=
  mul_nonneg (by positivity) (P_pos t x)

theorem twice_eq : convPow walkGreen 2 = series twice := by
  rw [Spread.pow_two]
  conv_lhs => rhs; rw [green]
  apply green_sum P_pos twice_pos
  · funext x; simp [twice]
  intro t x
  simp only [twice,Nat.cast_succ,P,Lace.average_sum nn.finite,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

theorem thrice_eq : convPow walkGreen 3 = series thrice := by
  rw [convPow,conv_comm,twice_eq]
  apply green_sum twice_pos thrice_pos
  · funext x; norm_num [thrice,twice]
  intro t x
  simp only [thrice,twice,Nat.cast_succ,P,Lace.average_sum nn.finite,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun y _ => by ring

/-- N12, lines 558–562, with the negative term moved to the left.
This identity does not require subtracting infinite sums. -/
theorem identity (x : V) :
    3 * walkDiagram 1 0 x + convPow walkGreen 2 x =
      convPow walkGreen 3 x + ENNReal.ofReal (euclidean x^2) * convPow walkGreen 2 x := by
  rw [weighted_sum,twice_eq,thrice_eq]
  simp only [series,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  refine tsum_congr fun t => ?_
  have hb : 0 ≤ bridge t x := mul_nonneg (by positivity) (P_pos _ _)
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (twice_pos _ _),
    ← ENNReal.ofReal_add (thrice_pos _ _) (mul_nonneg (sq_nonneg _) (twice_pos _ _))]
  congr 1
  unfold bridge twice thrice
  ring

/-- The simple-walk resolvent equation holds as a sum of nonnegative
terms. It does not need transience. -/
theorem green_step (n : ℕ) :
    convPow walkGreen (n+1) = convPow walkGreen n + conv J (convPow walkGreen (n+1)) := by
  have e : walkGreen = Spread.atom 10 + conv J walkGreen := by
    funext x
    rw [conv_comm]
    simp only [walkGreen,conv,Pi.add_apply,← ENNReal.tsum_mul_right]
    rw [tsum_eq_zero_add' ENNReal.summable,ENNReal.tsum_comm]
    rfl
  rw [convPow]
  conv_lhs => rhs; rw [e]
  rw [Spread.conv_add,Spread.conv_atom_right,← conv_assoc,conv_comm _ J,conv_assoc]

open Filter Topology

/-- The lazy polynomial approximation in AUX2 is dominated by the
least positive resolvent. Its limit therefore gives the reverse of
the upper bound in Triangle.walk_power. -/
theorem exact_power {n : ℕ} (hn : 2*n < 10) : convPow walkGreen n = I n := by
  apply le_antisymm (walk_power hn)
  induction n with
  | zero =>
    intro x
    by_cases hx : x = 0 <;> simp [I,delta,convPow,hx]
  | succ n ih =>
    have he : I n ≤ convPow walkGreen n := ih (by omega)
    have aux (m : ℕ) :
        (∀ x, 0 ≤ part (n+1) m x) ∧
        ∀ x, ENNReal.ofReal (part (n+1) m x) ≤ convPow walkGreen (n+1) x := by
      induction m with
      | zero => simp [part,integralMode,cut]
      | succ m hi =>
        have h₀ := (order (show 2*n < 10 by omega)).2
        have hav (x : V) : 0 ≤ Lace.average nnSteps (part (n+1) m) x := by
          rw [Lace.average_sum nn.finite]
          exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hi.1 _)
        constructor
        · intro x
          rw [Triangle.recurrence hn,blend]
          exact div_nonneg (add_nonneg (h₀ _) (add_nonneg (hi.1 _) (hav _))) (by norm_num)
        intro x
        rw [Triangle.recurrence hn,blend,div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add (h₀ _) (add_nonneg (hi.1 _) (hav _)),
          ENNReal.ofReal_add (hi.1 _) (hav _),← average_real hi.1]
        refine (mul_le_mul' le_rfl (add_le_add (he x) (add_le_add (hi.2 x)
          (conv_mono (le_refl J) hi.2 x)))).trans ?_
        rw [add_left_comm,← Pi.add_apply,← green_step,← two_mul,← mul_assoc]
        rw [show ENNReal.ofReal ((2:ℝ)⁻¹) * 2 = 1 by
          rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          norm_num,one_mul]
    intro x
    exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (part_limit hn x))
      (Eventually.of_forall fun m => (aux m).2 x)

def value (x : V) : ℝ :=
  (coeff 3 0 x + (euclidean x^2-1)*coeff 2 0 x)/3

/-- The stated real-valued initializer, now including the origin. -/
theorem weighted_exact (x : V) :
    0 ≤ value x ∧ walkDiagram 1 0 x = ENNReal.ofReal (value x) := by
  have h := identity x
  rw [exact_power (by decide : 2*2 < 10),exact_power (by decide : 2*3 < 10)] at h
  unfold I at h
  have h₁ : 3*walkDiagram 1 0 x + ENNReal.ofReal (coeff 2 0 x) ≠ ⊤ := by
    rw [h]
    finiteness
  obtain ⟨h₁,_⟩ := ENNReal.add_ne_top.mp h₁
  have h₂ : walkDiagram 1 0 x ≠ ⊤ := by
    intro he
    simp [he] at h₁
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h₁ (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ((order (by decide : 2*3 < 10)).2 _),
    ENNReal.toReal_ofReal ((order (by decide : 2*2 < 10)).2 _),
    ENNReal.toReal_ofReal (sq_nonneg _)] at hr
  norm_num at hr
  have hv : value x = (walkDiagram 1 0 x).toReal := by
    unfold value
    linarith
  rw [hv,ENNReal.ofReal_toReal h₂]
  exact ⟨ENNReal.toReal_nonneg,rfl⟩

def dot (x y : V) := ∑ i, (x i:ℝ) * (y i:ℝ)

theorem project (t : ℕ) (x y : V) :
    dot x y * P (t+1) x =
      ((t:ℝ)+1)*η * ∑ z ∈ E, dot z y * P t (x-z) := by
  have h : dot x y * P (t+1) x =
      ∑ i, (y i:ℝ) * (((t:ℝ)+1)*marked i (P t) x) := by
    simp only [dot,sum_mul,moment]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  simp only [marked,dot,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem radial (t : ℕ) (x : V) :
    weighted (t+1) x = ((t:ℝ)+1)*η * ∑ y ∈ E, dot x y * P t (x-y) := by
  have hd (y : V) : dot y x = dot x y := by simp [dot,mul_comm]
  simpa only [weighted,euclidean, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    show dot x x = ∑ i, (x i:ℝ)^2 by simp [dot,pow_two],hd] using project t x x

theorem acute {y z : V} (hy : y ∈ E) (hz : z ∈ E) (h : z ≠ y) : dot z y ≤ 0 := by
  have hy' := nn.finite.mem_toFinset.mp hy
  have hz' := nn.finite.mem_toFinset.mp hz
  rw [nnSteps,← Returns.step_image] at hy' hz'
  obtain ⟨⟨i,b⟩,_,rfl⟩ := hy'
  obtain ⟨⟨j,c⟩,_,rfl⟩ := hz'
  by_cases he : i = j
  · subst j
    cases b <;> cases c <;> simp [dot,Returns.step,Pi.single_apply,apply_ite Int.cast] at h ⊢
  · have hh (k : Fin 10) : (Returns.step (j,c) k:ℝ) * (Returns.step (i,b) k:ℝ) = 0 := by
      by_cases hk : i = k
      · subst k; simp [Returns.step,he]
      simp [Returns.step,Ne.symm hk]
    exact le_of_eq (sum_eq_zero fun k _ => hh k)

/-- Retain only the positive part of the two marked increments. -/
theorem diagonal (t : ℕ) (x y : V) (hy : y ∈ E) :
    dot x y * P (t+1) (x-y) ≤
      P (t+1) (x-y) + ((t:ℝ)+1)*η * P t (x-y-y) := by
  have hd : dot x y = 1 + dot (x-y) y := by
    simp only [dot,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib,← pow_two,unit y hy]
    ring
  rw [hd,add_mul,one_mul,project]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ z ∈ E, if z = y then P t (x-y-y) else 0 := by
      refine sum_le_sum fun z hz => ?_
      by_cases he : z = y
      · subst z
        simp [dot,← pow_two,unit y hy]
      rw [ite_eq_right he]
      exact mul_nonpos_of_nonpos_of_nonneg (acute hy hz he) (P_pos _ _)
    _ = _ := by simp [hy]

theorem weighted_le (t : ℕ) (x : V) :
    weighted (t+2) x ≤ Lace.average nnSteps (twice (t+1)) x +
      2*η*(η * ∑ y ∈ E, thrice t (x-y-y)) := by
  rw [radial,Lace.average_sum nn.finite]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  apply (mul_le_mul_of_nonneg_left (diagonal t x y hy)
    (by positivity : 0 ≤ ((↑(t+1 : ℕ):ℝ)+1)*η)).trans
  unfold twice thrice
  rw [Nat.cast_succ]
  exact le_of_eq (by ring)

/-- N13, lines 562–566. The two equal marked steps carry mass
2 times the square of the step price, per direction. -/
def shift2 (f : PositiveKernel 10) (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (2*η*η) * ∑ y ∈ E, f (x-y-y)

theorem shift2_real (t : ℕ) (x : V) :
    shift2 (fun w => ENNReal.ofReal (thrice t w)) x =
      ENNReal.ofReal (2*η*(η * ∑ y ∈ E, thrice t (x-y-y))) := by
  rw [shift2,← mul_assoc (2*η),ENNReal.ofReal_mul (by positivity : 0 ≤ 2*η*η),
    ENNReal.ofReal_sum_of_nonneg (fun y _ => thrice_pos t (x-y-y))]

theorem shift2_conv (f g : PositiveKernel 10) :
    conv (shift2 f) g = shift2 (conv f g) := by
  unfold shift2
  rw [conv_scale,conv_comm _ g,conv_comm f g]
  funext x
  simp only [conv,mul_sum,Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine sum_congr rfl fun y _ => ?_
  apply congrArg (fun a : ℝ≥0∞ => ENNReal.ofReal (2*η*η)*a)
  exact tsum_congr fun z => by rw [sub_right_comm x z y,sub_right_comm (x-y) z y]

theorem shift2_mono {f g : PositiveKernel 10} (h : f ≤ g) : shift2 f ≤ shift2 g :=
  fun _ => mul_le_mul' le_rfl (sum_le_sum fun _ _ => h _)

theorem weighted_one (x : V) :
    weighted 1 x = Lace.average nnSteps (twice 0) x := by
  rw [radial 0,Lace.average_sum nn.finite]
  simp only [Nat.cast_zero,zero_add,one_mul,twice]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  by_cases he : x = y
  · subst x
    simp [dot,← pow_two,unit y hy]
  simp [P,sub_eq_zero,he]

theorem weighted_bound :
    (fun x => ENNReal.ofReal (euclidean x ^ 2) * walkGreen x) ≤
      conv J (convPow walkGreen 2) + shift2 (convPow walkGreen 3) := by
  have hw : (fun x => ENNReal.ofReal (euclidean x ^ 2) * walkGreen x) = series weighted := by
    funext x
    rw [green]
    simp only [series,weighted, ENNReal.ofReal_mul (sq_nonneg _),ENNReal.tsum_mul_left]
  rw [hw,twice_eq,thrice_eq]
  intro x
  have h1 : conv J (series twice) x = ∑' t, ENNReal.ofReal (Lace.average nnSteps (twice t) x) := by
    simp_rw [← average_real (twice_pos _)]
    simp only [conv,series,← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
  have h2 : shift2 (series thrice) x =
      ∑' t, ENNReal.ofReal (2*η*(η * ∑ y ∈ E, thrice t (x-y-y))) := by
    simp_rw [← shift2_real]
    simp only [shift2,series,ENNReal.tsum_mul_left,
      Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have h0 : weighted 0 x = 0 := by
    by_cases hx : x = 0 <;> simp [weighted,euclidean,P,hx]
  rw [Pi.add_apply,h1,h2,series,tsum_eq_zero_add' ENNReal.summable,h0,
    ENNReal.ofReal_zero,zero_add,tsum_eq_zero_add' ENNReal.summable,
    tsum_eq_zero_add' (f := fun t => ENNReal.ofReal (Lace.average nnSteps (twice t) x))
      ENNReal.summable,weighted_one,add_assoc,← ENNReal.tsum_add]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun t => ?_)
  have hp : 0 ≤ Lace.average nnSteps (twice (t+1)) x := by
    rw [Lace.average_sum nn.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => twice_pos _ _)
  rw [← ENNReal.ofReal_add hp (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => thrice_pos _ _)))]
  exact ENNReal.ofReal_le_ofReal (weighted_le t x)

theorem powers (f : PositiveKernel 10) (n m : ℕ) :
    conv (convPow f n) (convPow f m) = convPow f (n+m) := by
  induction m with
  | zero => exact Spread.conv_atom_right _
  | succ m ih =>
    rw [convPow,← conv_assoc,ih]
    rfl

theorem shorten (n l : ℕ) :
    conv (convPow walkGreen (n+1)) (convPow J l) ≤ convPow walkGreen (n+1) := by
  induction l with
  | zero => exact le_of_eq (Spread.conv_atom_right _)
  | succ l ih =>
    conv_lhs => rhs; rw [convPow]
    rw [← conv_assoc,conv_comm _ J]
    refine (conv_mono le_rfl ih).trans ?_
    intro x
    conv_rhs => rw [green_step]
    exact le_add_self

theorem diagram_le (n l : ℕ) :
    walkDiagram n l ≤ convPow walkGreen (n+2) + shift2 (convPow walkGreen (n+3)) := by
  unfold walkDiagram
  apply (conv_mono (conv_mono weighted_bound le_rfl) le_rfl).trans
  have ha (f g h : PositiveKernel 10) : conv (f+g) h = conv f h + conv g h := by
    rw [conv_comm,Spread.conv_add,conv_comm h f,conv_comm h g]
  rw [ha,ha,shift2_conv,shift2_conv,conv_assoc J,powers,powers,
    show 2+n = n+2 from Nat.add_comm ..,show 3+n = n+3 from Nat.add_comm ..,
    conv_assoc J]
  apply add_le_add
  · apply (conv_mono le_rfl (shorten (n+1) l)).trans
    rw [conv_comm]
    simpa [Spread.pow_one] using shorten (n+1) 1
  · exact shift2_mono (shorten (n+2) l)

theorem shrink (r : ℕ) (x : V) (hr : r ≤ l1 x) :
    ∃ y : V, l1 y = r ∧ ∀ i, (y i).natAbs ≤ (x i).natAbs := by
  by_cases h : l1 x = r
  · exact ⟨x,h,fun _ => le_rfl⟩
  have h₀ : ∃ i, 0 < (x i).natAbs := by
    by_contra! hn
    have ht : l1 x = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hn i)
    omega
  obtain ⟨i,hi⟩ := h₀
  let y : V := fun j => if j = i then (((x i).natAbs-1 : ℕ) : ℤ) else x j
  have he : l1 y + 1 = l1 x := by
    have h₁ : (∑ j : Fin 10, if j = i then (1 : ℕ) else 0) = 1 := by simp
    rw [← h₁,l1,l1,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp [y]; omega
    simp [y,hj]
  obtain ⟨u,hu,hy⟩ := shrink r y (by omega)
  refine ⟨u,hu,fun j => (hy j).trans ?_⟩
  by_cases hj : j = i
  · subst j; simp [y]
  simp [y,hj]
termination_by l1 x
decreasing_by change l1 y < l1 x; omega

theorem drop_two {x y : V} (hx : 8 ≤ l1 x) (hy : y ∈ E) : 6 ≤ l1 (x-y-y) := by
  have h : l1 y ≤ 1 := (nn.finite.mem_toFinset.mp hy).2
  have ht : l1 x ≤ l1 (x-y-y) + l1 y + l1 y := by
    unfold l1
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [Pi.sub_apply]
    omega
  omega

open Numeric

theorem shell {n r : ℕ} (hn : 2*n < 10) {a : ℝ}
    (h : ∀ u, l1 u = r → coeff n 0 u ≤ a) (x : V) (hx : r ≤ l1 x) :
    convPow walkGreen n x ≤ ENNReal.ofReal a := by
  obtain ⟨y,hy,hxy⟩ := shrink r x hx
  rw [exact_power hn]
  exact ENNReal.ofReal_le_ofReal (((order hn).1.decreasing y x hxy).trans (h y hy))

/-- N13, revised lines 562–566. Only the two specified shells are needed. -/
theorem exterior {n : ℕ} (hn : n ≤ 1) {a b : ℝ} (ha : 0 ≤ a)
    (h₈ : ∀ u, l1 u = 8 → coeff (n+2) 0 u ≤ a)
    (h₆ : ∀ u, l1 u = 6 → coeff (n+3) 0 u ≤ b)
    (l : ℕ) (x : V) (hx : 8 ≤ l1 x) :
    walkDiagram n l x ≤ ENNReal.ofReal (a+b/10) := by
  have h₁ := shell (by omega) h₈ x hx
  have h₂ : shift2 (convPow walkGreen (n+3)) x ≤ ENNReal.ofReal (b/10) := by
    unfold shift2
    refine (mul_le_mul' le_rfl (sum_le_sum (s := E) (g := fun _ => ENNReal.ofReal b)
      fun y hy => shell (by omega) h₆ (x-y-y) (drop_two hx hy))).trans ?_
    have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
    have hc : (E).card = 20 := by rw [← Set.ncard_eq_toFinset_card _ nn.finite]; exact hd
    rw [sum_const,nsmul_eq_mul,hc,hd,← mul_assoc,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))
  refine (diagram_le n l x).trans ((add_le_add h₁ h₂).trans ?_)
  have he : 0 ≤ b := by
    obtain ⟨u,hu,_⟩ := shrink 6 x (by omega)
    exact ((order (n := n+3) (by omega)).2 u).trans (h₆ u hu)
  rw [ENNReal.ofReal_add ha (by positivity)]

def walkPrefix : ℕ → V → ℝ
  | 0 => value
  | l+1 => Lace.average nnSteps (walkPrefix l)

theorem prefix_exact (l : ℕ) (x : V) :
    0 ≤ walkPrefix l x ∧ walkDiagram 1 l x = ENNReal.ofReal (walkPrefix l x) := by
  induction l generalizing x with
  | zero => exact weighted_exact x
  | succ l ih =>
    have he : walkDiagram 1 (l+1) = conv J (walkDiagram 1 l) := by
      unfold walkDiagram
      conv_lhs => rhs; rw [convPow]
      rw [← conv_assoc,conv_comm _ J]
    have hh : walkDiagram 1 l = fun y => ENNReal.ofReal (walkPrefix l y) :=
      funext fun y => (ih y).2
    rw [he,hh,average_real (fun y => (ih y).1),walkPrefix,Lace.average_sum nn.finite]
    exact ⟨mul_nonneg (by positivity) (sum_nonneg fun y _ => (ih _).1),rfl⟩

theorem zero_exact (x : V) :
    walkDiagram 0 0 x = ENNReal.ofReal (euclidean x^2 * coeff 1 0 x) := by
  have hh : walkGreen = I 1 := by
    simpa only [Spread.pow_one] using exact_power (by decide : 2*1 < 10)
  rw [walkDiagram,show convPow (positiveStep nnSteps) 0 = Spread.atom 10 from rfl,
    Spread.conv_atom_right,show convPow walkGreen 0 = Spread.atom 10 from rfl,
    Spread.conv_atom_right,hh,ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

end C710.WalkBridge

namespace C710.Continuation
open WalkBridge StartingPoint Orbit
open scoped ENNReal

/-- N14 and Q07, revised lines 562–574 and 1611–1638. Upper bounds
on the two individual shells with their rational budget. -/
def PairBudget (n : ℕ) (c : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a+b/10 ≤ c ∧
    (∀ u, l1 u = 8 → coeff (n+2) 0 u ≤ a) ∧
    (∀ u, l1 u = 6 → coeff (n+3) 0 u ≤ b)

/-- N14–N15, lines 562–574. These remaining numerical tests involve
only ordinary Green coefficients at distance at most 10. -/
structure InitialTable : Prop where
  singleton : alpha^2 * walkPrefix 6 0 ≤ initial 0
  smallZero : ∀ x ≠ 0, l1 x ≤ 7 → alpha * (euclidean x^2 * coeff 1 0 x) ≤ initial 1
  smallOne : ∀ l : Fin 4, ∀ x ≠ 0, l1 x ≤ 7 →
    alpha^2 * walkPrefix l.val x ≤ initial l.succ.succ
  farZero : PairBudget 0 (825/10^6)
  farOne : PairBudget 1 (9449/10^6)

theorem InitialTable.shells (h : InitialTable) : WalkShells := by
  have ha : 0 ≤ alpha := by norm_num [alpha]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [(prefix_exact 6 0).2,← ENNReal.ofReal_pow ha,← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h.singleton
  · intro x hx hs
    rw [zero_exact,← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal (h.smallZero x hx hs)
  · intro l x hx hs
    rw [(prefix_exact l.val x).2,← ENNReal.ofReal_pow ha,← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h.smallOne l x hx hs)
  · intro x hx
    obtain ⟨a,b,ha',hc,h₈,h₆⟩ := h.farZero
    exact (exterior (by decide : 0 ≤ 1) ha' h₈ h₆ 0 x hx).trans (ENNReal.ofReal_le_ofReal hc)
  · intro l x hx
    obtain ⟨a,b,ha',hc,h₈,h₆⟩ := h.farOne
    exact (exterior (by decide : 1 ≤ 1) ha' h₈ h₆ l.val x hx).trans (ENNReal.ofReal_le_ofReal hc)

end C710.Continuation
