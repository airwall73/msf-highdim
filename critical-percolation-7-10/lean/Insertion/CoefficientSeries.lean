module

public import Insertion.SignedRows
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


/-! M20–M24A, revised lines 1577–1592. Scalar evaluation of the two
NoBLE geometric sums and the parity split. These formulas still require
the positive diagram majorants and their displacement budgets. -/

noncomputable section
namespace C710.NoBLE

structure Data where
  Q : ℝ
  a : ℝ
  p : ℝ
  X : ℝ
  I : ℝ
  X' : ℝ
  Ie : ℝ
  I₀ : ℝ

namespace Data
variable (d : Data)
def u := 1-d.a
def v := 1-d.a^2
def r := d.p/d.a
def E := d.Ie+d.a*d.I₀
def q := d.Q*d.p*d.I/d.u

def phiTerm (m : ℕ) :=
  d.Q*d.a*d.r/d.u*d.X'*d.I*d.q^(m+1) +
    d.Q*d.a/d.v*(1+d.r*d.X)*d.E*((m:ℝ)+2)*d.q^(m+1)

def fTerm (m : ℕ) :=
  d.Q*d.a*d.r/d.u*d.X'*d.q^(m+2) +
    d.Q^2*d.a*d.p/(d.u*d.v)*(1+d.r*d.X)*
      (d.E*((m:ℝ)+1)+(d.E+d.I))*d.q^(m+1)

def phiCost :=
  d.Q*d.a*d.r/d.u*d.X'*d.I*(d.q/(1-d.q)) +
    d.Q*d.a/d.v*(1+d.r*d.X)*d.E*(d.q/(1-d.q)^2+d.q/(1-d.q))

def fCost :=
  d.Q*d.a*d.r/d.u*d.X'*(d.q^2/(1-d.q)) +
    d.Q^2*d.a*d.p/(d.u*d.v)*(1+d.r*d.X)*
      (d.E*(d.q/(1-d.q)^2)+(d.E+d.I)*(d.q/(1-d.q)))

theorem series (h : 0 ≤ d.q) (hu : d.q < 1) :
    HasSum (fun m : ℕ => d.q^(m+1)) (d.q/(1-d.q)) ∧
    HasSum (fun m : ℕ => ((m:ℝ)+1)*d.q^(m+1)) (d.q/(1-d.q)^2) := by
  constructor
  · simpa only [pow_succ,div_eq_mul_inv,mul_comm] using
      (hasSum_geometric_of_lt_one h hu).mul_left d.q
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖d.q‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg h])).mul_right d.q
  simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at hg
  convert hg using 1
  · funext m; ring
  · norm_num; ring

/-- Φ starts at order m+1, with m+2 ordinary blocks. -/
theorem phi_sum (h : 0 ≤ d.q) (hu : d.q < 1) : HasSum d.phiTerm d.phiCost := by
  obtain ⟨g,w⟩ := d.series h hu
  refine ((g.mul_left (d.Q*d.a*d.r/d.u*d.X'*d.I)).add
    ((w.add g).mul_left (d.Q*d.a/d.v*(1+d.r*d.X)*d.E))).congr_fun fun m => ?_
  unfold phiTerm
  ring

/-- F starts at order m+2. The final shift contributes the additional I. -/
theorem f_sum (h : 0 ≤ d.q) (hu : d.q < 1) : HasSum d.fTerm d.fCost := by
  obtain ⟨g,w⟩ := d.series h hu
  have g' : HasSum (fun m : ℕ => d.q^(m+2)) (d.q^2/(1-d.q)) := by
    convert g.mul_right d.q using 1
    · funext m; ring
    · ring
  refine ((g'.mul_left (d.Q*d.a*d.r/d.u*d.X')).add
    (((w.mul_left d.E).add (g.mul_left (d.E+d.I))).mul_left
      (d.Q^2*d.a*d.p/(d.u*d.v)*(1+d.r*d.X)))).congr_fun fun m => ?_
  unfold fTerm
  ring

end Data

structure Costs where
  X : ℝ
  X' : ℝ
  I : ℝ
  Ie : ℝ
  I₀ : ℝ

/-- The first and last shifts have negative signs. The middle shifts
have positive signs. The lower bound therefore requires both parities. -/
def outer (a : ℝ) (x i : Costs) :=
  x.X'*(1+a^2)*i.I + x.X*(i.Ie+i.I+a^2*i.I₀)
def middle (a : ℝ) (x i : Costs) :=
  2*a*x.X'*i.I + a*x.X*(i.Ie+i.I₀+i.I)

theorem negative_cost (a : ℝ) (x i j : Costs) :
    outer a x i + middle a x j =
      x.X'*((1+a^2)*i.I+2*a*j.I) +
      x.X*(i.Ie+i.I+a^2*i.I₀+a*(j.Ie+j.I₀+j.I)) := by
  unfold outer middle
  ring

theorem absolute_cost (a : ℝ) (x y : Costs) :
    (outer a x x + middle a x x) + (outer a x y + middle a x y) +
    (outer a y x + middle a y x) + (outer a y y + middle a y y) =
      (1+a)^2*(x.X'+y.X')*(x.I+y.I) +
      (1+a)*(x.X+y.X)*(x.Ie+y.Ie+a*(x.I₀+y.I₀)+(x.I+y.I)) := by
  unfold outer middle
  ring

open Finset Numeric Orbit Symbol Lace Criterion

/-- M21, line 1577. A uniform independent final direction adds one
to the squared displacement. Pair the two signs on each axis. -/
theorem final_shift (y : Point) :
    (∑ b : Axis × Bool, euclidean (y-Returns.step b)^2) / 20 = euclidean y^2+1 := by
  have he (i : Axis) :
      euclidean (y-Returns.step (i,true))^2 + euclidean (y-Returns.step (i,false))^2 =
        2*(euclidean y^2+1) := by
    have h₁ : (∑ j : Axis, if j = i then (1:ℝ) else 0) = 1 := by simp
    rw [euclidean,Real.sq_sqrt (by positivity),euclidean,Real.sq_sqrt (by positivity),
      euclidean,Real.sq_sqrt (by positivity)]
    conv_rhs => rw [← h₁]
    rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j; simp [Returns.step]; ring
    simp [Returns.step,h]
    ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- M21 and M24A. The mixed term vanishes for any block with zero
first moment. The other displacement can be held fixed. -/
theorem centered_block {f : Point → ℝ} {A B : ℝ} (y : Point)
    (ha : HasSum f A) (hb : HasSum (fun x => f x * euclidean x^2) B)
    (hc : ∀ i, HasSum (fun x => f x * (x i:ℝ)) 0) :
    HasSum (fun x => f x * euclidean (x-y)^2) (B+A*euclidean y^2) := by
  have hz : HasSum (fun x => f x * ∑ i, (x i:ℝ)*(y i:ℝ)) 0 := by
    have hs := hasSum_sum (s := univ) (fun i _ => (hc i).mul_right (y i:ℝ))
    simpa only [zero_mul,sum_const_zero,mul_sum,mul_assoc] using hs
  have hd (x : Point) : euclidean (x-y)^2 =
      euclidean x^2+euclidean y^2-2*∑ i, (x i:ℝ)*(y i:ℝ) := by
    rw [euclidean,Real.sq_sqrt (by positivity),euclidean,Real.sq_sqrt (by positivity),
      euclidean,Real.sq_sqrt (by positivity)]
    rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply,Int.cast_sub]
    ring
  have hh := (hb.add (ha.mul_right (euclidean y^2))).sub (hz.mul_left 2)
  rw [mul_zero,sub_zero] at hh
  refine hh.congr_fun fun x => ?_
  rw [hd]
  ring

/-- The step loss is the mean of the ten coordinate losses. -/
theorem step_loss (k : Frequency 10) :
    (∑ i, (1-Real.cos (k i))) = 10*(1-stepSymbol nnSteps k) := by
  have he : nn.finite.toFinset = (univ : Finset (Fin 10 × Bool)).image Returns.step := by
    ext x
    rw [nn.finite.mem_toFinset,nnSteps,← Returns.step_image]
    simp
  have hi : Function.Injective (Returns.step (d := 10)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hh
    have h := congrFun hh i
    by_cases hij : i = j
    · subst j
      cases a <;> cases b <;> simp_all [Returns.step]
    · cases a <;> simp [Returns.step,hij] at h
  have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
  rw [step_eq nn.finite,he,sum_image hi.injOn,Fintype.sum_prod_type,hd]
  have hm (i : Fin 10) : phase k (Pi.single i (-1)) = -k i := by
    simp [phase,Pi.single_apply]
  simp only [Fintype.sum_bool,Returns.step,ite_true,Bool.false_eq_true,ite_false,
    phase_unit,hm,Real.cos_neg,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem sine (n : ℕ) (t : ℝ) :
    |Real.sin (t*n)| ≤ (n:ℝ) * |Real.sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,Real.sin_add,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

theorem coordinate (z : ℤ) (t : ℝ) :
    1-Real.cos (t*z) ≤ (z:ℝ)^2*(1-Real.cos t) := by
  have aux (n : ℕ) : 1-Real.cos (t*n) ≤ (n:ℝ)^2*(1-Real.cos t) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (sine n (t/2)) 2
    rw [sq_abs,mul_pow,sq_abs] at hh
    have hs (s : ℝ) : 1-Real.cos (2*s) = 2*Real.sin s ^ 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq s]
    have h₁ := hs (t/2*n)
    have h₂ := hs (t/2)
    rw [show (2:ℝ)*(t/2*n) = t*n by ring] at h₁
    rw [show 2*(t/2) = t by ring] at h₂
    rw [h₁,h₂]
    linarith
  cases z with
  | ofNat n => simpa using aux n
  | negSucc n =>
    rw [Int.negSucc_eq,Int.cast_neg,mul_neg,Real.cos_neg,neg_sq]
    simpa using aux (n+1)

/-- A majorant on the negative part of the remainder. The moment
allowance is stated per axis, so the sum over axes costs S. -/
structure Negative (f : Point → ℝ) (S : ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  sum : Summable f
  flip : ∀ (i : Axis) x, f (signedPerm (Equiv.refl _) (fun j => decide (j=i)) x) = f x
  moment : ∀ i, Summable (fun x => f x * (x i:ℝ)^2)
  budget : ∀ i, (∑' x, f x * (x i:ℝ)^2) ≤ S/10

variable {f : Point → ℝ} {S : ℝ}

/-- Lines 1577–1592. The isotropic negative majorant needs just its
absolute second moment. In particular no higher moment is required. -/
theorem Negative.of_trace (hf : ∀ x, 0 ≤ f x) (hs : Summable f) (he : Isotropic f)
    (hm : Summable (fun x => f x * euclidean x^2))
    (hb : (∑' x, f x * euclidean x^2) ≤ S) : Negative f S := by
  have h₁ (i : Axis) : Summable (fun x => f x * (x i:ℝ)^2) := by
    refine hm.of_nonneg_of_le (fun x => mul_nonneg (hf _) (sq_nonneg _)) (fun x => ?_)
    rw [euclidean,Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => (x j:ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) (hf x)
  refine ⟨hf,hs,fun i => he _ _,h₁,fun i => ?_⟩
  have ht : HasSum (fun x => f x * euclidean x^2) (∑ j, Criterion.entry f j j) := by
    refine (hasSum_sum (s := univ) (f := fun j x => f x * (x j:ℝ)^2)
      (a := fun j => Criterion.entry f j j) (fun j _ => ?_)).congr_fun fun x => ?_
    · simpa only [Criterion.entry,pow_two] using (h₁ j).hasSum
    · rw [euclidean,Real.sq_sqrt (by positivity),mul_sum]
  rw [ht.tsum_eq] at hb
  simp only [fun j => same_diagonal he j i,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hb
  simp only [pow_two]
  change Criterion.entry f i i ≤ S/10
  linarith

def part (k : Wave) (s : Finset Axis) (x : Point) := ∑ i ∈ s, k i * (x i:ℝ)
def price (f : Point → ℝ) (k : Wave) (s : Finset Axis) :=
  ∑' x, f x * (1-Real.cos (part k s x))

theorem Negative.finite (hf : Negative f S) (k : Wave) (s : Finset Axis) :
    Summable (fun x => f x*(1-Real.cos (part k s x))) := by
  refine (hf.sum.mul_right 2).of_nonneg_of_le
    (fun x => mul_nonneg (hf.pos _) (sub_nonneg.mpr (Real.cos_le_one _))) ?_
  intro x
  exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (part k s x)]) (hf.pos _)

theorem Negative.bound (hf : Negative f S) (k : Wave) (s : Finset Axis) :
    price f k s ≤ ∑ i ∈ s, S/10 * (1-Real.cos (k i)) := by
  induction s using Finset.induction_on with
  | empty => simp [price,part]
  | @insert i s hi ih =>
    let e := (move (Equiv.refl _) (fun j => decide (j=i))).toEquiv
    let g := fun x => f x * (1-Real.cos (part k (insert i s) x))
    have he (x : Point) : part k (insert i s) (e x) =
        -(k i*(x i:ℝ)) + part k s x := by
      rw [part,sum_insert hi]
      have hh (j : Axis) (hj : j ∈ s) : (e x) j = x j := by
        have hji : j ≠ i := by rintro rfl; contradiction
        change signedPerm (Equiv.refl _) (fun j => decide (j=i)) x j = _
        simp [signedPerm,hji]
      have h₁ : (e x) i = -x i := by
        change signedPerm (Equiv.refl _) (fun j => decide (j=i)) x i = _
        simp [signedPerm]
      rw [h₁,Int.cast_neg,mul_neg]
      congr 1
      exact sum_congr rfl fun j hj => by rw [hh j hj]
    have hd : Summable g := hf.finite k _
    have ha : HasSum (fun x => (g x + g (e x))/2) (price f k (insert i s)) := by
      have hc := (hd.hasSum.add (e.hasSum_iff.mpr hd.hasSum)).div_const 2
      simpa only [price,show ((∑' x, g x)+(∑' x, g x))/2 = ∑' x, g x by ring] using! hc
    rw [sum_insert hi,add_comm]
    have hm := ((hf.moment i).mul_right (1-Real.cos (k i))).hasSum
    have hp := ((hf.finite k s).hasSum.add hm)
    apply le_trans _ (add_le_add ih (mul_le_mul_of_nonneg_right (hf.budget i)
      (sub_nonneg.mpr (Real.cos_le_one (k i)))))
    rw [← tsum_mul_right]
    refine hasSum_le (fun x => ?_) ha hp
    have h0 : f (e x) = f x := hf.flip i x
    have h1 : part k (insert i s) x = k i*(x i:ℝ) + part k s x := sum_insert hi
    dsimp only [g]
    rw [h0,he,h1,Real.cos_add,Real.cos_add,Real.cos_neg,Real.sin_neg]
    have hl := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (k i * (x i:ℝ))))
      (sub_nonneg.mpr (Real.cos_le_one (part k s x)))
    linarith [mul_le_mul_of_nonneg_left (coordinate (x i) (k i)) (hf.pos x),
      mul_nonneg (hf.pos x) hl]

/-- M25, lines 1586–1592. The sign of a spatial displacement is
controlled before the nonnegative cosine loss is summed. -/
theorem Negative.increment (hf : Negative f S) {R : Point → ℝ}
    (hr : Summable R) (hm : ∀ x, -f x ≤ R x) (k : Wave) :
    -S*(1-stepSymbol nnSteps k) ≤ (fourier R 0).re - (fourier R k).re := by
  have h : HasSum (fun x => R x * (1-Real.cos (phase k x)))
      ((fourier R 0).re-(fourier R k).re) := by
    refine ((cosine_sum hr 0).sub (cosine_sum hr k)).congr_fun fun x => ?_
    simp [phase,mul_sub]
  have hu : price f k univ ≤ S*(1-stepSymbol nnSteps k) := by
    apply (hf.bound k univ).trans
    rw [← mul_sum,step_loss]
    exact le_of_eq (by ring)
  rw [neg_mul]
  refine (neg_le_neg hu).trans (hasSum_le (fun x => ?_) (hf.finite k univ).hasSum.neg h)
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (sub_nonneg.mpr (Real.cos_le_one _))

open Continuation

/-- N29–N30 and M25, lines 749–755 and 1577–1592. A uniform bound on
the negative spatial cost suffices for the signed spectral estimate. -/
theorem signed_of_cost {p : unitInterval} {N H R : Point → ℝ} {C a b M : ℝ}
    (he : ∀ x, H (-x) = H x)
    (hid : ∀ k, fourier (tau nnSteps p) k * fourier H k = fourier N k)
    (hn : ∀ k ∈ torusBox 10, 0 < (fourier N k).re ∧ |(fourier N k).re| ≤ M)
    (hpos : 0 < b-S) (hle : b ≤ a)
    (hsplit : ∀ k ∈ torusBox 10,
      1-(fourier H k).re = C+a*stepSymbol nnSteps k+(fourier R k).re)
    (hf : Negative f S) (hr : Summable R) (hm : ∀ x, -f x ≤ R x) :
    Signed p N H (b-S) M :=
  ⟨he,hid,hn,hpos,C,a,b,-S,fun k => (fourier R k).re,sub_eq_add_neg _ _,hle,
    hsplit,fun k _ => hf.increment hr hm k⟩

end C710.NoBLE
