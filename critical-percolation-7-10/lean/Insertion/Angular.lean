module

public import Insertion.SpreadTests
public import C710.Proofs.Wrap

@[expose] public section


/-! S12 and S14, revised lines 441–450 and 491–511. Derive the
second difference directly from the joint cosine budget for the
ordinary lace kernel. No value on the singular set is used. -/

noncomputable section
namespace C710.HKS.Angular
open Filter Topology Finset Spectral Lace Symbol Criterion Bootstrap

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {f : Site d → ℝ}
  {k l : Frequency d}

def L (S : Set (Site d)) (f : Site d → ℝ) (k : Frequency d) : ℝ :=
  stepSymbol S k * (1+(fourier f k).re)

def loss (f : Site d → ℝ) (k : Frequency d) : ℝ :=
  (fourier f 0).re - (fourier f k).re

theorem loss_sum (hf : Summable f) (k : Frequency d) :
    HasSum (fun x => f x * (1-Real.cos (phase k x))) (loss f k) := by
  refine ((cosine_sum hf 0).sub (cosine_sum hf k)).congr_fun fun x => ?_
  simp [phase,mul_sub]

theorem symbol (h : Admissible S) (hf : Summable f) (k : Frequency d) :
    (fourier (average S (numerator f)) k).re = L S f k := by
  have he : fourier (average S (numerator f)) k =
      fourier (stepKernel S) k * fourier (numerator f) k :=
    (average_eq h.finite (numerator_sum hf) k).tsum_eq
  rw [he,← Walk.real_step h,numerator_eq hf]
  simp [L]

theorem majorize (h : Admissible S) (f : Site d → ℝ) (x : Site d) :
    |average S (numerator f) x| ≤ average S (numerator (fun u => |f u|)) x := by
  rw [average_sum h.finite,average_sum h.finite,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (degree S:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun y _ => ?_
  unfold numerator
  apply (abs_add_le ..).trans
  exact add_le_add (le_of_eq (abs_of_nonneg (by split <;> norm_num))) le_rfl

theorem allowance (h : Admissible S) (hne : S.Nonempty) (hpc : 0 < zc S)
    (hf : CosineMass S f) (hk : k ∈ torusBox d) :
    loss (average S (numerator (fun x => |f x|))) k ≤ 1181/1000 * (1-stepSymbol S k) := by
  have hu : stepSymbol S 0 = 1 := by
    simpa only [← Walk.real_step h,Complex.ofReal_eq_one] using step_zero h.finite hpc
  have ha : 0 ≤ loss (fun x => |f x|) k := by
    rw [← (loss_sum hf.sum.abs k).tsum_eq]
    exact tsum_nonneg fun x => mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _))
  have hb := (mul_le_of_le_one_left ha (abs_le.mp (step_abs_le h.finite hne k)).2)
  have hc : loss (fun x => |f x|) k ≤ (181/1000 - ∑' x, |f x|)*(1-stepSymbol S k) :=
    (loss_sum hf.sum.abs k).tsum_eq.symm.le.trans (hf.loss hk)
  rw [loss,symbol h hf.sum.abs,symbol h hf.sum.abs,L,L,hu,fourier_zero,Complex.ofReal_re]
  unfold loss at hb hc
  rw [fourier_zero,Complex.ofReal_re] at hb hc
  linarith

theorem trig (a b t : ℝ) :
    |t| * |Real.sin a * Real.sin b| ≤ t^2*(1-Real.cos a) + (1-Real.cos b) := by
  rw [abs_mul]
  have hs (r : ℝ) : |Real.sin r|^2 ≤ 2*(1-Real.cos r) := by
    rw [sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq r,sq_nonneg (1-Real.cos r)]
  have ht := mul_le_mul_of_nonneg_left (hs a) (sq_nonneg t)
  have he := sq_nonneg (|t| * |Real.sin a| - |Real.sin b|)
  rw [sub_sq,mul_pow,sq_abs] at he
  linarith [hs b]

theorem dominated {ι : Type} {u v : ι → ℝ} {a b : ℝ}
    (hu : HasSum u a) (hv : HasSum v b) (h : ∀ x, |u x| ≤ v x) : |a| ≤ b := by
  rw [abs_le]
  exact ⟨hasSum_le (fun x => (abs_le.mp (h x)).1) hv.neg hu,
    hasSum_le (fun x => (abs_le.mp (h x)).2) hu hv⟩

theorem second (h : Admissible S) (hne : S.Nonempty) (hpc : 0 < zc S)
    (hf : CosineMass S f) (l : Frequency d) (hk : k ∈ torusBox d) :
    |(L S f (l+k) + L S f (l-k))/2-L S f l| ≤ 1181/1000*(1-stepSymbol S k) := by
  have hu (r) := cosine_sum (average_summable h.finite (numerator_sum hf.sum)) r
  simp only [symbol h hf.sum] at hu
  have hv := loss_sum (average_summable h.finite (numerator_sum hf.sum.abs)) k
  refine (dominated ((((hu (l+k)).add (hu (l-k))).div_const 2).sub (hu l)) hv ?_).trans
    (allowance h hne hpc hf hk)
  intro x
  rw [show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
    show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib],
    Real.cos_add,Real.cos_sub]
  generalize he : average S (numerator f) x = w
  rw [show (w * (Real.cos (phase l x)*Real.cos (phase k x) -
          Real.sin (phase l x)*Real.sin (phase k x)) + w *
          (Real.cos (phase l x)*Real.cos (phase k x) +
          Real.sin (phase l x)*Real.sin (phase k x))) / 2 - w*Real.cos (phase l x) =
        -(w*Real.cos (phase l x))*(1-Real.cos (phase k x)) by ring,
    abs_mul,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),← he]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.abs_cos_le_one _)).trans (majorize h f x)) (sub_nonneg.mpr (Real.cos_le_one _))

theorem slope (h : Admissible S) (hne : S.Nonempty) (hpc : 0 < zc S)
    (hf : CosineMass S f) (hr : regular S k l) :
    ((L S f (l+k)-L S f (l-k))/2)^2 ≤
      4*(1181/1000)^2*(1-stepSymbol S l)*(1-stepSymbol S k) := by
  let M := (1181:ℝ)/1000*(1-stepSymbol S l)
  let A := (L S f (l+k)-L S f (l-k))/2
  have hm : 0 < M := mul_pos (by norm_num) hr.2.2.2.1
  have hu (r) := cosine_sum (average_summable h.finite (numerator_sum hf.sum)) r
  simp only [symbol h hf.sum] at hu
  have hv := loss_sum (average_summable h.finite (numerator_sum hf.sum.abs))
  have ht (t : ℝ) : t*A ≤ t^2*M + 1181/1000*(1-stepSymbol S k) := by
    refine (le_abs_self _).trans ((dominated
      ((((hu (l+k)).sub (hu (l-k))).div_const 2).mul_left t)
      (((hv l).mul_left (t^2)).add (hv k)) ?_).trans
        (add_le_add (mul_le_mul_of_nonneg_left (allowance h hne hpc hf hr.2.1) (sq_nonneg _))
          (allowance h hne hpc hf hr.1)))
    intro x
    rw [show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
      show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib],
      Real.cos_add,Real.cos_sub]
    have hc := mul_le_mul (majorize h f x) (trig (phase l x) (phase k x) t)
      (by positivity) ((abs_nonneg _).trans (majorize h f x))
    convert hc using 1
    · rw [show ∀ a b c : ℝ, t*((a*(b-c)-a*(b+c))/2) = -(a*(t*c)) by intros; ring,
        abs_neg,abs_mul,abs_mul]
    · ring
  have hs := ht (A/(2*M))
  field_simp at hs
  change A^2 ≤ _
  dsimp [M] at hs
  linarith

open Deconvolution.Wrap (shift representative offset)

theorem periodic (f : Site d → ℝ) (k : Frequency d) (x : Site d) :
    fourier f (k+shift x) = fourier f k := by
  refine tsum_congr fun y => ?_
  congr 1
  rw [character,character,Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ i, x i * y i,?_⟩
  simp only [Pi.add_apply,shift,add_mul,Finset.sum_add_distrib,Complex.ofReal_add]
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [mul_add]
  simp only [Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem profile_global (h : ∀ k ∈ torusBox d, profile S p k ≤ 109/100)
    (k : Frequency d) : profile S p k ≤ 109/100 := by
  have he := h _ (representative k)
  have hp (u : Site d → ℝ) : fourier u (k-shift (offset k)) = fourier u k :=
    (periodic u (k-shift (offset k)) (offset k)).symm.trans (by rw [sub_add_cancel])
  simpa only [profile,stepSymbol,hp] using he

def Q (S : Set (Site d)) (p : unitInterval) (k : Frequency d) := 1+product S p k

def Eqn (S : Set (Site d)) (p : unitInterval) (f : Site d → ℝ) : Prop :=
  ∀ k, fourier (tau S p) k * fourier (denominator S (z S p) f) k = fourier (numerator f) k

theorem numerator_low (hf : CosineMass S f) (k : Frequency d) :
    819/1000 ≤ 1+(fourier f k).re := by
  have ha : |(fourier f k).re| ≤ 181/1000 := by
    apply le_trans _ hf.mass
    refine dominated (cosine_sum hf.sum k) hf.sum.abs.hasSum fun x => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith [(abs_le.mp ha).1]

theorem ratio (h : Admissible S) (hf : Summable f) (he : Eqn S p f)
    (k : Frequency d) :
    (fourier (tau S p) k).re * (1-z S p*L S f k) = 1+(fourier f k).re := by
  have hi := he k
  rw [denominator_eq h.finite hf,← Walk.real_step h,numerator_eq hf,← Inversion.real_tau h] at hi
  have hh := congrArg Complex.re hi
  simpa [Complex.mul_re,L] using hh

theorem quotient (h : Admissible S) (hf : Summable f) (he : Eqn S p f)
    (k : Frequency d) : Q S p k * (1-z S p*L S f k) = 1 := by
  have heq := ratio h hf he k
  unfold L at heq
  unfold Q product L
  linear_combination z S p * stepSymbol S k * heq

theorem scale {z j N T : ℝ} (hz : 1 ≤ z) (hZ : z ≤ 101/100)
    (hj : |j| ≤ 1) (hn : 819/1000 ≤ N)
    (ht : 0 < 1-z*(j*N)) (hu : (1-j)*T ≤ 109/100)
    (he : (1+z*j*T)*(1-z*(j*N)) = 1) :
    (1+z*j*T)*(1-j) ≤ 111/100 := by
  rcases le_total 0 j with ha|ha
  · have h₀ : 0 ≤ z := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg h₀ ha)
    linarith [mul_le_mul_of_nonneg_right hZ ha,(abs_le.mp hj).2]
  apply le_of_mul_le_mul_right _ ht
  have hl : 819/1000 ≤ z*N := by nlinarith
  linarith [(abs_le.mp hj).1,mul_le_mul_of_nonneg_left hl (neg_nonneg.mpr ha),
    congrArg (fun x => x*(1-j)) he]

theorem q_bounds (h : Admissible S) (hne : S.Nonempty)
    (hs : Summable (tau S p)) (hz : 1 ≤ z S p) (hZ : z S p ≤ 101/100)
    (hp : ∀ k ∈ torusBox d, profile S p k ≤ 109/100)
    (hf : CosineMass S f) (he : Eqn S p f)
    (k : Frequency d) (hk : 0 < 1-stepSymbol S k) :
    0 ≤ Q S p k ∧ Q S p k ≤ 111/100*green S k := by
  have hN := numerator_low hf k
  have ht : 0 < 1-z S p*L S f k := by
    by_contra! hn
    have hu := mul_nonpos_of_nonneg_of_nonpos (positive_fourier h hs k) hn
    linarith [ratio h hf.sum he k]
  have heq := quotient h hf.sum he k
  refine ⟨nonneg_of_mul_nonneg_left (by rw [heq]; norm_num) ht,?_⟩
  rw [green,← div_eq_mul_inv,le_div_iff₀ hk]
  exact scale hz hZ (step_abs_le h.finite hne k) hN ht
    (profile_global hp k) heq

theorem difference {u v w a b c : ℝ} (hu : u*(1-a) = 1)
    (hv : v*(1-b) = 1) (hw : w*(1-c) = 1) :
    (u+v)/2-w = (u+v)/2*w*((a+b)/2-c) + u*v*w*((a-b)/2)^2 := by
  have ha : u-w = u*w*(a-c) := by linear_combination w*hu-u*hw
  have hb : v-w = v*w*(b-c) := by linear_combination w*hv-v*hw
  have hc : u-v = u*v*(a-b) := by linear_combination v*hu-u*hv
  linear_combination ha/2+hb/2+w*(a-b)/4*hc

theorem upper {u v w r s h k a b c : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 111/100*r) (hv : 0 ≤ v ∧ v ≤ 111/100*s)
    (hw : 0 ≤ w ∧ w ≤ 111/100*h⁻¹)
    (hh : 0 < h) (hk : 0 < k)
    (he : (u+v)/2-w = (u+v)/2*w*((a+b)/2-c) + u*v*w*((a-b)/2)^2)
    (ha : |(a+b)/2-c| ≤ 6/5*k) (hb : ((a-b)/2)^2 ≤ 4*(6/5)^2*h*k) :
    |(u+v)/2-w| ≤ 239/100*(k*((r+s)/2*h⁻¹ + 4*r*s)) := by
  have hr : 0 ≤ r := by linarith [hu.1,hu.2]
  have hs : 0 ≤ s := by linarith [hv.1,hv.2]
  have h1 := mul_le_mul (mul_le_mul
    (div_le_div_of_nonneg_right (add_le_add hu.2 hv.2) (by norm_num : (0:ℝ) ≤ 2))
    hw.2 hw.1 (by positivity)) ha (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (mul_le_mul (mul_le_mul hu.2 hv.2 hv.1 (by positivity))
    hw.2 hw.1 (by positivity)) hb (sq_nonneg _) (by positivity)
  have hp : 0 ≤ (u+v)/2*w := mul_nonneg (by linarith [hu.1,hv.1]) hw.1
  have hq := mul_nonneg (mul_nonneg (mul_nonneg hu.1 hv.1) hw.1) (sq_nonneg ((a-b)/2))
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
  apply (add_le_add h1 h2).trans
  field_simp
  linarith [mul_nonneg (mul_nonneg hr hs) hh.le]

/-- The joint 0.181 estimate improves the centered difference on the
regular set. The first two bootstrap bounds suffice at their outer values. -/
theorem test_le (h : Admissible S) (hne : S.Nonempty)
    (hs : Summable (tau S p)) (hz : 1 ≤ z S p) (hZ : z S p ≤ 101/100)
    (hpc : z S p < zc S)
    (hp : ∀ k ∈ torusBox d, profile S p k ≤ 109/100)
    (hf : CosineMass S f) (he : Eqn S p f)
    (hr : regular S k l) : |delta S p k l| ≤ 239/100 * comparison S k l := by
  have hz' : 0 < z S p := zero_lt_one.trans_le hz
  have hpc' := hz'.trans hpc
  have hh := hr.2.2.2.1
  have hk := hr.2.2.1
  have ha := second h hne hpc' hf l hr.1
  have hb := slope h hne hpc' hf hr
  have q := q_bounds h hne hs hz hZ hp hf he
  have eq := quotient h hf.sum he
  rw [show delta S p k l = (Q S p (l+k)+Q S p (l-k))/2-Q S p l by unfold Q delta; ring]
  refine upper (q _ hr.2.2.2.2.1) (q _ hr.2.2.2.2.2) (q _ hh) hh hk
    (difference (eq _) (eq _) (eq _)) ?_ ?_
  · rw [show ∀ a b c : ℝ, (z S p*a+z S p*b)/2-z S p*c = z S p*((a+b)/2-c) by intros; ring,
      abs_mul,abs_of_pos hz']
    apply (mul_le_mul hZ ha (abs_nonneg _) (by norm_num)).trans
    linarith
  · rw [show ∀ a b : ℝ, (z S p*a-z S p*b)/2 = z S p*((a-b)/2) by intros; ring,mul_pow]
    apply (mul_le_mul (pow_le_pow_left₀ hz'.le hZ 2) hb (sq_nonneg _) (by positivity)).trans
    linarith [mul_pos hh hk]

end C710.HKS.Angular

namespace C710.HKS
open Filter Topology Finset Lace Criterion Bootstrap Numeric Spectral CubeStep
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- S12, lines 491–501. Only the first two estimates need an independent
diagram calculation. The third will follow from S14. -/
def Low (S : Set (Site d)) (p : unitInterval) : Prop :=
  z S p ≤ 1006/1000 ∧ ∀ k ∈ torusBox d, profile S p k ≤ 1074/1000

structure LowTests (S : Set (Site d)) : Prop where
  initial : Common S → ∀ p, z S p = 1 → z S p < zc S →
    neighbourCost S p ≤ ENNReal.ofReal (1850/10^6) → Low S p
  improvement : Common S → ∀ p, 1 ≤ z S p → z S p < zc S → Inside S p →
    MarkedBounds S p →
    neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6)) → Low S p

/-- S14, lines 495–506. Test the actual subcritical expansion, with the
joint budget also at initialization. No Fourier conclusion is assumed. -/
def Joint (S : Set (Site d)) : Prop :=
  ∀ p, 1 ≤ z S p → z S p < zc S → (z S p = 1 ∨ Inside S p) →
  ∀ a R, Expansion S p a R → a 0 0 = 0 →
    ∃ A : ℝ, A ≤ 181/1000 ∧
      (∀ s : Finset (Site d), ∑ x ∈ s, |kernel a x| ≤ A) ∧
      ∀ k ∈ torusBox d, ∀ s : Finset (Site d),
        ∑ x ∈ s, |kernel a x| * (1-Real.cos (Symbol.phase k x)) ≤
          (181/1000-A) * (1-stepSymbol S k)

theorem Joint.mass (h : Joint S) : MassTests S :=
  fun p hp hc hi => h p hp hc (.inr hi)

theorem Low.full (h : Admissible S) (hd : 7 ≤ d)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S)
    (finite : Exhaustion.FiniteBCH h.finite) (hc : Common S)
    (hp : 1 ≤ z S p) (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p)
    (hj : Joint S) (hl : Low S p) : Pointwise S p := by
  have hn := steps_exist (by omega : 0 < d) h
  have hs := lit.decay p hpc
  have hz := hl.1.trans (by norm_num : (1006:ℝ)/1000 ≤ 101/100)
  have h2 (k) (hk : k ∈ torusBox d) : profile S p k ≤ 109/100 :=
    (hl.2 k hk).trans (by norm_num)
  have hu' : Inversion.FourierCeiling S p (109/100) := by
    intro k hk hk0
    refine ⟨positive_fourier h hs k,?_⟩
    rw [← div_eq_mul_inv,le_div_iff₀ (Symbol.gap_pos h.finite hu hk hk0),mul_comm]
    exact h2 k hk
  have hm : (800:ℝ) ≤ degree S := by
    have ht := (div_le_iff₀ (Symbol.card_pos h.finite hn)).mp hc.step
    linarith
  have row : spreadRow 800 1476 2037 3885 (1/40) := by
    norm_num [spreadRow,spreadMajorant]
  have comp := Inversion.comparison hd h hu hs hu'
  have hv := Spread.v_le h.finite hn hz comp
  have ht := Spread.t_le comp.first
  obtain ⟨hb,hρ⟩ := spread_blockBound row hm (by norm_num) hc.e1 hc.e2 hc.e3 hv ht
  have htop := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top (by norm_num)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)⟩) ht
  obtain ⟨a,R,he,h0⟩ := Exhaustion.expansion h hn hs finite
  obtain ⟨hsum,heq⟩ := multiplier h hn hs (lit.bk p).double htop hb hρ he h0
  obtain ⟨A,hA,hmass,hk⟩ := hj p hp hpc hi a R he h0
  have ha : (∑' x, |kernel a x|) ≤ A := le_of_tendsto hsum.abs.hasSum (Eventually.of_forall hmass)
  have hf : CosineMass S (kernel a) := by
    refine ⟨hsum,ha.trans hA,fun k hm s => (hk k hm s).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left ha _)
      (sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hn k)).2)
  exact ⟨hl.1,hl.2,fun _ _ => Angular.test_le h hn hs hp hz hpc h2 hf
    (fun k => (mul_comm _ _).trans (heq k))⟩

theorem diagrams_of_low (h : Admissible S) (hd : 7 ≤ d)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S)
    (finite : Exhaustion.FiniteBCH h.finite) (ht : LowTests S) (hj : Joint S) :
    DiagramTests S := by
  refine ⟨fun hc p hz hp hn => ?_,fun hc p hz hp hi hb hn => ?_⟩
  · exact Low.full h hd hu lit finite hc hz.ge hp (.inl hz) hj
      (ht.initial hc p hz hp hn)
  · exact Low.full h hd hu lit finite hc hz hp (.inr hi) hj
      (ht.improvement hc p hz hp hi hb hn)

/-- The only spread-out bounds here are g₁ and g₂ of S12, and the joint
budget of S14. LEXP, BK and finite BCH are the same literature inputs
as for the spatial criterion. -/
theorem all_low
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (hw : Comparison.WalkEstimates)
    (ht : Main.AllSpread LowTests) (hj : Main.AllSpread Joint) :
    Main.AllSpread Tests ∧ Main.AllSpread LaceEstimate := by
  have hd : Main.AllSpread DiagramTests := by
    obtain ⟨t7,t8,t9,tc⟩ := ht
    obtain ⟨j7,j8,j9,jc⟩ := hj
    have one (d : ℕ) (S : Set (Site d)) (hd : 7 ≤ d) (h : Admissible S)
        (hu : ∀ i, Pi.single i 1 ∈ S) :=
      diagrams_of_low h hd hu (lit d S hd h) (finite d S hd h)
    have ball (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R) :
        LowTests (ballSteps d R) → Joint (ballSteps d R) → DiagramTests (ballSteps d R) := by
      refine one _ _ hd (Geometry.ball_admissible _ _ hr) ?_
      intro i
      simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)
    refine ⟨ball 7 4 (by decide) (by decide) t7 j7, ball 8 3 (by decide) (by decide) t8 j8,
      ball 9 3 (by decide) (by decide) t9 j9,fun d hd => ?_⟩
    refine one d _ hd (Geometry.cube_admissible d) ?_ (tc d hd) (jc d hd)
    intro i
    refine ⟨?_,fun j => ?_⟩
    · exact fun he => by simpa using congrFun he i
    · by_cases hj : j = i <;> simp [hj]
  have h₁ := all_tests lit hw hd
  obtain ⟨j7,j8,j9,jc⟩ := hj
  exact ⟨h₁,all_lace lit finite hw h₁
    ⟨j7.mass,j8.mass,j9.mass,fun d hd => (jc d hd).mass⟩⟩

end C710.HKS
