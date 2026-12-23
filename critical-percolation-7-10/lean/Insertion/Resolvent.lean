module

public import Insertion.DirectedWalk
public import C710.Proofs.ReturnSeries

@[expose] public section


/-! N04, lines 547–551. The entrywise resolvent below the critical weight. -/
noncomputable section
namespace C710.Directed

open Orbit Numeric Finset NoSquare ReturnCertificate Filter Topology
open scoped ENNReal

variable {t : ℝ}

/-- The two scalar factors after normalization by the diagonal. -/
def ratio (t : ℝ) := 20*t/(1+19*t^2)
def scale (t : ℝ) := (1-t^2)/(1+19*t^2)

theorem small (ht : 0 ≤ t) (hq : t < q) :
    0 ≤ ratio t ∧ ratio t < 1 ∧ 0 ≤ scale t := by
  unfold q v at hq
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 < 1-19*t := by linarith
  unfold ratio scale
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_,
    div_nonneg ?_ (by positivity)⟩
  · nlinarith [mul_pos h₁ h₂]
  nlinarith [mul_pos h₁ (show 0 < 1+t by linarith)]

theorem size_full (x : Point) : (near ∅ x).card = 20 := by
  rw [full,card_image_of_injective _ (add_left_injective x),card_steps]

theorem avg (f : Point → ℝ) (x y : Point) :
    Lace.average nnSteps f (y-x) =
      (20:ℝ)⁻¹ * ∑ z ∈ near ∅ x, f (y-z) := by
  rw [Lace.average_sum nn.finite,full,sum_image (add_left_injective x).injOn,
    show degree nnSteps = 20 by rw [nnSteps,degree_eq_count,radius_one_count]]
  simp only [Nat.cast_ofNat,sub_sub,add_comm x]
  rfl

theorem full_equation (ht : 0 ≤ t) (hq : t < q) (x y : Point) :
    (1+19*t^2) * B ∅ t x y - t * ∑ z ∈ near ∅ x, B ∅ t z y =
      (1-t^2)*(if x = y then 1 else 0) := by
  have h := local_equation ht hq ∅ x y
  rw [size_full] at h
  norm_num at h ⊢
  exact sub_eq_of_eq_add h

def partialGreen (t : ℝ) (n : ℕ) (x : Point) :=
  ∑ i ∈ range n, ratio t ^ i * coeff 0 i x

theorem partial_step (t : ℝ) (n : ℕ) (x y : Point) :
    partialGreen t (n+1) (y-x) = (if x = y then 1 else 0) +
      ratio t * ((20:ℝ)⁻¹ * ∑ z ∈ near ∅ x, partialGreen t n (y-z)) := by
  unfold partialGreen
  rw [sum_range_succ',sum_comm,add_comm]
  simp only [pow_zero,one_mul,Triangle.delta,sub_eq_zero,eq_comm (a := y) (b := x)]
  congr 1
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [advance (by decide : 0 ≤ 4),avg,← mul_sum,pow_succ]
  ring

theorem B_bound (ht : 0 ≤ t) (hq : t < q) (x y : Point) :
    |B ∅ t x y| ≤ ∑' n : ℕ, 20*(19*t)^n := by
  have h : 0 ≤ B ∅ t x y := tsum_nonneg fun _ => by unfold count; positivity
  rw [abs_of_nonneg h]
  exact (summable ht hq ∅ none x y).tsum_le_tsum (fun n => major ht ∅ n none x y) (geom ht hq)

/-- N04, lines 547–551. The residual after n ordinary steps decays
uniformly in both vertices. -/
theorem remainder (ht : 0 ≤ t) (hq : t < q) (n : ℕ) (x y : Point) :
    |B ∅ t x y - scale t * partialGreen t n (y-x)| ≤
      ratio t ^ n * ∑' j : ℕ, 20*(19*t)^j := by
  induction n generalizing x with
  | zero => simpa [partialGreen] using B_bound ht hq x y
  | succ n ih =>
    let e (z : Point) := B ∅ t z y - scale t * partialGreen t n (y-z)
    have he : B ∅ t x y - scale t * partialGreen t (n+1) (y-x) =
        ratio t * (20:ℝ)⁻¹ * ∑ z ∈ near ∅ x, e z := by
      rw [partial_step]
      simp only [e,sum_sub_distrib,← mul_sum,ratio,scale]
      field_simp
      linear_combination (1+19*t^2) * full_equation ht hq x y
    rw [he,abs_mul,abs_of_nonneg (mul_nonneg (small ht hq).1 (by norm_num))]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
      (mul_nonneg (small ht hq).1 (by norm_num))).trans
    apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun z _ => ih z))
      (mul_nonneg (small ht hq).1 (by norm_num))).trans
    rw [nsmul_eq_mul,size_full,pow_succ]
    push_cast
    exact le_of_eq (by ring)

/-- N04, lines 547–550. The inverse is the ordinary Neumann series
divided by 1+19t². Both kernels are indexed by actual lattice sites. -/
theorem resolvent (ht : 0 ≤ t) (hq : t < q) (x y : Point) :
    mass ∅ t x y = ENNReal.ofReal (scale t) *
      ∑' n : ℕ, ENNReal.ofReal (ratio t)^n * convPow Triangle.J n (y-x) := by
  obtain ⟨h0,h1,h2⟩ := small ht hq
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const
    (∑' j : ℕ, 20*(19*t)^j)
  rw [zero_mul] at hl
  have hb : Tendsto (fun n => scale t * partialGreen t n (y-x)) atTop (𝓝 (B ∅ t x y)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) ?_ hl)
    intro n
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact remainder ht hq n x y
  rw [mass_eq ht hq,← ENNReal.tsum_mul_left]
  apply tendsto_nhds_unique (ENNReal.tendsto_ofReal hb)
  refine (ENNReal.tendsto_nat_tsum _).congr fun n => ?_
  rw [ENNReal.ofReal_mul h2,partialGreen,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (pow_nonneg h0 _) (green_pos (by decide : 0 ≤ 4) i _)),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_mul (pow_nonneg h0 _),ENNReal.ofReal_pow h0,coeff_zero,
    (Walk.power_representation nn i).coeff]

open StartingPoint

theorem series_limit {r : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hr : Tendsto r (𝓝[<] q) (𝓝 a)) (hu : ∀ᶠ t in 𝓝[<] q, r t ≤ a)
    (w : ℕ → ℝ≥0∞) :
    Tendsto (fun t => ∑' n, ENNReal.ofReal (r t)^n * w n) (𝓝[<] q)
      (𝓝 (∑' n, ENNReal.ofReal a^n * w n)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    obtain ⟨m,hm⟩ := ((ENNReal.tendsto_nat_tsum _).eventually (lt_mem_nhds hb)).exists
    have hh : Tendsto (fun t => ∑ n ∈ range m, ENNReal.ofReal (r t)^n * w n)
        (𝓝[<] q) (𝓝 (∑ n ∈ range m, ENNReal.ofReal a^n * w n)) :=
      tendsto_finsetSum _ fun _ _ => ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal hr))
        (Or.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ha).ne'))
    filter_upwards [hh.eventually (lt_mem_nhds hm)] with t h
    exact lt_of_lt_of_le h (ENNReal.sum_le_tsum _)
  intro b hb
  filter_upwards [hu] with t ht
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n =>
    mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ht) n) _) hb

theorem qpos : 0 < q := by norm_num [q,v]

theorem left : ∀ᶠ t in 𝓝[<] q, 0 ≤ t ∧ t < q := by
  filter_upwards [(lt_mem_nhds qpos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hq
  exact ⟨ht.le,hq⟩

/-- Lines 551 and 640. Increasing limits include the punctured walks. -/
theorem at_q (D : Cuts) (x y : Point) :
    Tendsto (fun t => mass D t x y) (𝓝[<] q) (𝓝 (mass D q x y)) :=
  series_limit (r := id) qpos (tendsto_id.mono_left nhdsWithin_le_nhds)
    (left.mono fun _ h => h.2.le) (fun n => (routes D n none x y).card)

/-- N04, line 551. Entrywise convergence from below to (1−q)G. -/
theorem endpoint_limit (x y : Point) :
    Tendsto (fun t => mass ∅ t x y) (𝓝[<] q)
      (𝓝 (ENNReal.ofReal alpha * walkGreen (y-x))) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] q) (𝓝 q) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hd : 1+19*q^2 ≠ 0 := by positivity
  have hr : Tendsto ratio (𝓝[<] q) (𝓝 (ratio q)) :=
    (ht.const_mul _).div (((ht.pow 2).const_mul _).const_add _) hd
  have hs : Tendsto scale (𝓝[<] q) (𝓝 (scale q)) :=
    ((ht.pow 2).const_sub _).div (((ht.pow 2).const_mul _).const_add _) hd
  rw [show ratio q = 1 by norm_num [ratio,q,v]] at hr
  rw [show scale q = alpha by norm_num [scale,q,v,alpha]] at hs
  have hu := series_limit zero_lt_one hr
    (left.mono fun _ h => (small h.1 h.2).2.1.le)
    (fun n => convPow Triangle.J n (y-x))
  simp only [ENNReal.ofReal_one,one_pow,one_mul] at hu
  apply Tendsto.congr' _ (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hs)
    (Or.inl (ENNReal.ofReal_pos.mpr (show 0 < alpha by norm_num [alpha])).ne') hu
    (Or.inr ENNReal.ofReal_ne_top))
  exact left.mono fun _ h => (resolvent h.1 h.2 x y).symm

theorem endpoint (x y : Point) :
    mass ∅ q x y = ENNReal.ofReal alpha * walkGreen (y-x) :=
  tendsto_nhds_unique (at_q ∅ x y) (endpoint_limit x y)

end C710.Directed
