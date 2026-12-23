module

public import C710.Proofs.EndpointSequence

@[expose] public section


/-! Passage to the punctured quotient jets and their pointwise majorant. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}

theorem Point.converges (hp : Point N F i L k (W k) P V)
    (h : Sequence N F i b L W) (j : ℕ) (hj : j ≤ d-2) :
    Tendsto (fun n => approx N F i (L n) j k) atTop (𝓝 (limit N F i L j k)) ∧
    P j = Jet.convolution (fun l => limit N F i L l k) V j := by
  have hz : V 0 ≠ 0 := by
    rw [hp.flow 0 (by omega),raw_zero]
    intro he
    have hh := h.gap k hp.box
    rw [he,Complex.zero_re] at hh
    exact (mul_pos (mul_pos two_pos h.positive) (pow_pos hp.pos 2)).not_ge hh
  refine jet_limit (P := fun n l => poly N i l (L n) k) (V := fun n l => poly F i l (L n) k)
    (Q := fun n l => approx N F i (L n) l k) hp.pn hp.vf hz ?_ j hj
  intro l _
  filter_upwards [h.growth.eventually (eventually_gt_atTop (2 / frequencyNorm k))] with n hn
  exact equation (h.ge n) (h.cut n) hp.box ((div_lt_iff₀ hp.pos).mp hn) i l

theorem Point.zero (hp : Point N F i L k (W k) P V) (h : Sequence N F i b L W) :
    limit N F i L 0 k = ratio N F k := by
  have he := (hp.converges h 0 (Nat.zero_le _)).2
  rw [hp.nlow 0 (by omega),raw_zero,split] at he
  simp [prior,hp.flow 0 (by omega),raw_zero] at he
  have hz : fourier F k ≠ 0 := by
    intro hz
    have hh := h.gap k hp.box
    rw [hz,Complex.zero_re] at hh
    exact (mul_pos (mul_pos two_pos h.positive) (pow_pos hp.pos 2)).not_ge hh
  exact (eq_div_iff hz).mpr he.symm

/-- D12, lines 397–401. Each finite quotient jet is bounded by
C(1 + r^d W) after the r^(j+2) normalization. -/
theorem uniform (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W)
    (hj : j ≤ d-2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k P V, Point N F i L k (W k) P V → ∀ n,
      frequencyNorm k ^ (j+2) * ‖approx N F i (L n) j k‖ ≤ C * (1+frequencyNorm k^d * W k) := by
  obtain ⟨C,hC,hq⟩ := quotient_bound hd h.mn (low_derivatives h.mf h.even) ht.positive j
  refine ⟨C,hC,?_⟩
  intro k P V hp n
  have hr := hp.pos
  have hw := (hp.control n).one
  rcases le_or_gt (1/L n) (frequencyNorm k) with hk|hk
  · obtain ⟨l,o,ho,hs,hu⟩ := hq _ (ht.ge n) (ht.cut n) i k hp.box hk
    apply hu.trans
    apply mul_le_mul_of_nonneg_left _ hC
    cases l with
    | zero =>
      simp only [Finset.univ_eq_empty,Finset.prod_empty]
      exact le_add_of_nonneg_right (by positivity)
    | succ l =>
      have he := high_product hd (Nat.succ_pos l) (order_lower hd) (order_eq hd).le
        hr (ht.ge n) hk (hp.control n) ho (hs.trans (by simpa using hj))
      have hx : (⌈order d⌉₊:ℝ) = order d := by rw [ceiling]; rfl
      rw [hx,sub_self,Real.rpow_zero,one_mul,ceiling,Nat.sub_add_cancel (by omega)] at he
      exact he.trans (le_add_of_nonneg_left zero_le_one)
  · rw [approx,inside_zero (ht.ge n) (ht.cut n) _ i hp.box hk,norm_zero,mul_zero]
    positivity

end C710.Deconvolution.Endpt
