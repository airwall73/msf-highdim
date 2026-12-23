module

public import Insertion.OrderLimit

@[expose] public section


/-! N29–N30, INIT and P04. Sufficient spatial tests for the
NoBLE spectral data, lines 576, 749–755, 784–795 and 1577–1592.
The two order families are for Φ and 1−F, including their atoms. -/
noncomputable section
namespace C710.NoBLE

open Orbit Criterion Lace Spectral Continuation Finset Symbol

variable {u v : Orders} {B a S c e : ℝ} {p : unitInterval}

def atom (c : ℝ) (x : Point) := if x = 0 then c else 0

theorem numerator_bound {N : Point → ℝ} (hs : Summable N) (hc : e < c)
    (hb : ∀ t : Finset Point, ∑ x ∈ t, |N x-atom c x| ≤ e) (k : Frequency 10) :
    0 < (fourier N k).re ∧ |(fourier N k).re| ≤ c+e := by
  have ha : Summable (atom c) := (hasSum_ite_eq (0 : Point) c).summable
  have hat : fourier (atom c) k = (c:ℂ) := by simp [fourier,atom,apply_ite Complex.ofReal,ite_mul,character]
  have hh := difference hs ha k
  rw [hat] at hh
  have he := (Complex.abs_re_le_norm _).trans
    (hh.trans ((hs.sub ha).abs.tsum_le_of_sum_le hb))
  rw [Complex.sub_re,Complex.ofReal_re] at he
  have hp : 0 < (fourier N k).re := by linarith [(abs_le.mp he).1]
  exact ⟨hp,by rw [abs_of_pos hp]; linarith [(abs_le.mp he).2]⟩

theorem remainder {H : Point → ℝ} (hs : Summable H) (a : ℝ) :
    let R := fun x => -(H x + a * stepKernel nnSteps x)
    Summable R ∧ ∀ k, 1-(fourier H k).re =
      1+a*stepSymbol nnSteps k+(fourier R k).re := by
  have hj : Summable (stepKernel nnSteps) := by
    apply summable_of_ne_finset_zero (s := nn.finite.toFinset)
    intro y hy
    exact Set.indicator_of_notMem (fun h => hy (nn.finite.mem_toFinset.mpr h)) _
  refine ⟨(hs.add (hj.mul_left a)).neg,fun k => ?_⟩
  have he : fourier (fun x => -(H x + a * stepKernel nnSteps x)) k =
      -(fourier H k + (a:ℂ)*fourier (stepKernel nnSteps) k) := by
    apply HasSum.tsum_eq
    refine ((summable_series hs k).hasSum.add
      ((summable_series hj k).hasSum.mul_left (a:ℂ))).neg.congr_fun fun x => ?_
    simp [add_mul,mul_assoc]
  rw [he,← Walk.real_step nn k]
  simp
  ring

/-- Positive estimates still required from the NoBLE diagrams.
The trace is charged only to the negative part of the F remainder.
The majorant may also pay for the constant at the origin at zero
trace cost. See lines 1577–1592. -/
structure Prices (p : unitInterval) (u v : Orders) (B a S c e : ℝ) : Prop where
  phi : Absolute u B
  den : Absolute v B
  residual : Residual p u v
  room : e < c
  radius : ∀ t : Finset Point, ∑ x ∈ t, |total u x-atom c x| ≤ e
  gap : 0 < a-S
  negative : ∃ (f : Point → ℝ) (A : ℝ), Isotropic f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x, total v x + a * stepKernel nnSteps x ≤ f x) ∧
    (∀ t : Finset Point, ∑ x ∈ t, f x ≤ A) ∧
    ∀ t : Finset Point, ∑ x ∈ t, f x * euclidean x^2 ≤ S

theorem Prices.signed (h : Prices p u v B a S c e) :
    Signed p (total u) (total v) (a-S) (c+e) := by
  have hn := numerator_bound h.phi.sum.prod_symm.prod h.room h.radius
  obtain ⟨f,A,he,hp,hf,hm,ht⟩ := h.negative
  have hs := summable_of_sum_le hp hm
  have hw := summable_of_sum_le (fun x => mul_nonneg (hp x) (sq_nonneg (euclidean x))) ht
  have hc := Negative.of_trace hp hs he hw (hw.tsum_le_of_sum_le ht)
  obtain ⟨hr,hd⟩ := remainder h.den.sum.prod_symm.prod a
  exact signed_of_cost h.den.control.even (h.residual.limit h.phi h.den)
    (fun k _ => hn k) h.gap le_rfl (fun k _ => hd k) hc hr (fun x => neg_le_neg (hf x))

/-- INIT, lines 576, 784 and 1577–1592. -/
def StartPrices : Prop :=
  ∃ u v B a S c e, Prices StartingPoint.start u v B a S c e ∧ c+e < 1126388/10^6*(alpha*(a-S))

/-- P04 and P11–P15, lines 749–755, 769–795 and 1577–1592. -/
def RowPrices : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    ∃ u v a S c e, Prices p u v B a S c e ∧
      969/1000 < ∑' x, total u x ∧ 890/1000 ≤ a-S ∧ c+e ≤ inner j*(alpha*(a-S))

theorem StartPrices.spectrum (h : StartPrices) : InitialSpectrum := by
  obtain ⟨u,v,B,a,S,c,e,h,hc⟩ := h
  exact ⟨_,_,_,_,h.signed,(div_lt_iff₀ (mul_pos (by norm_num [alpha]) h.gap)).mpr hc⟩

theorem RowPrices.spectral (h : RowPrices) : SpectralRows := by
  obtain ⟨B,hB,hr⟩ := h
  refine ⟨B,hB,fun j hj p hp hseg => ?_⟩
  obtain ⟨u,v,a,S,c,e,h,h0,hd,hc⟩ := hr j hj p hp hseg
  exact ⟨_,_,_,_,h.phi.control,h.den.control,h.signed,by rwa [fourier_zero,Complex.ofReal_re],
    hd,(div_le_iff₀ (mul_pos (by norm_num [alpha]) h.gap)).mpr hc⟩

theorem RowPrices.coefficients (h : RowPrices) : Coefficients := h.spectral.coefficients

end C710.NoBLE
