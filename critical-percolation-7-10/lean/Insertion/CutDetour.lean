module

public import Insertion.CutSeed

@[expose] public section


/-! M13–M14, line 1556. Control the deleted-edge connection by two
applications of the integrated pivotal estimate (655–660) and the
open triangle bound (830–842). All uses of BK are on connections. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Detour
open Triangle C710.Diagrams ReturnCertificate
open scoped ENNReal

theorem transport (hl : StartingPoint.start ≤ p) (bk : Tails.ConnectionBK nnSteps p) :
    convPow (positiveTau nnSteps p) 2 ≤ convPow (positiveTau nnSteps StartingPoint.start) 2 +
      (fun x => amount StartingPoint.start p * conv J (cube p) x) +
      (fun x => amount StartingPoint.start p * conv J (cube p) x) := by
  let f := positiveTau nnSteps p
  let g := positiveTau nnSteps StartingPoint.start
  let h := fun x => amount StartingPoint.start p * conv J (convPow f 2) x
  have hm : g ≤ f := C710.Diagrams.tau_mono hl
  have h₁ (F : PositiveKernel 10) : conv f F ≤ conv g F + conv h F := by
    rw [conv_comm f,conv_comm g,conv_comm h,← Spread.conv_add]
    exact conv_mono le_rfl (pivotal bk StartingPoint.start)
  have h₂ : conv h f = fun x => amount StartingPoint.start p * conv J (cube p) x := by
    unfold h
    rw [conv_scale,conv_assoc]
    rfl
  rw [Spread.pow_two,Spread.pow_two,← h₂]
  apply (h₁ f).trans
  apply add_le_add _ le_rfl
  rw [conv_comm g f]
  exact (h₁ g).trans (add_le_add le_rfl (conv_mono le_rfl hm))

theorem growth_bound (hl : StartingPoint.start ≤ p) (hp : p < pc nnSteps)
    (hu : (p:ℝ) ≤ pTwo + width/20) (hf : F2 p ≤ 5/4)
    (bk : Tails.ConnectionBK nnSteps p) (x : Point) :
    amount StartingPoint.start p * conv J (cube p) x ≤ ENNReal.ofReal (24/10000) := by
  have hc : Inversion.FourierCeiling nnSteps p Triangle.A := by
    intro k hk hn
    refine ⟨Lace.positive_fourier nn (Bootstrap.nn_sum hp) k,?_⟩
    rw [← div_eq_mul_inv,Triangle.A,mul_comm (5/4) alpha]
    exact Symbol.fourier_of_F2 hf hk hn
  have ht := (Triangle.subcritical Squares.spatial_start bk hl hp hu hc x).2
  have ha : amount StartingPoint.start p ≤ ENNReal.ofReal width :=
    ENNReal.ofReal_le_ofReal (show 20*((p:ℝ)-pTwo) ≤ width by linarith)
  apply le_trans (mul_le_mul' ha ht)
  rw [← ENNReal.ofReal_mul (by norm_num [width])]
  apply ENNReal.ofReal_le_ofReal
  unfold Triangle.base growth Triangle.A alpha width
  linarith only [adjacent_bound,ReturnCertificate.return_integral]

theorem rate (hl : StartingPoint.start ≤ p) (hp : p < pc nnSteps)
    (hu : (p:ℝ) ≤ pTwo + width/20) (hf : F2 p ≤ 5/4)
    (bk : Tails.ConnectionBK nnSteps p) :
    conv J (convPow (positiveTau nnSteps p) 2) axis0 ≤ ENNReal.ofReal (827/10000) := by
  have hr : conv J (fun x => amount StartingPoint.start p * conv J (cube p) x) axis0 ≤
      ENNReal.ofReal (24/10000) := by
    apply (conv_mono (le_refl J) (show (fun x => amount StartingPoint.start p *
      conv J (cube p) x) ≤ fun _ => ENNReal.ofReal (24/10000) from growth_bound hl hp hu hf bk)
      axis0).trans_eq
    rw [conv,ENNReal.tsum_mul_right,Walk.step_mass nn.finite ⟨_,unit_mem 0⟩,one_mul]
  apply (conv_mono (le_refl J) (transport hl bk) axis0).trans
  rw [Spread.conv_add,Spread.conv_add,Pi.add_apply,Pi.add_apply]
  apply (add_le_add (add_le_add start_pair hr) hr).trans_eq
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem rise (hl : StartingPoint.start ≤ p) (hp : p < pc nnSteps)
    (hu : (p:ℝ) ≤ pTwo + width/20) (hf : F2 p ≤ 5/4)
    (bk : Tails.ConnectionBK nnSteps p) :
    tau nnSteps p axis0 ≤ 56409867/10^9 + 20*((p:ℝ)-pTwo)*(827/10000) := by
  have ht := pivotal bk StartingPoint.start axis0
  rw [Pi.add_apply] at ht
  have he := ht.trans (add_le_add (ENNReal.ofReal_le_ofReal start_tau)
    (mul_le_mul_right (rate hl hp hu hf bk) _))
  have hm : 0 ≤ 20*((p:ℝ)-pTwo) := mul_nonneg (by norm_num) (sub_nonneg.mpr hl)
  unfold amount at he
  rw [show (StartingPoint.start:ℝ) = pTwo by rfl,← ENNReal.ofReal_mul hm,← ENNReal.ofReal_add (by norm_num) (by positivity)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

theorem of_tau (hp : p < pc nnSteps) (hl : 0 < (p:ℝ)) (u : ℝ)
    (h : tau nnSteps p axis0 ≤ (p:ℝ) + (1-p)*u) : u0 p ≤ u := by
  have h₁ : 0 < 1-(p:ℝ) := sub_pos.mpr (lt_of_lt_of_le hp (pc nnSteps).property.2)
  have he := (mu_atom hp).symm.trans (mu_formula p)
  have ht := mul_left_cancel₀ hl.ne' he
  rw [eq_div_iff h₁.ne'] at ht
  apply le_of_mul_le_mul_left _ h₁
  linarith only [ht,h]

theorem initial : u0 StartingPoint.start ≤ Gate.detourPrice 0 := by
  apply of_tau NoSquare.start_below start_window.range.lo
  exact start_tau.trans (by norm_num [StartingPoint.start,pTwo,Gate.detourPrice])

open Continuation

set_option maxHeartbeats 1200000 in
theorem on_row {i : Fin 5} (h : OnRow i p) (s : Segment i p) (bk : Tails.ConnectionBK nnSteps p) :
    u0 p ≤ Gate.detourPrice i.succ := by
  have hl : StartingPoint.start ≤ p := by
    apply le_trans _ h.1
    change pTwo ≤ (left i:ℝ)
    fin_cases i <;> norm_num [left,Numeric.endpoint,pTwo,width]
  have hu : (p:ℝ) ≤ pTwo + width/20 := by
    apply h.2.1.trans
    fin_cases i <;> norm_num [right,Numeric.endpoint,pTwo,width]
  have hf : F2 p ≤ 5/4 := by
    apply (s p ⟨h.1,le_rfl⟩).1.trans
    fin_cases i <;> norm_num [Continuation.outer]
  apply of_tau h.2.2 (row_window h s).range.lo
  apply (rise hl h.2.2 hu hf bk).trans
  have hi := h.2.1
  fin_cases i <;> norm_num [Gate.detourPrice,right,Numeric.endpoint,pTwo,width] at hi ⊢ <;>
    linarith only [hi]

end Detour

end C710.NoBLE.Directed.Spatial.Cut
