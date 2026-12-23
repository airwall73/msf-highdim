module

public import C710.Proofs.FirstGreen

@[expose] public section


/-! The scalar estimate for the two parity channels of the deleted walk. -/
noncomputable section
namespace C710.Punctured

open Orbit Numeric ReturnCertificate

def gap (x : ℝ) := 1 + alpha*(2*x-1)/20

def positiveTerm (x y z : ℝ) := alpha^3*(2*z-y)/gap x^2

def correction (x y : ℝ) := alpha^4*(2*y-x)^2/(20*gap x^3)

def oddTerm (x y : ℝ) := alpha*y + alpha*x^2/18

/-- R16, lines 640–644. Half the difference of the two corrected entries.
The odd channel has h = α. The even channel has c = 1/20. -/
def value (x y z : ℝ) := (positiveTerm x y z - correction x y - oddTerm x y)/2

def channel (c f g h : ℝ) := h/(1+c*f)^2 - c*g^2/(1+c*f)^3

theorem parity_value (x y z : ℝ) :
    value x y z =
      (channel (q/(1+q)) (alpha*(2*x-1)) (alpha^2*(2*y-x)) (alpha^3*(2*z-y)) -
       channel (-q/(1-q)) alpha (alpha^2*x) (alpha^3*y))/2 := by
  unfold value correction
  rw [← div_div]
  norm_num [channel,positiveTerm,oddTerm,gap,q,v,alpha]
  ring

/-- R18, lines 617–622 and 644. Monotone interval evaluation at
the certified bounds. Keep the correction with its negative sign. -/
theorem scalar {x y z : ℝ} (hx : 105946/100000 < x) (hx' : x < 105959/100000)
    (hy : 120560/100000 < y) (hz : z < 150818/100000) : value x y z < 62166/10^6 := by
  have ha : 0 < alpha := by norm_num [alpha]
  have hlo : gap (105946/100000) ≤ gap x := by unfold gap alpha; linarith
  have hhi : gap x ≤ gap (105959/100000) := by unfold gap alpha; linarith
  have hg : 0 < gap (105946/100000) := by norm_num [gap,alpha]
  have hg' := hg.trans_le hlo
  have hp : positiveTerm x y z ≤ positiveTerm (105946/100000) (120560/100000)
      (150818/100000) := by
    unfold positiveTerm
    exact div_le_div₀ (by norm_num [alpha])
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      (pow_le_pow_left₀ hg.le hlo _)
  have hc : correction (105959/100000) (120560/100000) ≤ correction x y := by
    unfold correction
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity)) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg'.le hhi _) (by norm_num))
  have ho : oddTerm (105946/100000) (120560/100000) ≤ oddTerm x y := by
    unfold oddTerm
    gcongr
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub (sub_le_sub hp hc) ho)
    (show 0 ≤ (2:ℝ) by norm_num))
  norm_num [positiveTerm,oddTerm,correction,gap,alpha]

abbrev entry := value (coeff 1 0 0) (coeff 2 0 0) (coeff 3 0 0)

/-- R18, line 619. The expression for the punctured walk cube is below 0.062166. -/
theorem entry_lt : entry < 62166/10^6 := by
  have hh := adjacent_bound
  rw [adjacent_eq] at hh
  exact scalar first_bound.1 first_bound.2 (by linarith [negativeThird_bound]) third_bound

/-- R18, lines 617–622. Including the loss from the deleted squares
leaves the corrected expression strictly below 0.063. -/
theorem corrected_lt : decorationLoss^3 * entry < 63/1000 := by
  have ha : 0 ≤ decorationLoss := by
    norm_num [decorationLoss,lossRatio_endpoints,lossRatio_others]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left entry_lt.le (pow_nonneg ha 3))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha decorationLoss_lt.le 3) (by norm_num))
  norm_num

end C710.Punctured
