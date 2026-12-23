module

public import Insertion.Angular

@[expose] public section


/-! S12 and S14, lines 450–456, 491–506. Exact parity costs from HKS
(5.29)–(5.34), (5.97)–(5.101). The initial estimates (5.114)–(5.118)
also fit the same upper bounds. We sum the order estimates directly.
The term in V₀ uses the modified neighbour bound of lines 477–486. -/

noncomputable section
namespace C710.HKS.Cost

def k : ℝ := 101/100
def l : ℝ := 109/100
def g : ℝ := 27/10
def e₁ : ℝ := 1476/10^6
def e₂ : ℝ := 2037/10^6
def e₃ : ℝ := 3885/10^6
def η : ℝ := 1203/10^6
def v₀ : ℝ := k^2*l*(1850/10^6) + 5*k^2*l*g*e₃
def v₁ : ℝ := k + 5*k^2*η + 5*k^3*l*e₁ + 6*k^3*l^2*e₂ + 20*k^2*l*g*e₃
def v₂ : ℝ := k^2*η + k^3*l*e₁ + 2*k^3*l^2*e₂ + 10*k^2*l*g*e₃
def v₃ : ℝ := 5*k^5*l^7*g*(1+3*e₁+2*e₂+e₃)*e₃^2
def B : ℝ := k^2*l^2*e₂
def T : ℝ := k^2*l^3*e₃
def r : ℝ := k*η + k^2*l*e₁ + B
def C : ℝ := 1+B/2+T
def ρ : ℝ := T*(2*r+T)+(r+T)*C

def first : ℝ := (1+2*(B+r)+3/4*B*(B+2*r)+3*T*r)*v₀+(8+6*B+9*T)*T*v₂
def X : ℝ := r^2*v₀+r*T*(v₂+v₁)+T^2*v₁
def Y : ℝ := r*T*v₀+v₃
def A : ℝ := ρ*(2*r*v₀+T*v₂+T*v₁)*C
def D : ℝ := ρ*(v₂+v₁)*C^2
def H : ℝ := 2*ρ^2*(r*v₀+T*v₂)*C
def I : ℝ := ρ^2*(2*v₂+v₁)*C^2
def J : ℝ := ρ*(2*X+Y)*C^2

/-- In each tail m = n+1. Factor off the common power ρ^(2n). -/
def evenCost (n : ℕ) : ℝ :=
  (4*(n:ℝ)+5)*(A+(n+1:ℝ)*D+((2*(n:ℝ)+1)*X+n*Y)*C^2)*(ρ^2)^n

def oddCost (n : ℕ) : ℝ :=
  (4*(n:ℝ)+7)*(H+I+n*(ρ^2*(v₂+v₁)*C^2)+(n+1:ℝ)*J)*(ρ^2)^n

set_option maxHeartbeats 1500000 in
theorem substitution :
    ρ^2 ≤ 1/6000 ∧ B/2 ≤ 1235/10^6 ∧ C^2*r*ρ ≤ 58/10^6 ∧ C^2*r ≤ 5394/10^6 ∧
    v₀/2 ≤ 30187/10^6 ∧ first ≤ 66473/10^6 ∧
    5*(A+D+X*C^2) ≤ 75820/10^6 ∧ 5*(D+(2*X+Y)*C^2) ≤ 2*(75820/10^6) ∧
    7*(H+I+J) ≤ 1256/10^6 ∧ 7*(ρ^2*(v₂+v₁)*C^2+J) ≤ 2*(1256/10^6) := by
  norm_num [first,A,D,H,I,J,X,Y,v₀,v₁,v₂,v₃,ρ,C,T,B,r,e₁,e₂,e₃,η,k,l,g]

theorem linear_price (n : ℕ) : 2*(n:ℝ)+1 ≤ (3:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ,Nat.cast_succ]; linarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem tail (n : ℕ) {a b c m : ℝ} (hm : 4 ≤ m) (hc : 0 ≤ c)
    (ha : m*a ≤ c) (hb : m*b ≤ 2*c) :
    (4*(n:ℝ)+m)*(a+n*b)*(ρ^2)^n ≤ c*(1/500)^n := by
  have hp := linear_price n
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hu : m*(a+n*b) ≤ 3^n*c := by
    linarith [mul_le_mul_of_nonneg_left hb hn,mul_le_mul_of_nonneg_right hp hc]
  have hv : 4*(n:ℝ)+m ≤ 3^n*m := by
    linarith [mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ m),
      mul_le_mul_of_nonneg_left hm hn]
  have hx : (4*(n:ℝ)+m)*(a+n*b) ≤ c*9^n := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < m)
    rw [show (9:ℝ)^n = 3^n*3^n by rw [← mul_pow]; norm_num]
    linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*(n:ℝ)+m),
      mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (3:ℝ)^n*c)]
  refine (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (ρ^2)^n)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [substitution.1] : 9*ρ^2 ≤ 1/500) _) hc

theorem tail_prices (n : ℕ) :
    C^2*r*ρ*(ρ^2)^n ≤ 58/10^6*(1/500)^n ∧ C^2*r*(ρ^2)^n ≤ 5394/10^6*(1/500)^n ∧
    evenCost n ≤ 75820/10^6*(1/500)^n ∧ oddCost n ≤ 1256/10^6*(1/500)^n := by
  obtain ⟨hp,_,he,ho,_,_,ha,hb,hc,hd⟩ := substitution
  have ht := pow_le_pow_left₀ (sq_nonneg ρ) (show ρ^2 ≤ 1/500 by linarith) n
  refine ⟨mul_le_mul he ht (by positivity) (by norm_num),
    mul_le_mul ho ht (by positivity) (by norm_num),?_,?_⟩
  · convert tail n (by norm_num) (by norm_num) ha hb using 1
    unfold evenCost
    ring
  · convert tail n (by norm_num) (by norm_num) hc hd using 1
    unfold oddCost
    ring

end C710.HKS.Cost
