module

public import C710.Proofs.ReturnSound

@[expose] public section


/-! Q07, lines 1611–1638. A length price, in units of one sixth.
The order-one case uses the exact marked bridge for early lengths.
In the tail dropping the prefix restriction is sufficient. -/
namespace C710.Shell
open ReturnCertificate

structure Cubic where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def flat (m k : ℕ) : Cubic :=
  match m with
  | 0 => ⟨6*k^2,0,0,0⟩
  | 1 => ⟨2*k^2,1+2*k^2,1,0⟩
  | 2 => ⟨6,6,0,0⟩
  | 3 => ⟨6,9,3,0⟩
  | _ => ⟨6,11,6,1⟩

def Cubic.val (w : Cubic) (n : ℕ) := w.a + w.b*n + w.c*n^2 + w.d*n^3

def top (m k n : ℕ) := (flat m k).val n

def divisor (m n : ℕ) := if m = 1 ∧ 2 ≤ n then n*(n-1) else 1

def charge (m k l n : ℕ) : ℕ :=
  if m = 1 then
    if 2 ≤ n then
      let t := n-l
      (t+1)*t*(n*(n-1)+2*l*n+2*(t-1)*k^2)
    else if l = 0 then top 1 k n else 0
  else top m k n

noncomputable def fee (N m k l n : ℕ) : ℝ :=
  if n < N then (charge m k l n : ℝ) / divisor m n else top m k n

theorem fee_pos (N m k l n : ℕ) : 0 ≤ fee N m k l n := by
  unfold fee; split <;> positivity

theorem divisor_pos (m n : ℕ) : 0 < divisor m n := by
  unfold divisor; split
  · exact Nat.mul_pos (by omega) (by omega)
  norm_num

/-- Coefficients of 10 D (n+1) times the polynomial price for n=N+t. -/
def target (N D : ℤ) (w : Cubic) : Poly :=
  let a := (w.a:ℤ)+w.b*N+w.c*N^2+w.d*N^3
  let b := (w.b:ℤ)+2*w.c*N+3*w.d*N^2
  let c := (w.c:ℤ)+3*w.d*N
  Poly.scale (10*D) ⟨(N+1)*a,a+(N+1)*b,b+(N+1)*c,c+(N+1)*w.d,w.d,0⟩

set_option maxHeartbeats 600000 in
theorem eval_target (N D : ℤ) (w : Cubic) (t : ℝ) :
    (target N D w).atReal t = 10*D*(N+1+t)*
      (w.a+w.b*(N+t)+w.c*(N+t)^2+w.d*(N+t)^3) := by
  unfold target
  rw [Poly.eval_scale]
  unfold Poly.atReal
  push_cast
  ring

/-- ReturnPolynomial.check with a variable cutoff N. -/
def check (N a : ℤ) (u v : Poly) : Prop :=
  N*N*u.p0 ≤ a*(N+1)*v.p0 ∧
  N*N*u.p1 + (N+N)*u.p0 ≤ a*(N+1)*v.p1 + (a+(N+1))*v.p0 ∧
  N*N*u.p2 + (N+N)*u.p1 + u.p0 ≤ a*(N+1)*v.p2 + (a+(N+1))*v.p1 + v.p0 ∧
  N*N*u.p3 + (N+N)*u.p2 + u.p1 ≤ a*(N+1)*v.p3 + (a+(N+1))*v.p2 + v.p1 ∧
  N*N*u.p4 + (N+N)*u.p3 + u.p2 ≤ a*(N+1)*v.p4 + (a+(N+1))*v.p3 + v.p2 ∧
  N*N*u.p5 + (N+N)*u.p4 + u.p3 ≤ a*(N+1)*v.p5 + (a+(N+1))*v.p4 + v.p3 ∧
  (N+N)*u.p5 + u.p4 ≤ (a+(N+1))*v.p5 + v.p4 ∧
  u.p5 ≤ v.p5

instance (N a : ℤ) (u v : Poly) : Decidable (check N a u v) := by unfold check; infer_instance

set_option maxHeartbeats 600000 in
theorem sound {N a : ℤ} {u v : Poly} (hh : check N a u v) {t : ℝ} (ht : 0 ≤ t) :
    (N+t)^2*u.atReal t ≤ (a+t)*((N+1)+t)*v.atReal t := by
  unfold check at hh
  have h : (N:ℝ)*N*(u.p0:ℝ) ≤ (a:ℝ)*(N+1)*(v.p0:ℝ) ∧
      (N:ℝ)*N*(u.p1:ℝ) + ((N:ℝ)+N)*(u.p0:ℝ) ≤ (a:ℝ)*(N+1)*(v.p1:ℝ) + ((a:ℝ)+(N+1))*(v.p0:ℝ) ∧
      (N:ℝ)*N*(u.p2:ℝ) + ((N:ℝ)+N)*(u.p1:ℝ) + (u.p0:ℝ) ≤ (a:ℝ)*(N+1)*(v.p2:ℝ) + ((a:ℝ)+(N+1))*(v.p1:ℝ) + (v.p0:ℝ) ∧
      (N:ℝ)*N*(u.p3:ℝ) + ((N:ℝ)+N)*(u.p2:ℝ) + (u.p1:ℝ) ≤ (a:ℝ)*(N+1)*(v.p3:ℝ) + ((a:ℝ)+(N+1))*(v.p2:ℝ) + (v.p1:ℝ) ∧
      (N:ℝ)*N*(u.p4:ℝ) + ((N:ℝ)+N)*(u.p3:ℝ) + (u.p2:ℝ) ≤ (a:ℝ)*(N+1)*(v.p4:ℝ) + ((a:ℝ)+(N+1))*(v.p3:ℝ) + (v.p2:ℝ) ∧
      (N:ℝ)*N*(u.p5:ℝ) + ((N:ℝ)+N)*(u.p4:ℝ) + (u.p3:ℝ) ≤ (a:ℝ)*(N+1)*(v.p5:ℝ) + ((a:ℝ)+(N+1))*(v.p4:ℝ) + (v.p3:ℝ) ∧
      ((N:ℝ)+N)*(u.p5:ℝ) + (u.p4:ℝ) ≤ ((a:ℝ)+(N+1))*(v.p5:ℝ) + (v.p4:ℝ) ∧
      (u.p5:ℝ) ≤ (v.p5:ℝ) := by exact_mod_cast hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold Poly.atReal
  linear_combination h0 + t*h1 + t^2*h2 + t^3*h3 + t^4*h4 + t^5*h5 + t^6*h6 + t^7*h7

end C710.Shell
