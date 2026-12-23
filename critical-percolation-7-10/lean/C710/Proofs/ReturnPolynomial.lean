module

public import C710.Proofs.ReturnUpper

@[expose] public section


/-! Exact degree-five numerators for the tail, in the variable t = n − 128. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

structure Poly where
  p0 : ℤ
  p1 : ℤ
  p2 : ℤ
  p3 : ℤ
  p4 : ℤ
  p5 : ℤ

namespace Poly

def atReal (u : Poly) (t : ℝ) : ℝ :=
  u.p0 + u.p1*t + u.p2*t^2 + u.p3*t^3 + u.p4*t^4 + u.p5*t^5

def plus (u v : Poly) : Poly :=
  ⟨u.p0 + v.p0, u.p1 + v.p1, u.p2 + v.p2, u.p3 + v.p3, u.p4 + v.p4, u.p5 + v.p5⟩

def scale (c : ℤ) (u : Poly) : Poly :=
  ⟨c*u.p0, c*u.p1, c*u.p2, c*u.p3, c*u.p4, c*u.p5⟩

def shift (u : Poly) : Poly :=
  ⟨u.p0+u.p1+u.p2+u.p3+u.p4+u.p5, u.p1+2*u.p2+3*u.p3+4*u.p4+5*u.p5,
   u.p2+3*u.p3+6*u.p4+10*u.p5, u.p3+4*u.p4+10*u.p5, u.p4+5*u.p5, u.p5⟩

theorem eval_plus (u v : Poly) (t : ℝ) : (plus u v).atReal t = u.atReal t + v.atReal t := by
  unfold atReal plus
  push_cast
  ring

theorem eval_scale (c : ℤ) (u : Poly) (t : ℝ) : (scale c u).atReal t = c * u.atReal t := by
  unfold atReal scale
  push_cast
  ring

theorem eval_shift (u : Poly) (t : ℝ) : u.shift.atReal t = u.atReal (t+1) := by
  unfold atReal shift
  push_cast
  ring

/-- Coefficients of 10 (129+t) times the return weight at 128+t. -/
def target (a b c : ℤ) : Poly :=
  ⟨166410*a+21633300*b+2833962300*c,
   2580*a+501810*b+87370410*c,
   10*a+3880*b+1010090*c,
   10*b+5190*c,
   10*c,0⟩

theorem eval_target (a b c : ℤ) (t : ℝ) :
    (target a b c).atReal t = 10*(129+t)*price a b c (128+t) := by
  unfold atReal target price
  push_cast
  ring

/-- Coefficientwise order for (128+t)² u and (a+t)(129+t) v. -/
def check (a : ℤ) (u v : Poly) : Prop :=
  128*128*u.p0 ≤ a*129*v.p0 ∧
  128*128*u.p1 + (128+128)*u.p0 ≤ a*129*v.p1 + (a+129)*v.p0 ∧
  128*128*u.p2 + (128+128)*u.p1 + u.p0 ≤ a*129*v.p2 + (a+129)*v.p1 + v.p0 ∧
  128*128*u.p3 + (128+128)*u.p2 + u.p1 ≤ a*129*v.p3 + (a+129)*v.p2 + v.p1 ∧
  128*128*u.p4 + (128+128)*u.p3 + u.p2 ≤ a*129*v.p4 + (a+129)*v.p3 + v.p2 ∧
  128*128*u.p5 + (128+128)*u.p4 + u.p3 ≤ a*129*v.p5 + (a+129)*v.p4 + v.p3 ∧
  (128+128)*u.p5 + u.p4 ≤ (a+129)*v.p5 + v.p4 ∧
  u.p5 ≤ v.p5

instance (a : ℤ) (u v : Poly) : Decidable (check a u v) := by unfold check; infer_instance

set_option maxHeartbeats 600000 in
theorem sound {a : ℤ} {u v : Poly} (hh : check a u v) {t : ℝ} (ht : 0 ≤ t) :
    (128+t)^2*u.atReal t ≤ (a+t)*(129+t)*v.atReal t := by
  unfold check at hh
  have h : 128*128*(u.p0:ℝ) ≤ (a:ℝ)*129*(v.p0:ℝ) ∧
      128*128*(u.p1:ℝ) + (128+128)*(u.p0:ℝ) ≤ (a:ℝ)*129*(v.p1:ℝ) + ((a:ℝ)+129)*(v.p0:ℝ) ∧
      128*128*(u.p2:ℝ) + (128+128)*(u.p1:ℝ) + (u.p0:ℝ) ≤ (a:ℝ)*129*(v.p2:ℝ) + ((a:ℝ)+129)*(v.p1:ℝ) + (v.p0:ℝ) ∧
      128*128*(u.p3:ℝ) + (128+128)*(u.p2:ℝ) + (u.p1:ℝ) ≤ (a:ℝ)*129*(v.p3:ℝ) + ((a:ℝ)+129)*(v.p2:ℝ) + (v.p1:ℝ) ∧
      128*128*(u.p4:ℝ) + (128+128)*(u.p3:ℝ) + (u.p2:ℝ) ≤ (a:ℝ)*129*(v.p4:ℝ) + ((a:ℝ)+129)*(v.p3:ℝ) + (v.p2:ℝ) ∧
      128*128*(u.p5:ℝ) + (128+128)*(u.p4:ℝ) + (u.p3:ℝ) ≤ (a:ℝ)*129*(v.p5:ℝ) + ((a:ℝ)+129)*(v.p4:ℝ) + (v.p3:ℝ) ∧
      (128+128)*(u.p5:ℝ) + (u.p4:ℝ) ≤ ((a:ℝ)+129)*(v.p5:ℝ) + (v.p4:ℝ) ∧
      (u.p5:ℝ) ≤ (v.p5:ℝ) := by exact_mod_cast hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  unfold atReal
  linear_combination h0 + t*h1 + t^2*h2 + t^3*h3 + t^4*h4 + t^5*h5 + t^6*h6 + t^7*h7

theorem bound (u : Poly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |u.atReal t| ≤ C * (128+t)^5 := by
  let C : ℝ := |(u.p0:ℝ)|+|(u.p1:ℝ)|+|(u.p2:ℝ)|+|(u.p3:ℝ)|+|(u.p4:ℝ)|+|(u.p5:ℝ)|
  refine ⟨C,by unfold C; positivity,fun t ht => ?_⟩
  have hp (j : ℕ) (hj : j ≤ 5) : t^j ≤ (128+t)^5 :=
    (pow_le_pow_left₀ ht (show t ≤ 128+t by linarith) j).trans
      (pow_le_pow_right₀ (by linarith) hj)
  have h0 := hp 0 (by decide)
  rw [pow_zero] at h0
  unfold C atReal
  simp only [add_mul]
  repeat' first | apply (abs_add_le _ _).trans; apply add_le_add
  · exact le_mul_of_one_le_right (abs_nonneg _) h0
  all_goals simp only [abs_mul,abs_pow,abs_of_nonneg ht]
  · exact mul_le_mul_of_nonneg_left (by simpa using hp 1 (by decide)) (abs_nonneg _)
  all_goals apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); apply hp; decide

end Poly
end C710.ReturnCertificate
