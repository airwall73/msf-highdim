module

public import C710.Proofs.ExteriorMass
public import C710.Proofs.RouteCover

@[expose] public section


/-! Moving the output past the two summable exteriors in §2.2. -/

noncomputable section
namespace C710.Isolation

open Blocks Marks Routes
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

def shift (x : Site d) : Pair d ≃ Pair d :=
  Equiv.prodCongr (Equiv.addLeft x) (Equiv.addLeft x)

theorem shift_fst (x : Site d) (u : Pair d) : (shift x u).1 = x + u.1 := rfl

theorem shift_snd (x : Site d) (u : Pair d) : (shift x u).2 = x + u.2 := rfl

def Hom (P : Matrix (Pair d) (Pair d)) :=
  ∀ x a b, P (shift x a) (shift x b) = P a b

def FromRoot (P : Matrix (Site d) (Pair d)) :=
  ∀ x b, P x (shift x b) = P 0 b

/-- L10, lines 214–224. Simultaneously moving all internal sites
preserves a product of homogeneous factors. -/
theorem Hom.join {P Q : Matrix (Pair d) (Pair d)} (hp : Hom P) (hq : Hom Q) :
    Hom (P ◇ Q) := by
  intro x a b
  unfold Isolation.join
  rw [← (shift x).tsum_eq (fun y => P (shift x a) y * Q y (shift x b))]
  apply tsum_congr
  intro y
  rw [hp x a y,hq x y b]

/-- L10, lines 214–224. Reverse the order of the exposed pairs. -/
theorem Hom.rev {P : Matrix (Pair d) (Pair d)} (hp : Hom P) :
    Hom (Isolation.rev P) := fun x a b => hp x b a

/-- L10, lines 214–224. A homogeneous pair preserves the free-root
translation rule. -/
theorem FromRoot.join {A : Matrix (Site d) (Pair d)} {P : Matrix (Pair d) (Pair d)}
    (ha : FromRoot A) (hp : Hom P) : FromRoot (A ◇ P) := by
  intro x b
  unfold Isolation.join
  rw [← (shift x).tsum_eq (fun y => A x y * P y (shift x b))]
  apply tsum_congr
  intro y
  rw [ha x y,hp x y b]

/-- L10, lines 220–224. Q and H are homogeneous. The site w of H
has to be moved too, while the identification is translation invariant. -/
theorem second_hom (T : PositiveKernel d) : Hom (second T) := by
  intro x a b
  simp only [second,square,identified,shift_fst,shift_snd,
    add_sub_add_left_eq_sub,add_right_inj]
  split
  · rw [← (Equiv.addLeft x).tsum_eq (fun w =>
      T (x+b.1-w) * T (w-(x+a.1)) * T (w-(x+b.2)) * T (a.1-b.2))]
    simp only [Equiv.coe_addLeft,add_sub_add_left_eq_sub]
  rfl

/-- L10, lines 201–224. The displacement at either port commutes with
the simultaneous translation, even at a crossing. -/
theorem marks_hom (n : ℕ) (a b : ℝ) (e f : Tag) (i : ℕ) :
    Hom (both (d := d) n a b e f i) := by
  have hh (x : Site d) (u : Pair d) (k : Bool) :
      site (shift x u) k = x + site u k := by cases k <;> rfl
  intro x u v
  simp only [both,singleMark,hh,add_sub_add_left_eq_sub]

/-- L10 and L11, lines 214–226. After any two insertions the exposed
sites on the right are fixed translates of x. -/
theorem back_moves (S : Set (Site d)) (p : unitInterval) (n : ℕ) (a b : ℝ)
    (e f : Tag) (i j : ℕ) :
    FromRoot ((insertions (original S p) n (both n a b e f)).back i j) := by
  let K := insertions (original S p) n (both n a b e f)
  have h1 (l : ℕ) : Hom (K.P l) := by
    intro x u v
    change both _ _ _ _ _ _ _ _ * first _ _ _ _ = both _ _ _ _ _ _ _ _ * first _ _ _ _
    rw [marks_hom n a b e f _ x u v]
    simp [first,shift]
  have h2 (l : ℕ) : Hom (K.Q l) := by
    intro x u v
    exact congrArg₂ (· * ·) (marks_hom n a b e f (2*l+2) x u v) (second_hom _ x u v)
  induction j generalizing i with
  | zero =>
    intro x y
    have h := marks_hom n a b e f (2*n+2) x y (0,0)
    have he : shift x (0,0) = (x,x) := by simp [shift]
    rw [he] at h
    simp only [Chain.back,insertions,original,h,triangle,shift_fst,shift_snd,
      add_sub_add_left_eq_sub,sub_add_cancel_left,zero_sub]
  | succ j ih =>
    rw [Chain.back]
    exact (ih (i+1)).join ((h1 _).rev.join (h2 _).rev)

variable {W : PositiveKernel d} {A B : Matrix (Site d) (Pair d)}
  {P : Matrix (Pair d) (Pair d)} {L R C : ℝ≥0∞}

/-- L11, lines 220–226. Tonelli with one fixed left exterior. -/
theorem pull_left (hA : Cost A L) {g : Site d → Pair d → ℝ≥0∞}
    (hg : ∀ y, ∑' x, W x * g x y ≤ C) :
    (∑' x, W x * ∑' y, A 0 y * g x y) ≤ L*C := by
  simp_rw [← ENNReal.tsum_mul_left,mul_left_comm (W _) (A 0 _)]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (hg y)).trans
    (by rw [ENNReal.tsum_mul_right]; exact mul_le_mul' (hA 0) le_rfl)

/-- L11, lines 220–226. Move the output through the right exterior
before summing it, so the local test is uniform in a fixed offset. -/
theorem pull_right (hB : Cost B R) (ht : FromRoot B) {g : Site d → Pair d → ℝ≥0∞}
    (hg : ∀ y, ∑' x, W x * g x (shift x y) ≤ C) :
    (∑' x, W x * ∑' y, g x y * B x y) ≤ R*C := by
  have he (x : Site d) :
      ∑' y, g x y * B x y = ∑' y, B 0 y * g x (shift x y) := by
    rw [← (shift x).tsum_eq (fun y => g x y * B x y)]
    apply tsum_congr
    intro u
    rw [ht x u,mul_comm]
  simp_rw [he]
  exact pull_left (g := fun x y => g x (shift x y)) hB hg

/-- L10 and L11, lines 211–226. The two-ended estimate for a marked
B₁ or B₁ B₂ B₁. No restriction on the offsets is imposed. -/
theorem pull_both (hA : Cost A L) (hB : Cost B R) (ht : FromRoot B)
    (hg : ∀ u v, ∑' x, W x * P u (shift x v) ≤ C) :
    (∑' x, W x * (A ◇ P ◇ rev B) 0 x) ≤ L*(R*C) := by
  rw [assoc]
  exact pull_left (g := fun x y => (P ◇ rev B) y x) hA fun u =>
    pull_right (g := fun _ => P u) hB ht (hg u)

end C710.Isolation
