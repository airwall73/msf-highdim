module

public import Insertion.TrackEnd

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A finite majorant for the radial value and its first two open convolutions. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

/-- The value at zero layers and two successive open convolutions. -/
structure Layers (p : unitInterval) (f : ℕ → Test) : Prop where
  nn : ∀ m, 0 ≤ f m
  grow : ∀ m (D : Finset Point) x, ∑ a ∈ D, puncture p a * f m (x-a) ≤ f (m+1) x

variable {f g : ℕ → Test} {a : ℝ}

theorem Layers.add (hf : Layers p f) (hg : Layers p g) :
    Layers p (fun n x => f n x + g n x) := by
  refine ⟨fun n x => add_nonneg (hf.nn n x) (hg.nn n x),?_⟩
  intro n D x
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (hf.grow _ _ _) (hg.grow _ _ _)

theorem Layers.scale (hf : Layers p f) (ha : 0 ≤ a) :
    Layers p (fun n x => a*f n x) := by
  refine ⟨fun n x => mul_nonneg ha (hf.nn n x),?_⟩
  intro n D x
  simp only [mul_left_comm (puncture p _) a,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hf.grow _ _ _) ha

theorem Layers.shifts (hf : Layers p f) (D : Finset Point) {b : Test} (hb : 0 ≤ b) :
    Layers p (fun n x => ∑ y ∈ D, b y * f n (x-y)) := by
  refine ⟨fun n x => sum_nonneg fun y _ => mul_nonneg (hb y) (hf.nn n _),?_⟩
  intro n S x
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf.grow n S (x-y)) (hb y))
  rw [mul_sum]
  exact sum_le_sum fun z _ => by rw [sub_right_comm,mul_left_comm]

def pile (p : unitInterval) (k n : ℕ) : Test := reduced p (k+n)
def plusPile (p : unitInterval) : ℕ → Test
  | 0 => T p
  | n+1 => fun x => reduced p (1+n) x + reduced p (2+n) x

theorem pile_layers (hp : p < pc nnSteps) (k : ℕ) : Layers p (pile p k) := by
  refine ⟨fun _ _ => reduced_nn _ _ _,?_⟩
  intro n D x
  simpa only [sub_zero,pile,Nat.add_assoc] using fold_open hp (k+n) D 0 x

theorem plus_layers (hp : p < pc nnSteps) : Layers p (plusPile p) := by
  constructor
  · rintro (_|n) x
    · exact T_nn _ _
    exact add_nonneg (reduced_nn _ _ _) (reduced_nn _ _ _)
  rintro (_|n) D x
  · simpa only [plusPile,Nat.add_zero,reduce_one] using open_full hp D x
  exact ((pile_layers hp 1).add (pile_layers hp 2)).grow n D x

def stepLayer (p : unitInterval) (j : Fin 6) (s d c : ℝ) (D : Finset Point) (n : ℕ) (x : Point) :=
  (commonBase j s d c+splitBase j s d c)*pile p 1 n x +
    (mD j*d+splitBase j s d c)*pile p 2 n x +
    (d/2)*((∑ y ∈ D, puncture p y * reduced p 2 y * pile p 2 n (x-y)) +
      ∑ y ∈ D, reduced p 2 y ^ 2 * plusPile p n (x-y))

theorem step_layers (h : Zone p j) {s d c : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (D : Finset Point) : Layers p (stepLayer p j s d c D) := by
  have hm := mD_nn j
  have hl := mass_nn j
  have ht := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  have hu := (reduced_nn _ _ _).trans (cube_origin h)
  have hb : 0 ≤ splitBase j s d c := by unfold splitBase; positivity
  have ha : 0 ≤ commonBase j s d c := by unfold commonBase; positivity
  have h₁ := (pile_layers h.sub 1).scale (add_nonneg ha hb)
  have h₂ := (pile_layers h.sub 2).scale (add_nonneg (mul_nonneg hm hd) hb)
  have h₃ := (pile_layers h.sub 2).shifts D
    (b:=fun y => puncture p y * reduced p 2 y) (fun y => mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _))
  have h₄ := (plus_layers h.sub).shifts D (b:=fun y => reduced p 2 y ^ 2) (fun y => sq_nonneg _)
  exact (h₁.add h₂).add ((h₃.add h₄).scale (div_nonneg hd (by norm_num)))

end C710.NoBLE.Directed.Spatial.Cut.Strip
