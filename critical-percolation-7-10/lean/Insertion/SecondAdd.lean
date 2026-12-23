module

public import Insertion.SecondSame

@[expose] public section


/-! M17–M19 (1571–1575). Linearity of the three incoming
sums for nonnegative combinations of elementary rows. -/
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

structure TwoPrices (p : unitInterval) (A : Finset Point) (F : Feed) (s d : ℝ) : Prop where
  nn : 0 ≤ F
  same : diagonal p A F s
  off : ∀ B u z, z ≠ u → (p:ℝ)*∑ i, arrive p A F B u z i ≤ d

def combineRows (F G : Feed) (x y : ℝ) : Feed := fun i u b => x*F i u b + y*G i u b

variable {A : Finset Point} {F G : Feed} {s d v w : ℝ}

theorem diagonal_total (hd : diagonal p A F s) (B : Config) (u : Point) :
    (p:ℝ) * ∑ i, arrive p A F B u u i ≤ s := by
  rw [mul_sum]
  have ht := sum_le_sum (s:=univ) fun i _ => hd B u i
  rw [sum_const,nsmul_eq_mul,dir_count] at ht
  exact ht.trans_eq (by ring)

theorem arrive_two (p : unitInterval) (A : Finset Point) (B : Config) (u z : Point) (i : Dir)
    (F G : Feed) (x y : ℝ) :
    arrive p A (combineRows F G x y) B u z i =
      x*arrive p A F B u z i + y*arrive p A G B u z i := by
  simp only [leg_unfold,combineRows,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem TwoPrices.combine (hf : TwoPrices p A F s d) (hg : TwoPrices p A G v w)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    TwoPrices p A (combineRows F G x y) (x*s+y*v) (x*d+y*w) := by
  refine ⟨fun i u b => add_nonneg (mul_nonneg hx (hf.nn i u b))
    (mul_nonneg hy (hg.nn i u b)),?_,?_⟩
  · intro B u i
    rw [arrive_two]
    linarith only [mul_le_mul_of_nonneg_left (hf.same B u i) hx,
      mul_le_mul_of_nonneg_left (hg.same B u i) hy]
  intro B u z hz
  simp only [arrive_two,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (hf.off B u z hz) hx,
    mul_le_mul_of_nonneg_left (hg.off B u z hz) hy]

theorem TwoPrices.previous (hf : TwoPrices p A F s d)
    {c : ℝ} (hc : 0 ≤ c) (hpast : ∀ u r, Strip.previous p A F u r ≤ c) :
    Response p A F s d c := by
  have hn (u z : Point) : 0 ≤ (p:ℝ)*∑ i, arrive p A F ∅ u z i :=
    mul_nonneg p.property.1 (sum_nonneg fun _ _ => arrive_pos hf.nn _ _ _ _ _ _)
  exact ⟨hf.nn,(hn 0 0).trans (diagonal_total hf.same _ _),
    (hn 0 east).trans (hf.off _ _ _ (Plaquette.ne_zero firstDir)),hc,
    diagonal_total hf.same,hf.off,hpast⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
