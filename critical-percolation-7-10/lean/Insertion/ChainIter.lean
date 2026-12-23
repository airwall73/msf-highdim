module

public import Insertion.ChainStep

@[expose] public section


/-! M17–M19, 1571–1575. Five inequalities for one transition
control all further orders. The third row charges one additional
squared displacement per insertion. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

structure Profiles where
  mass : Feed
  init : Feed
  slope : Feed

def laterMass (j : Fin 6) (f : Profiles) (n : ℕ) : Feed :=
  fun i u b => decay j n * f.mass i u b

def laterTrace (j : Fin 6) (f : Profiles) (n : ℕ) : Feed :=
  fun i u b => decay j n * (f.init i u b + n * f.slope i u b)

def body (p : unitInterval) (i : Dir) (u b : Point) := upperLink p (incoming i u) b

def localTest (p : unitInterval) (j : Fin 6) (A : Finset Point) (f : Profiles) :=
  ∀ i, ∀ u ∈ A, ∀ b ∈ A,
    let w := body p i u b
    transfer A w (massEnd p j) ≤ f.mass i u b ∧
    transfer A w (combineCost b (massEnd p j) (traceEnd p j)) ≤ f.init i u b ∧
    transfer A w f.mass ≤ (rho j:ℝ) * f.mass i u b ∧
    transfer A w (combineCost b f.mass f.init) ≤ (rho j:ℝ) * (f.init i u b + f.slope i u b) ∧
    transfer A w f.slope ≤ (rho j:ℝ) * f.slope i u b

theorem decay_nn (j : Fin 6) (n : ℕ) : 0 ≤ decay j n := by unfold decay; positivity

theorem combine_later (A : Finset Point) (w : Feed) (j : Fin 6) (f : Profiles) (n : ℕ)
    (a : Point) :
    transfer A w (combineCost a (laterMass j f n) (laterTrace j f n)) =
      decay j n * (transfer A w (combineCost a f.mass f.init) +
        n * transfer A w f.slope) := by
  rw [← transfer_factor A w f.slope,← transfer_add,← transfer_factor]
  congr 1
  funext i u b
  unfold combineCost laterMass laterTrace raised
  ring

theorem chain_induction (h : Zone p j) {A : Finset Point} {f : Profiles}
    (ht : localTest p j A f) (n : ℕ) :
    controlled p A (n+1) (laterMass j f n) (laterTrace j f n) := by
  induction n with
  | zero =>
    intro s i u hu b hb
    let w := body p i u b
    have hn : 0 ≤ w := weights_nn h _ _
    obtain ⟨hm,hg⟩ := push_control h (end_control h A) hn s b
    obtain ⟨ha,hc,_⟩ := ht i u hu b hb
    have he (y) : output p A (0+1) y i u b = transfer A w (output p A 0 y) := rfl
    simp only [he,laterMass,laterTrace,decay,pow_zero,Nat.cast_zero,one_mul,
      zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
    norm_num at hm hg ⊢
    exact ⟨hm.trans ha,hg.trans (mul_le_mul_of_nonneg_left hc (by norm_num))⟩
  | succ n ih =>
    intro s i u hu b hb
    let w := body p i u b
    have hn : 0 ≤ w := weights_nn h _ _
    obtain ⟨hm,hg⟩ := push_control h ih hn s b
    obtain ⟨_,_,ha,hc,hd⟩ := ht i u hu b hb
    have he (y) : output p A (n+1+1) y i u b = transfer A w (output p A (n+1) y) := rfl
    simp only [he]
    constructor
    · apply hm.trans
      unfold laterMass
      rw [transfer_factor]
      apply (mul_le_mul_of_nonneg_left ha (decay_nn j n)).trans_eq
      simp only [decay,pow_succ,mul_assoc]
    apply hg.trans
    rw [combine_later]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add hc (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n))) (decay_nn j n))
      (by positivity : 0 ≤ ((n+1:ℕ):ℝ)+2)).trans_eq
    simp only [laterTrace,decay,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

end C710.NoBLE.Directed.Spatial.Cut.Strip
