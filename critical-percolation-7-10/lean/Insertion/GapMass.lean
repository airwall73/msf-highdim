module

public import Insertion.GapFeed

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The uniform translated gap estimate for the actual unweighted output at all depths. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}
open Factors

def endBand (j : Fin 6) := (mD j+15/1000)*bandOne j + (15/1000)*bandTwo j
def endFee (j : Fin 6) := zMax * endBand j

theorem spread_last (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) :
    Nonempty (SpreadCost p A (massEnd p j) (visitRate j (last j)) (endFee j)) := by
  let f := fun n x => (mD j+15/1000)*pile p 1 n x + (15/1000)*pile p 2 n x
  have h₁ : 0 ≤ mD j+15/1000 := add_nonneg (mD_nn _) (by norm_num)
  have h₂ : 0 ≤ (15:ℝ)/1000 := by norm_num
  have hf : Layers p f :=
    ((pile_layers h.sub 1).scale h₁).add ((pile_layers h.sub 2).scale h₂)
  obtain ⟨ha,hb,_⟩ := bands h hr
  have hg : Band f (endBand j) := (ha.scale h₁).add (hb.scale h₂)
  have hc : Cover A (massEnd p j) (fun _ => f) := by
    intro i u a _ hx
    apply Below.of_le
    intro K Z
    rw [massEnd]
    split
    · exact hf.nn _ _
    have hh : restricted p (touch {u}) (next i u) a ≤ puncture p (next i u-a) := by
      rw [← neg_sub a (next i u),puncture_neg]
      exact restrict_open _ _ (Ne.symm hx)
    simp only [f,pile,Nat.add_zero,reduce_one]
    rw [limb_flip p 2 a (next i u),← neg_sub (next i u) a,puncture_neg]
    linarith only [mul_le_mul_of_nonneg_right hh (mD_nn j)]
  have hh := visit_costs h hw hr A (last_good j)
  rw [last_value] at hh
  exact hc.spread h (fun _ => hf) (fun _ _ _ => le_rfl) (fun _ => hg)
    (hh.sp.trans (le_max_left _ _)) hh.both

theorem end_dom (h : Zone p j) (A S : Finset Point) : massAtEnd p A S 0 ≤ massEnd p j := by
  intro i u b
  simp only [massAtEnd,mul_one]
  exact (chain_end h S i u b).1

theorem massAtEnd_succ (p : unitInterval) (A S : Finset Point) (n : ℕ) :
    massAtEnd p A S (n+1) = nextFeed p A (massAtEnd p A S n) := by
  funext i u b
  exact transfer_sum A S (body p i u b) (output p A n) (fun _ => 1)

theorem next_le (h : Zone p j) (A : Finset Point) {F G : Feed} (hg : F ≤ G) :
    nextFeed p A F ≤ nextFeed p A G :=
  fun i u b => transfer_mono (w:=body p i u b) (weights_nn h _ _) (fun k x _ z _ => hg k x z)

def closePrice (j : Fin 6) : ℕ → ℝ
  | 0 => visitRate j (last j)
  | n+1 => decay j n * visitRate j (initial j)

def gapPrice (j : Fin 6) : ℕ → ℝ
  | 0 => endFee j
  | 1 => feeAfter j (last j)
  | n+2 => decay j n * feeAfter j (initial j)

def SpreadCost.tighten {H : Feed} {k t l : ℝ} (hf : SpreadCost p A H k l) (ht : 0 ≤ t)
    (hg : ∀ B u z, visit p A H B u z ≤ t) : SpreadCost p A H t l := by
  refine ⟨fun x => min t (hf.slope x),fun x => le_min ht (hf.pos x),fun _ => min_le_left _ _,
    fun D x => ?_,fun B u z => le_min (hg _ _ _) (hf.any _ _ _)⟩
  apply le_trans _ (hf.along D x)
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (puncture_nn _ _)

theorem spread_mass (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (A S : Finset Point) (n : ℕ) :
    Nonempty (SpreadCost p A (massAtEnd p A S n) (closePrice j n) (gapPrice j n)) := by
  rcases n with _|(_|n)
  · obtain ⟨hf⟩ := spread_last h hw hr A
    exact ⟨hf.lower (end_dom h _ _)⟩
  · obtain ⟨hf⟩ := spread_step h hw hr A (last_good j)
    rw [massAtEnd_succ,closePrice,gapPrice,show decay j 0 = 1 by simp [decay],one_mul]
    rw [last_value] at hf
    exact ⟨hf.lower (next_le h _ (end_dom h _ _))⟩
  have hi : (initial j).Good := advance_good h hw hr (last_good j)
  obtain ⟨hf⟩ := spread_step h hw hr A hi
  have hh : massAtEnd p A S (n+2) ≤
      scaled (decay j n) (nextFeed p A ((initial j).value p)) := by
    rw [massAtEnd_succ]
    apply (next_le h A (steady_output h hw hr A n S)).trans
    intro i u b
    unfold nextFeed scaled steady
    rw [transfer_factor]
    exact le_rfl
  have he := (hf.scale (decay_nn j n)).lower hh
  have hl := visit_costs h hw hr A hi
  refine ⟨he.tighten (mul_nonneg (decay_nn j (n+1)) (hl.sp.trans (le_max_left _ _))) ?_⟩
  intro B u z
  apply (visit_dom p A B u z (steady_output h hw hr A (n+1) S)).trans
  unfold scaled
  simp only [visit,arrive_scale,← mul_sum,mul_left_comm (p:ℝ) (decay j (n+1))]
  exact mul_le_mul_of_nonneg_left (hl.both B u z) (decay_nn _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
