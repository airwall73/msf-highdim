module

public import Insertion.MarkedStart

@[expose] public section


/-! S12–S14, lines 450–456 and 477–506. Bounds entering the ordinary
BCHSS diagrams. In the supremum of the smeared line, sites outside
the step set have no first-step atom. -/
noncomputable section
namespace C710.HKS

open Diagrams Spread Blocks Numeric CubeStep
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

structure Stage (S : Set (Site d)) (p : unitInterval) : Prop where
  common : Common S
  lower : 1 ≤ z S p
  marked : MarkedBounds S p
  neighbour : neighbourCost S p ≤ ENNReal.ofReal (2060/10^6)

theorem stage (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hp : 1 ≤ z S p)
    (hi : (z S p = 1 ∧ neighbourCost S p ≤ ENNReal.ofReal (1850/10^6)) ∨
     (Inside S p ∧ MarkedBounds S p ∧
      neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6)))) :
    Stage S p := by
  rcases hi with ht|ht
  · exact ⟨hc,hp,Double.initial_marked hd h hu ht.1,
      ht.2.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩
  exact ⟨hc,hp,ht.2.1,ht.2.2.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩

namespace Stage
variable (hs : Stage S p)
include hs

theorem marked_price {m : ℕ} {b : ℝ} (hm : 1 ≤ m) (hu : m ≤ 3)
    (hb : (101/100)^2 * (109/100)^m * walkIntegral S m ≤ b) (x : Site d) :
    let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
    conv A (conv A (convPow (positiveTau S p) m)) x ≤ ENNReal.ofReal b :=
  (hs.marked m hm hu x).trans (ENNReal.ofReal_le_ofReal hb)

theorem line (h : Admissible S) (x : Site d) :
    smeared S p x ≤ ENNReal.ofReal (2060/10^6) := by
  by_cases hx : x ∈ S
  · refine le_trans ?_ hs.neighbour
    unfold neighbourCost
    have hz : 1 ≤ ENNReal.ofReal (z S p) := by simpa using ENNReal.ofReal_le_ofReal hs.lower
    apply le_trans (le_mul_of_one_le_left' hz)
    apply mul_le_mul_right
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
  have he : smeared S p = conv A (positiveTau S p) := (conv_scale _ _ _).symm
  have ht := conv_mono (le_refl A) (Deletion.first_step h p) x
  rw [conv_add,conv_atom_right,Pi.add_apply,he] at ht
  rw [he]
  have hx' : A x = 0 := by simp [A,positiveStep,stepKernel,hx]
  rw [hx',zero_add] at ht
  apply ht.trans
  have hh := hs.marked_price (m := 1) (b := 2060/10^6) (by decide) (by decide)
    (by linarith [hs.common.e1]) x
  simpa only [Spread.pow_one] using hh

theorem two (x : Site d) :
    conv (smeared S p) (smeared S p) x ≤ ENNReal.ofReal (2470/10^6) := by
  let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
  have he : smeared S p = conv A (positiveTau S p) := (conv_scale _ _ _).symm
  rw [he,conv_assoc,← conv_assoc (positiveTau S p),conv_comm (positiveTau S p),
    conv_assoc A (positiveTau S p),← Spread.pow_two]
  exact hs.marked_price (m := 2) (by decide) (by decide) (by linarith [hs.common.e2]) x

theorem three (x : Site d) :
    conv (conv (smeared S p) (smeared S p)) (positiveTau S p) x ≤
      ENNReal.ofReal (5140/10^6) := by
  let A := fun y => ENNReal.ofReal (z S p) * positiveStep S y
  have he : smeared S p = conv A (positiveTau S p) := (conv_scale _ _ _).symm
  rw [he,conv_assoc A,← conv_assoc (positiveTau S p),conv_comm (positiveTau S p) A,
    conv_assoc A (positiveTau S p),← Spread.pow_two,conv_assoc,conv_assoc]
  exact hs.marked_price (m := 3) (by decide) (by decide) (by linarith [hs.common.e3]) x

theorem cross (h : Admissible S) (x : Site d) :
    conv (smeared S p) (positiveTau S p) x ≤ ENNReal.ofReal (4530/10^6) := by
  have ht := conv_mono (le_refl (smeared S p)) (Deletion.first_step h p) x
  rw [conv_add,conv_atom_right,Pi.add_apply] at ht
  refine (ht.trans (add_le_add (hs.line h x) (hs.two x))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem triple (h : Admissible S) (x : Site d) :
    conv (smeared S p) (convPow (positiveTau S p) 2) x ≤ ENNReal.ofReal (9670/10^6) := by
  rw [Spread.pow_two,← conv_assoc]
  have ht := conv_mono (le_refl (conv (smeared S p) (positiveTau S p))) (Deletion.first_step h p) x
  have he : conv (conv (smeared S p) (positiveTau S p)) (smeared S p) =
      conv (conv (smeared S p) (smeared S p)) (positiveTau S p) := by
    rw [conv_assoc,conv_comm (positiveTau S p),← conv_assoc]
  rw [conv_add,conv_atom_right,Pi.add_apply,he] at ht
  refine (ht.trans (add_le_add (hs.cross h x) (hs.three x))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem triangle (h : Admissible S) (x : Site d) :
    convPow (positiveTau S p) 3 x ≤ atom d x + ENNReal.ofReal (16260/10^6) := by
  have ht := Spread.triple_le (Deletion.first_step h p) x
  rw [Spread.pow_one,show convPow (positiveTau S p) 0 = atom d from rfl,
    conv_atom_right,Pi.add_apply,Pi.add_apply,Pi.add_apply] at ht
  refine (ht.trans (add_le_add (add_le_add (add_le_add le_rfl (hs.line h x))
    (hs.cross h x)) (hs.triple h x))).trans_eq ?_
  rw [add_assoc,add_assoc,← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem cap (h : Admissible S) : tDiagram S p ≤ ENNReal.ofReal (1016260/10^6) := by
  refine iSup_le fun x => (hs.triangle h x).trans ?_
  have ha : atom d x ≤ ENNReal.ofReal 1 := by unfold atom; split <;> simp
  refine (add_le_add ha le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Stage
end C710.HKS
