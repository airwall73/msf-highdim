module

public import Insertion.RouteLocal
public import Insertion.RouteSplit
public import Insertion.LoopPrice
public import Insertion.GapInputs

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Local cosine estimates on each ordinary lattice at both stages. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open Ends
variable {D : PositiveKernel d}

open Criterion Bootstrap

theorem forward_price : 2 * (sqPrice G + idPrice G) + 2 * enterT G ≤ forwardCap * G := by
  have he : 2 * (sqPrice G + idPrice G) + 2 * enterT G =
      (2 * (sqPrice 1 + idPrice 1) + 2 * enterT 1) * G := by
    unfold sqPrice idPrice basePrice sidePrice thirdPrice enterT v V
    ring
  rw [he]
  apply mul_le_mul_left
  unfold sqPrice idPrice basePrice sidePrice thirdPrice enterT v V forwardCap triCap
    lineCap mixedCap rate Ordinary.rate r cost
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num

theorem routes (h : Lines T X D k G) (hh : Quadratic X (conv T X) (lost k X) G) :
    Routes T X k G := by
  refine ⟨fun a q => ?_,h.back⟩
  apply (marked_link T X k a q true (fun c => c.2-a.1) (fun b => b.1-a.1) 2 2 ?_).trans
  · apply le_trans _ forward_price
    exact add_le_add (mul_le_mul_right (add_le_add (h.sq_price true a q) (h.id_price hh a q)) _)
      (mul_le_mul_right (h.enterT_price a q) _)
  intro b c
  have hl := (split_loss k (c.2-b.1) (b.1-a.1)).2
  rw [sub_add_sub_cancel,mul_add] at hl
  exact hl

theorem local_of_stage {S : Set (Site d)} {p : unitInterval} (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hc : Common S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p)
    (hp : 1 ≤ z S p) (hi : z S p = 1 ∨ Inside S p) (hk : k ∈ torusBox d) :
    Local (positiveTau S p) (smeared S p) k (ENNReal.ofReal (1-stepSymbol S k)) := by
  by_cases he : k = 0
  · subst k
    constructor <;> intros <;> simp [loss,w,weight,Symbol.phase]
  obtain ⟨D,hD⟩ := lines hd h hu hs hb hp hi hc hk
  have hq := hi.elim (fun hz => initial_quad hd h hu hc hz hk he)
    (fun hh => inside_quad hd h hu hc hs hb hp hh hk he)
  exact (routes hD hq).local_tests hD

theorem local_tests {S : Set (Site d)} (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S) : LocalTests S :=
  fun hc p hp hz hi _ hk => local_of_stage hd h hu hc (lit.decay p hz) (lit.bk p) hp hi hk

end C710.HKS.Gap
