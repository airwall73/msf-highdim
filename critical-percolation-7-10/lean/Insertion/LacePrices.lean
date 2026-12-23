module

public import Insertion.Round11
public import Insertion.InitialLoss

@[expose] public section


/-! S12 and S14. The new cut uses the positive diagram tests only
from order one on. Both order-zero bounds are derived for the
ordinary BCHSS coefficient, including z = 1. -/
noncomputable section
namespace C710.HKS

open Criterion Lace Bootstrap CubeStep
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)}

/-- HKS (5.30), (5.32)–(5.34), lines 450–456 and 491–506. -/
structure Higher (S : Set (Site d)) (a : ℕ → Site d → ℝ) : Prop where
  one : Row S (a 1) (Cost.C^2*Cost.r) Cost.first
  even : ∀ n, Row S (a (2*(n+1))) (Cost.C^2*Cost.r*Cost.ρ*(Cost.ρ^2)^n) (Cost.evenCost n)
  odd : ∀ n, Row S (a (2*(n+1)+1)) (Cost.C^2*Cost.r*Cost.ρ^2*(Cost.ρ^2)^n) (Cost.oddCost n)

/-- Open positive diagram comparisons, lines 450–456,
477–486 and 491–506. They are internal obligations for these step sets. -/
def Comparisons (S : Set (Site d)) : Prop :=
  Common S → ∀ p, 1 ≤ z S p → z S p < zc S →
    ((z S p = 1 ∧ neighbourCost S p ≤ ENNReal.ofReal (1850/10^6)) ∨
     (Inside S p ∧ MarkedBounds S p ∧
      neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6)))) →
    ∃ a R, Expansion S p a R ∧ a 0 0 = 0 ∧ Higher S a

/-- S12, S14, lines 450–456 and 477–506. Both order-zero tests
for any ordinary expansion at either bootstrap stage. -/
theorem Double.order_zero {p : unitInterval} {a R : ℕ → Site d → ℝ}
    (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p)
    (hi : z S p = 1 ∨ Inside S p) (he : Expansion S p a R) (h0 : a 0 0 = 0) :
    Row S (a 0) (Cost.B/2) (Cost.v₀/2) := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  rcases hi with hz|hi
  · exact Double.zero hd h hu hc (.inl hz) hb he h0
      ((hc.start p hz).trans (ENNReal.ofReal_le_ofReal (by norm_num [Cost.k,Cost.l])))
      (Double.initial_loss hd h hu hz hc)
  have hr := hi.regular_step h hn hs
  exact Double.zero hd h hu hc (.inr (Marked.marked hd h hu hi.1 hr)) hb he h0
    (hc.next p hi.1 hr) (Double.inside_loss hd h hu hs hb hi hc)

theorem Comparisons.positive (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S)
    (prices : Comparisons S) : Positive S := by
  intro hc p hp hpc hi
  obtain ⟨a,R,he,h0,hr⟩ := prices hc p hp hpc hi
  refine ⟨a,R,he,h0,?_,hr.one,hr.even,hr.odd⟩
  exact Double.order_zero hd h hu hc (lit.decay p hpc) (lit.bk p)
    (hi.imp And.left And.left) he h0

theorem all_comparisons
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (pos : Main.AllSpread Comparisons) : Main.AllSpread Positive := by
  obtain ⟨p7,p8,p9,pc⟩ := pos
  have ball (d R : ℕ) (hd : 7 ≤ d) (hr : 0 < R)
      (hp : Comparisons (ballSteps d R)) : Positive (ballSteps d R) := by
    have h := Geometry.ball_admissible d R hr
    refine hp.positive hd h ?_ (lit d _ hd h)
    intro i
    simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)
  refine ⟨ball 7 4 (by decide) (by decide) p7,ball 8 3 (by decide) (by decide) p8,
    ball 9 3 (by decide) (by decide) p9,fun d hd => ?_⟩
  have h := Geometry.cube_admissible d
  refine (pc d hd).positive hd h ?_ (lit d _ hd h)
  intro i
  refine ⟨?_,fun j => ?_⟩
  · exact fun he => by simpa using congrFun he i
  · by_cases hj : j = i <;> simp [hj]

end C710.HKS

namespace C710.Criterion

/-- THM, lines 57–77. The common lattice diagram input is at
450–456, 477–506. The NoBLE price inputs are at 576, 707–738,
749–755, 769–795 and 1577–1592. The six initial weights are proved. -/
theorem main_of_comparisons
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (pos : Main.AllSpread HKS.Comparisons)
    (init : NoBLE.StartPrices) (rates : Continuation.PivotPrices) (rows : NoBLE.RowPrices) :
    claim_main :=
  main_of_prices lit finite nw (HKS.all_comparisons lit pos) init rates rows

end C710.Criterion
