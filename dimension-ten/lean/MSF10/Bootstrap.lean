import MSF10.Fourier

/-! The three bootstrap functionals and the six spatial entries used in the continuation. -/

noncomputable section

namespace MSF10

open MeasureTheory Set
open MSF.Highdim (SpreadWgt spreadLaw spreadOpened spreadCluster)
open WP2 (Site)

/-- The subcritical starting parameter in line 60. -/
def pTwo : ℝ := 16972096665 / 321732209477

/-- The positive lattice step in coordinate `i`. -/
def basisSite (i : Fin dd) : Site dd := Pi.single i 1

/-- The prescribed unit site `e₁`. -/
abbrev eOne : Site dd := basisSite 0

/-- The prescribed unit site `e₂`. -/
abbrev eTwo : Site dd := basisSite 1

/-- End-to-end connectivity with the unoriented bond `{u,v}` removed. -/
def deletedTau (p : ℝ) (u v a b : Site dd) : ℝ :=
  (spreadLaw dd 1).real {ω | Relation.ReflTransGen
    (fun x y => spreadOpened ω p x y ∧ s(x, y) ≠ s(u, v)) a b}

/-- The NoBLE parameter `μₚ` in line 72, using the law with the specified bond vacant. -/
def mu (p : ℝ) : ℝ := p * (1 - deletedTau p 0 eOne 0 eOne)

/-- The coefficient of `μₚ` in the manuscript's bootstrap. -/
def cMu : ℝ := 50131 / 50000

/-- The bootstrap functional in line 72 and Fitzner–van der Hofstad v2, (2.31). -/
def F1 (p : ℝ) : ℝ := 19 * max p (cMu * mu p)

/-- The normalized Fourier supremum in line 53. -/
def F2 (p : ℝ) : ℝ :=
  alpha⁻¹ * sSup ((fun k => (1 - stepSymbol k) * fourierReal (tau p) k) '' torusBox)

/-- The supremum over all nonzero lattice sites. -/
def offOriginSup (f : Site dd → ℝ) : ℝ := sSup (f '' ({0}ᶜ : Set (Site dd)))

/-- The six weighted entries in the order of lines 57–58. -/
def box (p : ℝ) : Fin 6 → ℝ :=
  ![W p 1 6 0, offOriginSup (W p 0 0), offOriginSup (W p 1 0),
    offOriginSup (W p 1 1), offOriginSup (W p 1 2), offOriginSup (W p 1 3)]

/-- The six slots of Fitzner–van der Hofstad v2, (2.33)–(2.35), in manuscript box order.
Each slot is divided by its fixed positive normalization `c i` before taking the maximum. -/
def F3 (p : ℝ) (c : Fin 6 → ℝ) : ℝ :=
  let supFar (f : Site dd → ℝ) := sSup (f '' {x | 1 < normsq x})
  let slots : Fin 6 → ℝ := ![W p 1 6 0, supFar (W p 0 0), supFar (W p 1 0),
    supFar (W p 1 1), supFar (W p 1 2), supFar (W p 1 3)]
  sSup (Set.range (fun i => slots i / c i))

end MSF10
