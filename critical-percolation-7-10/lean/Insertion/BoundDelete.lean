module

public import Insertion.BoundFold

@[expose] public section


/-! M14–M16, 1558–1569. To pass from bond to vertex deletion
split a simple path at its visit to the extra deleted vertex.
The extra leg then has the detour price. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open Witness
open scoped Classical

theorem res_reverse (p : unitInterval) (B : Config) (x y : Point) :
    restricted p B x y = restricted p B y x := by
  apply congrArg ((law p).real)
  ext w
  exact ⟨fun h => (show Conn (w \ B) x y from h).symm,
    fun h => (show Conn (w \ B) y x from h).symm⟩

theorem extra_delete (h : Zone p j) (B : Config) (x z b : Point) :
    restricted p B x b ≤ restricted p (touch {z}) x b +
      restricted p B x z * restricted p B z b := by
  have hs : {w : Config | Conn (w \ B) x b} ⊆
      {w | Conn (w \ touch {z}) x b} ∪ occurs (needs (reach B x b) z) := by
    rintro w ⟨a⟩
    obtain ⟨ht,ha⟩ := Tails.witness a
    by_cases hv : Conn (w \ touch {z}) x b
    · exact .inl hv
    refine .inr ⟨_,⟨⟨fun _ he => (ht he).2,ha⟩,?_⟩,fun _ he => ⟨(ht he).1,Set.mem_univ _⟩⟩
    rintro ⟨D,⟨_,hc⟩,hd⟩
    exact hv (extend (fun _ he => ⟨(ht (hd he).1.1).1,(hd he).1.2⟩) hc)
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((prices.line h.half B x b).2 z)))

abbrev bondBlock : Config := (start firstDir).block
abbrev east : Point := edge firstDir

theorem bond_detour (h : Zone p j) : restricted p bondBlock 0 east = u0 p :=
  blocked h.sub firstDir

def bondPair (p : unitInterval) (z : Point) : ℝ :=
  if z = 0 ∨ z = east then 0 else restricted p bondBlock 0 z * restricted p bondBlock z east

theorem bond_nn (p : unitInterval) (z : Point) : 0 ≤ bondPair p z := by
  unfold bondPair
  split
  · exact le_rfl
  exact mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _)

theorem bond_cost (h : Zone p j) (z : Point) :
    bondPair p z ≤ right p firstDir z * left p firstDir z +
      u0 p * (puncture p (z-east)^2 + puncture p (z-0)^2) := by
  rw [bondPair]
  split
  · exact add_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (mul_nonneg measureReal_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rename_i hz
  rw [not_or] at hz
  have ha := extra_delete h bondBlock 0 east z
  have hb := extra_delete h bondBlock east 0 z
  rw [bond_detour h] at ha
  rw [res_reverse p bondBlock east 0,bond_detour h] at hb
  rw [res_reverse p bondBlock z east]
  have ht := mul_le_mul_of_nonneg_right ha (res_nn p bondBlock east z)
  have hu := mul_le_mul_of_nonneg_left hb (res_nn p (touch {east}) 0 z)
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (res_nn p bondBlock east z)
    (restrict_open _ _ (Ne.symm hz.2)) 2) (show 0 ≤ u0 p from measureReal_nonneg)
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul
    (restrict_open p (touch {east}) (Ne.symm hz.1)) (restrict_open p bondBlock (Ne.symm hz.1))
    (res_nn _ _ _ _) (puncture_nn _ _)) (show 0 ≤ u0 p from measureReal_nonneg)
  change _ ≤ restricted p (touch {0}) east z * restricted p (touch {east}) 0 z + _
  linarith only [ht,hu,hv,hw]

end C710.NoBLE.Directed.Spatial.Cut.Strip
