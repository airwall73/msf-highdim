module

public import Insertion.CostOutput
public import Insertion.CostLower

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Both moment comparisons at every order N ≥ 312. -/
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

theorem large_front (j : Fin 6) (n : ℕ) :
    rootEstimate (decay j n*sBound j) (decay j n*dBound j) (closePrice j (n+1))
      (gapPrice j (n+1)) ≤ 7000*decay j n ∧
    directedEstimate (decay j n*sBound j) (decay j n*dBound j) (closePrice j (n+1))
      (gapPrice j (n+1)) (massFloor j n) ≤ 37/500*(7000*decay j n) := by
  obtain ⟨_,ha,hb,_,_,_,_,_,_,_,_,_,hc⟩ := row_ranges j
  obtain ⟨hk,hl⟩ := price_depth j n
  have hn := decay_nn j n
  have hm := mul_le_mul_of_nonneg_right hc hn
  have hs := mul_le_mul_of_nonneg_left ha hn
  have hd := max_le hs (mul_le_mul_of_nonneg_left hb hn)
  unfold rootEstimate directedEstimate rootBill deletedBill insideBill bondBill massFloor
  constructor <;> linarith only [hk,hl,hn,hm,hs,hd]

theorem large_order (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    {n : ℕ} (hn : 310 ≤ n) : TraceAt h.sub j n := by
  apply trace_from_finite h hw hr n
  intro A S _
  obtain ⟨hu,hv⟩ := large_depth h hw hr ha A S n
  obtain ⟨hq⟩ := spread_mass h hw hr A S (n+1)
  obtain ⟨hc,hd⟩ := moment_bounds j hn
  obtain ⟨hx,hy⟩ := large_front j n
  exact ⟨_,_,_,_,_,hu,hv,hq.surface,(mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n:ℝ)+3)).trans hc,
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)+3)).trans hd⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
