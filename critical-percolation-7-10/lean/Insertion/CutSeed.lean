module

public import Insertion.CutDirectedZero
public import Insertion.SpatialStart
public import C710.Proofs.FirstGreen
public import C710.Proofs.TriangleBounds

@[expose] public section


/-! M13, line 1556 and N17, lines 655–660. The price for a single
open detour can be obtained by transporting the initial estimate. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Detour
open StartingPoint Triangle C710.Diagrams ReturnCertificate
open scoped ENNReal

theorem two_return :
    conv J (conv J (I 2)) 0 ≤ ENNReal.ofReal (8669/100000) := by
  have hg : ∀ y, 0 ≤ Lace.average nnSteps (coeff 2 0) y := by
    intro y
    rw [average_sum nn.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => (order (by decide : 2*2 < 10)).2 _)
  have he : conv J (I 2) = fun y => ENNReal.ofReal (Lace.average nnSteps (coeff 2 0) y) :=
    funext (average_real (order (by decide : 2*2 < 10)).2)
  rw [he,average_real hg]
  apply ENNReal.ofReal_le_ofReal
  have h : Lace.average nnSteps (coeff 2 0) = fun y => coeff 2 0 y - coeff 1 0 y :=
    funext fun y => by linarith only [equation (n:=1) (by decide) y]
  have hh : Lace.average nnSteps (Lace.average nnSteps (coeff 2 0)) 0 =
      Lace.average nnSteps (coeff 2 0) 0 - Lace.average nnSteps (coeff 1 0) 0 := by
    conv_lhs => rw [h]
    simp only [average_sum nn.finite,sum_sub_distrib,mul_sub]
  have hs := equation (n:=0) (by decide) 0
  rw [Triangle.delta,ite_eq_left rfl] at hs
  linarith only [hh,hs,equation (n:=1) (by decide) 0,first_bound.1,second_bound]

theorem start_pair :
    conv J (convPow (positiveTau nnSteps StartingPoint.start) 2) axis0 ≤
      ENNReal.ofReal (779/10000) := by
  have hh := Prefixes.neighbour StartingPoint.start 2 1 (show axis0 ∈ nnSteps from unit_mem 0)
  rw [Prefixes.next StartingPoint.start 2 1,Prefixes.V,Spread.pow_one] at hh
  rw [hh]
  have ht := pow_mono (f:=positiveTau nnSteps StartingPoint.start)
    (g:=fun y => ENNReal.ofReal alpha * walkGreen y) Squares.spatial_start 2
  rw [pow_scale] at ht
  apply (conv_mono (le_refl J) (conv_mono (le_refl J) ht) 0).trans
  rw [conv_comm J,conv_comm _ (fun y => _ * _),conv_scale,conv_scale,conv_comm _ J,
    conv_comm (convPow walkGreen 2) J]
  apply le_trans (mul_le_mul_right ((conv_mono (le_refl J) (conv_mono (le_refl J)
    (walk_power (by decide : 2*2 < 10))) 0).trans two_return) _)
  rw [← ENNReal.ofReal_pow (by norm_num [alpha]),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num [alpha])

theorem start_tau : tau nnSteps StartingPoint.start axis0 ≤ 56409867/10^9 := by
  have hn : axis0 ≠ 0 := Plaquette.ne_zero firstDir
  have he : W StartingPoint.start 0 0 axis0 ≤ ENNReal.ofReal (56409867/10^9) :=
    (le_iSup₂ (f:=fun t (_ : t ≠ 0) => W StartingPoint.start 0 0 t) axis0 hn).trans
      (Continuation.checked_shells.columns.weights_le 1)
  simp only [W,show ∀ f : PositiveKernel 10, convPow f 0 = Spread.atom 10 from fun _ => rfl,
    Spread.conv_atom_right,positiveTau,show euclidean axis0^2 = 1 from Plaquette.unit_sq firstDir,
    ENNReal.ofReal_one,one_mul] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp he

end Detour

end C710.NoBLE.Directed.Spatial.Cut
