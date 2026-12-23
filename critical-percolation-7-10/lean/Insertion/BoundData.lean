module

public import Insertion.StripReduction

@[expose] public section


/-! M14–M19, 1558–1575. All the local analytic bounds used below
come from the already checked starting estimates and row windows. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

structure Zone (p : unitInterval) (j : Fin 6) : Prop where
  sub : p < pc nnSteps
  lo : StartingPoint.start ≤ p
  hi : (p:ℝ) ≤ Numeric.endpoint j
  ir : p = StartingPoint.start ∨ F2 p ≤ 5/4
  win : Window p
  zero : Flow.DoublePrices p j
  detour : u0 p ≤ Gate.detourPrice j
  weight : weights p 2 ≤ ENNReal.ofReal (openCap j)

theorem Zone.start : Zone StartingPoint.start 0 :=
  ⟨NoSquare.start_below,le_rfl,by norm_num [StartingPoint.start,Numeric.endpoint],
    .inl rfl,start_window,double_start,Detour.initial,Continuation.checked_shells.columns.weights_le 2⟩

theorem Zone.row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    Zone p i.succ := by
  have hw := row_window h s
  have he : openCap i.succ = Continuation.limits i 2 := by
    fin_cases i <;> norm_num [openCap,Continuation.limits]
  exact ⟨h.2.2,row_lo h,h.2.1,.inr (row_hi h s),hw,double_row h s,
    Detour.on_row h s (local_bk (by linarith [hw.hi])),
    by rw [he]; exact ((s p ⟨h.1,le_rfl⟩).2 2).2⟩

theorem Zone.half (h : Zone p j) : (p:ℝ) ≤ 1/2 := by linarith [h.win.hi]
theorem Zone.rate (h : Zone p j) : (p:ℝ) ≤ 532/10000 := by linarith [h.win.hi]
theorem Zone.rise_le (h : Zone p j) : rise p ≤ d j :=
  mul_le_mul_of_nonneg_left (sub_le_sub h.hi le_rfl) (by norm_num)

theorem Zone.degree_p (h : Zone p j) : z nnSteps p ≤ 1064/1000 := by
  have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
  simp only [z,hd,Nat.cast_ofNat]
  linarith only [h.rate]

theorem z_pos : 0 ≤ z nnSteps p := mul_nonneg (Nat.cast_nonneg _) p.property.1

theorem K_delta (p : unitInterval) (x : Point) : T p x = atom x + puncture p x := by
  by_cases hx : x = 0
  · have h : T p 0 = 1 := by
      change (law p).real (connection 0 0) = 1
      rw [show connection 0 0 = Set.univ from Set.eq_univ_of_forall (fun _ => Reachable.rfl),
        probReal_univ]
    simp [hx,h,puncture,atom]
  simp [puncture,atom,hx]

theorem real_T (p : unitInterval) : positiveTau nnSteps p = Spread.atom 10 + U p := by
  funext x
  change ENNReal.ofReal (T p x) = _
  rw [K_delta,ENNReal.ofReal_add (atom_nn _) (puncture_nn _ _)]
  by_cases hx : x = 0 <;> simp [atom,hx,Spread.atom,U]

abbrev Tau (p : unitInterval) := positiveTau nnSteps p

def reduced (p : unitInterval) (n : ℕ) (x : Point) : ℝ := (convPow (U p) n x).toReal

theorem reduced_nn (p : unitInterval) (n : ℕ) (x : Point) : 0 ≤ reduced p n x :=
  ENNReal.toReal_nonneg

theorem U_T (p : unitInterval) : U p ≤ Tau p := fun x => ENNReal.ofReal_le_ofReal (puncture_le p x)

theorem reduced_eq (hp : p < pc nnSteps) (n : ℕ) :
    convPow (U p) n = fun x => ENNReal.ofReal (reduced p n x) := by
  funext x
  refine (ENNReal.ofReal_toReal (ne_of_lt ?_)).symm
  apply lt_of_le_of_lt (pow_mono (U_T p) n x)
  have he := v_eq hp n 0
  rw [Prefixes.V,show convPow (positiveStep nnSteps) 0 = Spread.atom 10 from rfl,Spread.conv_atom] at he
  rw [Tau,he]
  exact ENNReal.ofReal_lt_top

theorem two_reduced (hp : p < pc nnSteps) (x : Point) :
    conv (U p) (U p) x = ENNReal.ofReal (reduced p 2 x) := by
  rw [← Spread.pow_two,reduced_eq hp]

theorem triple_reduced (hp : p < pc nnSteps) (x : Point) :
    conv (conv (U p) (U p)) (U p) x = ENNReal.ofReal (reduced p 3 x) := by
  rw [← Spread.pow_two,← show convPow (U p) 3 = conv (convPow (U p) 2) (U p) from rfl,
    reduced_eq hp]

end C710.NoBLE.Directed.Spatial.Cut.Strip
