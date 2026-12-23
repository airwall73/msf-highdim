module

public import Insertion.SharpDelay
public import Insertion.OrbitTransfer
public import Insertion.DerivativeBudget

@[expose] public section


/-! N25–N28, P04 and P11–P15. Exact rational orbit prices
for all six slots, lines 691–705, 733–746, 769–792. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit ReturnCertificate.Sharp
open NoBLE.Finite (val)

variable {n t : ℕ} {x : Point} {a : ℝ}

theorem evenPrice (hn : n ≤ 4) (ht : 2*t ≤ 10) (ha : high n (2*t) ≤ a) :
    cost n (2*t) 0 ≤ a := by
  rw [even_cost]
  exact (interval n (2*t) hn ht).2.trans ha

theorem oddPrice (hn : n ≤ 4) (ht : 2*(t+1) ≤ 10) (ha : 0 ≤ a)
    (hb : high n (2*t)*high n (2*(t+1)) ≤ a^2) :
    cost n (2*t+1) 0 ≤ a := by
  have hu := (interval n (2*t) hn (by omega)).2
  have hv := (interval n (2*(t+1)) hn ht).2
  exact (odd_cost (by omega) t).trans ((Real.sqrt_le_iff).mpr
    ⟨ha,(mul_le_mul hu hv (even_nonneg _ _) ((even_nonneg _ _).trans hu)).trans hb⟩)

theorem otherPrice (hn : 1 ≤ n) (hu : n ≤ 4) (ht : 2*t ≤ 10) (ha : 0 ≤ a)
    (he : cost n (t+1) 0 ≤ a) (hb : high n (2*t)*energyCap n ≤ a^2)
    (hx : x ≠ 0) : cost n t x ≤ a := by
  by_cases hh : x ∈ nnSteps
  · rw [neighbour_cost _ _ hh]; exact he
  have h := (interval n (2*t) hu ht).2
  have h0 : 0 ≤ energy n x := by
    apply MeasureTheory.integral_nonneg
    intro k
    have hd : 0 ≤ density n k := pow_nonneg (inv_nonneg.mpr
      (sub_nonneg.mpr ((le_abs_self _).trans (Symbol.step_abs_le nn.finite ⟨_,unit_mem 0⟩ k)))) _
    exact mul_nonneg hd (sq_nonneg _)
  exact (cost_le (by omega) t x).trans ((Real.sqrt_le_iff).mpr
    ⟨ha,(mul_le_mul h (energy_ceiling hn hu hx hh) h0 ((even_nonneg _ _).trans h)).trans hb⟩)

theorem mixedPrice (ht : 2*t ≤ 10) (ha : 0 ≤ a)
    (he : cost 2 (t+1) 0 ≤ a) (hb : high 1 (2*t)*energyCap 3 ≤ a^2)
    (hx : x ≠ 0) : cost 2 t x ≤ a := by
  by_cases hh : x ∈ nnSteps
  · rw [neighbour_cost _ _ hh]; exact he
  have h := (interval 1 (2*t) (by decide) ht).2
  have h0 : 0 ≤ energy 3 x := by
    apply MeasureTheory.integral_nonneg
    intro k
    have hd : 0 ≤ density 3 k := pow_nonneg (inv_nonneg.mpr
      (sub_nonneg.mpr ((le_abs_self _).trans (Symbol.step_abs_le nn.finite ⟨_,unit_mem 0⟩ k)))) _
    exact mul_nonneg hd (sq_nonneg _)
  exact (transfer_cost t x).trans ((Real.sqrt_le_iff).mpr ⟨ha,
    (mul_le_mul h (energy_ceiling (by decide) (by decide) hx hh) h0
      ((even_nonneg _ _).trans h)).trans hb⟩)

theorem c260 : cost 2 6 0 ≤ val 5469994910802493 :=
  evenPrice (n := 2) (t := 3) (by decide) (by decide) (by norm_num [high,val])

theorem c270 : cost 2 7 0 ≤ val 3499420862239494 :=
  oddPrice (n := 2) (t := 3) (by decide) (by decide) (nnval _) (by norm_num [high,val])

theorem c360 : cost 3 6 0 ≤ val 17685755734233365 :=
  evenPrice (n := 3) (t := 3) (by decide) (by decide) (by norm_num [high,val])

theorem c370 : cost 3 7 0 ≤ val 12731117488482362 :=
  oddPrice (n := 3) (t := 3) (by decide) (by decide) (nnval _) (by norm_num [high,val])

theorem c470 : cost 4 7 0 ≤ val 80551926944055930 :=
  oddPrice (n := 4) (t := 3) (by decide) (by decide) (nnval _) (by norm_num [high,val])

theorem c480 : cost 4 8 0 ≤ val 66976881181319490 :=
  evenPrice (n := 4) (t := 4) (by decide) (by decide) (by norm_num [high,val])

theorem c101 (hx : x ≠ 0) : cost 1 0 x ≤ val 251175647308495786 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 1) (t := 0) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c111 (hx : x ≠ 0) : cost 1 1 x ≤ val 59543747888261072 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (evenPrice (n := 1) (t := 1) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c201 (hx : x ≠ 0) : cost 2 0 x ≤ val 322969260215502729 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 2) (t := 0) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c211 (hx : x ≠ 0) : cost 2 1 x ≤ val 86519986463846778 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (evenPrice (n := 2) (t := 1) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c311 (hx : x ≠ 0) : cost 3 1 x ≤ val 156503214260054049 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (evenPrice (n := 3) (t := 1) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c321 (hx : x ≠ 0) : cost 3 2 x ≤ val 82041038807872073 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 3) (t := 1) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c301 (hx : x ≠ 0) : cost 3 0 x ≤ val 485833455098811305 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 3) (t := 0) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c411 (hx : x ≠ 0) : cost 4 1 x ≤ val 391946327549163539 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (evenPrice (n := 4) (t := 1) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c421 (hx : x ≠ 0) : cost 4 2 x ≤ val 254659369502965953 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 4) (t := 1) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c221 (hx : x ≠ 0) : cost 2 2 x ≤ val 38836308505037686 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 2) (t := 1) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c431 (hx : x ≠ 0) : cost 4 3 x ≤ val 174237588884028091 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (evenPrice (n := 4) (t := 2) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c231 (hx : x ≠ 0) : cost 2 3 x ≤ val 18276708903801996 :=
  mixedPrice (by decide) (nnval _)
    (evenPrice (n := 2) (t := 2) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c331 (hx : x ≠ 0) : cost 3 3 x ≤ val 43006989220621565 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (evenPrice (n := 3) (t := 2) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c441 (hx : x ≠ 0) : cost 4 4 x ≤ val 144874129406115776 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 4) (t := 2) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c241 (hx : x ≠ 0) : cost 2 4 x ≤ val 11692496514893443 :=
  mixedPrice (by decide) (nnval _)
    (oddPrice (n := 2) (t := 2) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c341 (hx : x ≠ 0) : cost 3 4 x ≤ val 29561789955585090 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (oddPrice (n := 3) (t := 2) (by decide) (by decide) (nnval _) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem c451 (hx : x ≠ 0) : cost 4 5 x ≤ val 126278701559926102 :=
  otherPrice (by decide) (by decide) (by decide) (nnval _)
    (evenPrice (n := 4) (t := 3) (by decide) (by decide) (by norm_num [high,val]))
    (by norm_num [high,energyCap,val]) hx

theorem orbit_inputs : OrbitInputs := by
  intro i n l x h
  cases h with
  | root => exact ⟨c260,c270,c360,c370,c470,c480⟩
  | single hx => exact ⟨c101 hx,c111 hx,c201 hx,c211 hx,c311 hx,c321 hx⟩
  | double l hx =>
    fin_cases l
    · exact ⟨c201 hx,c211 hx,c301 hx,c311 hx,c411 hx,c421 hx⟩
    · exact ⟨c211 hx,c221 hx,c311 hx,c321 hx,c421 hx,c431 hx⟩
    · exact ⟨c221 hx,c231 hx,c321 hx,c331 hx,c431 hx,c441 hx⟩
    · exact ⟨c231 hx,c241 hx,c331 hx,c341 hx,c441 hx,c451 hx⟩

end C710.Continuation.Derivative
