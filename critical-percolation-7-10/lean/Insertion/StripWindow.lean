module

public import Insertion.StripMajor

@[expose] public section


/-! M13 (1091–1155, 1556). Restrict the derivative estimate to the
five continuation intervals. Its coefficient vanishes at the start. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams Continuation Witness

def d (j : Fin 6) : ℝ := 20*(Numeric.endpoint j - pTwo)

theorem d_nn (j : Fin 6) : 0 ≤ d j := by
  fin_cases j <;> norm_num [d,Numeric.endpoint,pTwo,width]

theorem alpha_nn : 0 ≤ alpha := by norm_num [alpha]
theorem L_nn : 0 ≤ L := by norm_num [L,alpha]

theorem local_bk (h : (p:ℝ) ≤ 1/2) : Tails.ConnectionBK nnSteps p := by
  intro a b c e
  let F (x y : Point) : Witness.Family := {A | Conn ↑A x y}
  have ht (x y : Point) : hit p (F x y) ≤ (law p).real (connection x y) :=
    measureReal_mono fun _ ⟨_,hA,ho⟩ => extend (fun _ ht => (ho ht).1) hA
  have hs : Tails.separated a b c e ⊆ occurs (Witness.join (F a b) (F c e)) := by
    rintro w ⟨A,B,hd,ha,hb,hu,hv⟩
    exact joined_mem.mpr ⟨A,hu,B,hv,hd,ha,hb⟩
  exact (measureReal_mono hs).trans ((bk h _ _).trans
    (mul_le_mul (ht _ _) (ht _ _) measureReal_nonneg measureReal_nonneg))

theorem row_lo {i : Fin 5} (h : OnRow i p) : StartingPoint.start ≤ p := by
  apply le_trans _ h.1
  change pTwo ≤ (left i:ℝ)
  fin_cases i <;> norm_num [left,Numeric.endpoint,pTwo,width]

theorem row_hi {i : Fin 5} (h : OnRow i p) (s : Segment i p) : F2 p ≤ 5/4 := by
  apply (s p ⟨h.1,le_rfl⟩).1.trans
  fin_cases i <;> norm_num [Continuation.outer]

theorem step_nn (h : StartingPoint.start ≤ p) : 0 ≤ rise p :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr h)

theorem v_step (hp : p < pc nnSteps)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    {n m l : ℕ} {b : ℝ} (hn : n ≤ 4) (hl : 2*m ≤ l) (hb : coeff n (2*m) 0 ≤ b) (x : Point) :
    rise p * V p n l x ≤ d j * (L^n * b) := by
  have hv : rise p ≤ d j := mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) (by norm_num)
  have hc := (ReturnCertificate.green_pos hn _ _).trans hb
  rcases hf with rfl|hf
  · rw [show rise StartingPoint.start = 0 by simp [rise,StartingPoint.start],zero_mul]
    exact mul_nonneg (d_nn _) (mul_nonneg (pow_nonneg L_nn _) hc)
  exact mul_le_mul hv ((v_upper hp hf hn hl x).trans
    (mul_le_mul_of_nonneg_left hb (pow_nonneg L_nn _))) (v_nn _ _ _ _) (d_nn _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
