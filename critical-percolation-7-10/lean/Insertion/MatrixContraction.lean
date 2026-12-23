module

public import Insertion.ExactParity

@[expose] public section


/-! M17–M19, lines 1571–1575. Direct contraction for the concrete rows and columns. -/
namespace C710.NoBLE.Finite

noncomputable section
open scoped NNReal
open Finset
def shortRows (m : Mat) := ∀ i, total (m.atFin i) ≤ scale
def contract (m : Mat) := ∀ i, 5 * total (m.atFin i) ≤ scale
def tiny (v : Vec) := total v ≤ 2*scale

def test (m : Inputs) :=
  contract (tr m.B) ∧ contract (tr m.D) ∧ shortRows (tr m.C1) ∧ shortRows (tr m.C2) ∧
  shortRows m.A ∧ shortRows m.Ab ∧ shortRows m.H2 ∧ shortRows m.H3 ∧ tiny m.P ∧ tiny m.I ∧
  tiny m.E ∧ tiny m.hS ∧ tiny m.hE ∧ tiny m.hI

instance (m : Inputs) : Decidable (test m) := by unfold test contract shortRows tiny; infer_instance

theorem test_all : test m0 ∧ test m1 ∧ test m2 ∧ test m3 ∧ test m4 ∧ test m5 := by decide +kernel

def Bounded (v : V) (t : ℝ≥0) := ∀ i, v i ≤ t

variable {v w : V} {a b : ℝ≥0} {M : Mat} {m : Inputs}

theorem Bounded.weaken (hv : Bounded v a) (ha : a ≤ b) : Bounded v b :=
  fun i => (hv i).trans ha

theorem Bounded.plus (hv : Bounded v a) (hw : Bounded w b) : Bounded (v+w) (a+b) :=
  fun i => add_le_add (hv i) (hw i)

theorem Bounded.pair (hv : Bounded v a) (hw : Bounded w b) : dot v w ≤ 3*(a*b) := by
  apply le_trans (sum_le_sum (s := univ) (fun i _ => mul_le_mul' (hv i) (hw i)))
  simp

theorem entries (u : Vec) : ∑ i, vector u i = units (total u) := by
  simp [Fin.sum_univ_three,vector,Vec.atFin,total,units_add]

theorem tiny.bound {u : Vec} (hu : tiny u) : Bounded (vector u) 2 := by
  have hh : (total u:ℝ≥0) ≤ 2 * scale := by unfold tiny at hu; exact_mod_cast hu
  intro i
  apply le_trans (single_le_sum (s := univ) (f := vector u) (fun _ _ => zero_le) (mem_univ i))
  rw [entries,units,div_le_iff₀ (by norm_num [scale] : 0 < (scale:ℝ≥0))]
  exact hh

theorem Bounded.multiply (h : ∀ i, units (total (M.atFin i)) ≤ b)
    (hv : Bounded v a) : Bounded (mv M v) (b*a) := by
  intro i
  unfold mv dot
  apply le_trans (sum_le_sum (s := univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hv j) (show 0 ≤ vector (M.atFin i) j from zero_le)))
  rw [← sum_mul,entries]
  exact mul_le_mul_of_nonneg_right (h i) (zero_le)

theorem Bounded.pass (hv : Bounded v a) (h : shortRows M) : Bounded (mv M v) a := by
  apply Bounded.weaken (b := a) (a := 1*a) _ (one_mul _).le
  apply hv.multiply
  intro i
  rw [units,div_le_iff₀ (by norm_num [scale] : 0 < (scale:ℝ≥0)),one_mul]
  exact_mod_cast h i

theorem Bounded.decay (hv : Bounded v a) (h : contract M) : Bounded (mv M v) (1/5*a) := by
  apply hv.multiply
  intro i
  have hh : 5 * (total (M.atFin i):ℝ≥0) ≤ scale := by exact_mod_cast h i
  rw [units,div_le_iff₀ (by norm_num [scale] : 0 < (scale:ℝ≥0))]
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by norm_num : (0:ℝ≥0) < 5),mul_comm]
  exact hh

end
end C710.NoBLE.Finite
