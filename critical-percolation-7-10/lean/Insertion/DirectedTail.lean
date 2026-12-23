module

public import Insertion.DirectedBlocks

@[expose] public section


/-! N29, lines 749–750, 1577–1584. The geometric conversion uses the
absolute row sum of Π. Its price is q = 20 p I / (1−μ). -/
noncomputable section
namespace C710.NoBLE.Directed
open Orbit Numeric Finset Filter Topology

variable {p : unitInterval} {k : Wave} {b : Blocks} {q : ℝ}

def mass (v : Vec) := ∑ i, ‖v i‖

theorem mass_pos (u : Vec) : 0 ≤ mass u := by unfold mass; positivity

theorem dot_le (u v : Vec) : ‖dot u v‖ ≤ mass u * ‖v‖ := by
  unfold dot mass
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)

theorem contraction (hp : p < pc nnSteps) (hq : 0 ≤ q)
    (hb : ∀ i, mass (b.pi i) ≤ (1-mu p)*q) (k : Wave) (v : Vec) :
    ‖transfer p k b v‖ ≤ q * ‖v‖ := by
  obtain ⟨hl,hu⟩ := mu_range hp
  have hd : 0 < 1 - mu p^2 := by nlinarith
  have hd' : ‖1-(mu p:ℂ)^2‖ = 1 - mu p^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have he (i) := (dot_le (b.pi i) v).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ q * ‖v‖)).mpr
  intro i
  rw [transfer,invert,norm_div,hd',div_le_iff₀ hd]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,unit,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,
    norm_neg,norm_neg]
  exact (add_le_add (he i) (mul_le_mul_of_nonneg_left (he (rev i)) hl)).trans_eq (by ring)

theorem geometric (hp : p < pc nnSteps) (hq : 0 ≤ q)
    (hb : ∀ i, mass (b.pi i) ≤ (1-mu p)*q) (k : Wave) (v : Vec) (n : ℕ) :
    ‖block p k b n v‖ ≤ mass (source p b) * ‖v‖ * q^n := by
  have he : ‖(transfer p k b)^[n] v‖ ≤ ‖v‖ * q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((contraction hp hq hb k _).trans (mul_le_mul_of_nonneg_left ih hq)).trans_eq
        (by ring)
  rw [mul_assoc]
  exact (dot_le _ _).trans (mul_le_mul_of_nonneg_left he (mass_pos _))

/-- Conversion formulas (D.15)–(D.19) for the two spatial order arrays.
The series is indexed by the number of occurrences of Π. -/
structure Conversion (p : unitInterval) (B : Wave → Blocks) (q : ℝ) (u v : Orders) : Prop where
  nonneg : 0 ≤ q
  small : q < 1
  bound : ∀ k i, mass ((B k).pi i) ≤ (1-mu p)*q
  numerator : ∀ k i, fourier (u i) k = phi p k (B k) i
  denominator : ∀ k i, fourier (v i) k = den p k (B k) i

theorem truncations {B : Wave → Blocks} {u v : Orders} (hp : p < pc nnSteps)
    (h : ∀ k, Equations p k (B k)) (c : Conversion p B q u v) :
    Truncations p u v (fun n => q^n) := by
  intro k
  let A := mass (source p (B k)) * ‖incoming p k‖
  have ha : 0 ≤ A := mul_nonneg (mass_pos _) (norm_nonneg _)
  refine ⟨A,fun n => ?_⟩
  have hs := (hasSum_geometric_of_lt_one c.nonneg c.small).summable
  have ht : q^n ≤ (∑' i, q^i) - ∑ i ∈ range n, q^i := by
    rw [le_sub_iff_add_le,add_comm,← sum_range_succ]
    exact hs.sum_le_tsum _ fun i _ => pow_nonneg c.nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left ht ha)
  cases n with
  | zero => simp [ha]
  | succ n =>
    simp only [c.numerator,c.denominator,(h k).telescope hp]
    exact geometric hp c.nonneg (c.bound k) k _ _

end C710.NoBLE.Directed
