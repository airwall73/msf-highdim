module

public import Insertion.WalkPowers

@[expose] public section


/-! The free inverse on sequences that vanish under walk averaging. -/
noncomputable section
namespace C710.Punctured

open Orbit Finset Filter Topology C710.Directed Triangle

abbrev Column := Point → ℝ

def mean : Module.End ℝ Column where
  toFun f x := (20:ℝ)⁻¹ * ∑ z ∈ near ∅ x, f z
  map_add' f g := by ext x; simp [sum_add_distrib,mul_add]
  map_smul' c f := by ext x; simp [← mul_sum,mul_left_comm]

theorem mean_eq (f : Column) (x : Point) :
    mean f x = (20:ℝ)⁻¹ * ∑ z ∈ near ∅ x, f z := rfl

def L : Module.End ℝ Column := alpha⁻¹ • (1-mean)

theorem L_eq (f : Column) (x : Point) :
    L f x = alpha⁻¹ * (f x - (20:ℝ)⁻¹ * ∑ z ∈ near ∅ x, f z) := rfl

def Dies (f : Column) := ∀ x, Tendsto (fun m : ℕ => (mean^m) f x) atTop (𝓝 0)

variable {f g : Column} {n : ℕ}

theorem Dies.sub (hf : Dies f) (hg : Dies g) : Dies (f-g) := by
  intro x
  simp only [map_sub,Pi.sub_apply]
  simpa only [sub_zero] using (hf x).sub (hg x)

theorem Dies.add (hf : Dies f) (hg : Dies g) : Dies (f+g) := by
  intro x
  simp only [map_add,Pi.add_apply]
  simpa only [add_zero] using (hf x).add (hg x)

theorem Dies.scale (hf : Dies f) (r : ℝ) : Dies (r • f) := by
  intro x
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  simpa only [mul_zero] using (hf x).const_mul r

theorem mean_mono (h : f ≤ g) (k : ℕ) : (mean^k) f ≤ (mean^k) g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ']
    intro x
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun z _ => ih z)) (by norm_num : 0 ≤ (20:ℝ)⁻¹)

theorem unique (hf : Dies f) (hg : Dies g) (h : L f = L g) : f = g := by
  have hz : mean (f-g) = f-g := by
    have hh : L (f-g) = 0 := by rw [map_sub,h,sub_self]
    ext x
    have he := congrFun hh x
    change alpha⁻¹ * ((f-g) x - mean (f-g) x) = 0 at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (inv_ne_zero ha.ne'))).symm
  have hi (m : ℕ) : (mean^m) (f-g) = f-g := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Module.End.mul_apply,ih,hz]
  apply sub_eq_zero.mp
  ext x
  exact tendsto_nhds_unique tendsto_const_nhds
    (((hf.sub hg) x).congr fun m => congrFun (hi m) x)

theorem F_advance (hn : n ≤ 4) (m : ℕ) (x y : Point) :
    (mean^m) (F n y) x = alpha^n * coeff n m (y-x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,mean_eq,ReturnCertificate.advance hn,avg]
    simp only [ih,← mul_sum]
    ring

theorem F_dies (hn : n ≤ 4) (y : Point) : Dies (F n y) := by
  intro x
  simp only [F_advance hn]
  simpa using (ReturnCertificate.decay hn (y-x)).const_mul (alpha^n)

theorem U_dies (hn : n ≤ 4) : Dies (U n) := by
  have h0 : (0:Column) ≤ U n := fun _ => ENNReal.toReal_nonneg
  have h1 : U n ≤ F n neighbour := by
    intro x
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (column_bound hn x)
    unfold F at he
    rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg ha.le _) (ReturnCertificate.green_pos hn _ _))] at he
    exact he
  intro x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (F_dies hn neighbour x)
  · intro m
    simpa using mean_mono h0 m x
  exact fun m => mean_mono h1 m x

/-- R14–R16, lines 640–644. The free columns satisfy the inverse
equation, and the preceding uniqueness argument fixes its solution. -/
theorem lower_F (hn : n+1 ≤ 4) (y : Point) : L (F (n+1) y) = F n y := by
  ext x
  change alpha⁻¹ * (F (n+1) y x - (mean^1) (F (n+1) y) x) = _
  rw [F_advance hn,show (1:ℕ) = 0+1 by rfl,recursion hn]
  unfold F
  have h := ha.ne'
  field_simp
  ring

theorem F_zero (x y : Point) : F 0 y x = if x = y then 1 else 0 := by
  simp [F,delta,sub_eq_zero,eq_comm]

theorem U_zero : U 0 = F 0 neighbour := by
  ext x
  rw [F_zero,U,column]
  split <;> simp

end C710.Punctured
