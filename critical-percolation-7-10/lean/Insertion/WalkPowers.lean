module

public import Insertion.Deleted

@[expose] public section


/-! R14–R16. Domination and finiteness of the punctured matrix powers. -/
noncomputable section
namespace C710.Punctured

open Orbit Numeric C710.Directed Triangle StartingPoint Finset Diagrams Filter Topology
open scoped ENNReal

variable {x y : Point} {n : ℕ}

theorem route_subset (D : Cuts) (n : ℕ) (p : Option Point) (x y : Point) :
    routes D n p x y ⊆ routes ∅ n p x y := by
  induction n generalizing x p with
  | zero => simp only [routes]; exact Subset.rfl
  | succ n ih =>
    rw [routes,routes]
    intro l hl
    obtain ⟨z,hz,hl⟩ := mem_biUnion.mp hl
    have hu : z ∈ exits ∅ p x := by
      simp only [exits,near,mem_filter] at hz ⊢
      exact ⟨⟨hz.1.1,notMem_empty _⟩,hz.2⟩
    exact mem_biUnion.mpr ⟨z,hu,image_mono (List.cons z) (ih (some x) z) hl⟩

theorem walk_le (x y : Point) :
    walk x y ≤ ENNReal.ofReal alpha * walkGreen (y-x) := by
  rw [← walk_eq,← Directed.endpoint]
  exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right
    (Nat.cast_le.mpr (card_le_card (route_subset cut i none x y))) _

/-- Right column at e₁ of the nonnegative matrix powers. -/
def column : ℕ → Point → ℝ≥0∞
  | 0, x => if x = neighbour then 1 else 0
  | n+1, x => ∑' z, walk x z * column n z

def U (n : ℕ) (x : Point) := (column n x).toReal

def F (n : ℕ) (y x : Point) := alpha^n * coeff n 0 (y-x)

theorem column_one (x : Point) : column 1 x = walk x neighbour := by simp [column]

theorem column_three : column 3 0 = cubeEntry walk := by
  rw [column,cubeEntry]
  refine tsum_congr fun x => ?_
  rw [column,← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by rw [column_one,mul_assoc]

theorem ha : 0 < alpha := by norm_num [alpha]

theorem dom (n : ℕ) (x : Point) :
    column n x ≤ ENNReal.ofReal alpha ^ n * convPow walkGreen n (neighbour-x) := by
  induction n generalizing x with
  | zero => simp [column,convPow,sub_eq_zero,eq_comm]
  | succ n ih =>
    rw [column,convPow,conv_comm,conv,← (Equiv.subRight x).tsum_eq
      (fun z => walkGreen z * convPow walkGreen n (neighbour-x-z)),← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    apply (mul_le_mul' (walk_le x z) (ih z)).trans_eq
    simp only [Equiv.subRight_apply,show neighbour-x-(z-x) = neighbour-z by abel,pow_succ]
    ring

theorem column_bound (hn : n ≤ 4) (x : Point) :
    column n x ≤ ENNReal.ofReal (F n neighbour x) := by
  rw [F,ENNReal.ofReal_mul (pow_nonneg ha.le n),ENNReal.ofReal_pow ha.le]
  exact (dom n x).trans (mul_le_mul_right (walk_power (by omega : 2*n < 10) _) _)

theorem finite (hn : n ≤ 4) (x : Point) : column n x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (column_bound hn x)

theorem walk_finite (x y : Point) : walk x y ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (walk_le x y)
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  exact (Criterion.green_eq nn (Criterion.walk_input (by decide) nn) (y-x)).1

theorem B_limit (x y : Point) :
    Tendsto (fun t => B cut t x y) (𝓝[<] q) (𝓝 (walk x y).toReal) := by
  have hh := at_q cut x y
  rw [walk_eq] at hh
  refine ((ENNReal.tendsto_toReal (walk_finite x y)).comp hh).congr' ?_
  filter_upwards [Directed.left] with t h
  simp only [Function.comp_apply,mass_eq h.1 h.2]
  have ht := h.1
  exact ENNReal.toReal_ofReal (tsum_nonneg fun n => by unfold count; positivity)

/-- R14, line 640. Take the local degree equation through the endpoint. -/
theorem edge_eq (x y : Point) :
    (1+((near cut x).card-1:ℝ)*q^2)*(walk x y).toReal =
      (1-q^2)*(if x = y then 1 else 0) +
      q * ∑ z ∈ near cut x, (walk z y).toReal := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] q) (𝓝 q) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique ((((ht.pow 2).const_mul _).const_add _).mul (B_limit x y))
  have hs := tendsto_finsetSum (near cut x) (fun z _ => B_limit z y)
  apply Tendsto.congr' _ ((((ht.pow 2).const_sub _).mul_const _).add (ht.mul hs))
  exact Directed.left.mono fun _ h => (local_equation h.1 h.2 cut x y).symm

theorem column_sum (hn : n+1 ≤ 4) (x : Point) :
    HasSum (fun z => (walk x z).toReal * U n z) (U (n+1) x) := by
  have hh := finite hn x
  rw [column] at hh
  have hu := ENNReal.hasSum_toReal hh
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hh)] at hu
  simpa only [U,column,ENNReal.toReal_mul] using hu

/-- R14–R16, lines 640–644. Apply the same local inverse to each
successive column. The nonnegative majorant justifies all exchanges. -/
theorem power_eq (hn : n+1 ≤ 4) (x : Point) :
    (1+((near cut x).card-1:ℝ)*q^2)*U (n+1) x =
      (1-q^2)*U n x + q * ∑ z ∈ near cut x, U (n+1) z := by
  apply ((column_sum hn x).mul_left _).unique
  have hd : HasSum (fun y => if x = y then U n y else 0) (U n x) := by
    apply (hasSum_ite_eq x (U n x)).congr_fun
    intro y
    by_cases he : x = y
    · subst y; simp
    simp [he,Ne.symm he]
  have hs := hasSum_sum (s := near cut x) fun z _ => column_sum hn z
  apply ((hd.mul_left (1-q^2)).add (hs.mul_left q)).congr_fun
  intro y
  rw [← sum_mul,← mul_assoc,edge_eq]
  split <;> ring

end C710.Punctured
