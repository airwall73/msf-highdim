module

public import C710.Proofs.DeletedStart
public import C710.Proofs.PathCount

@[expose] public section


/-! Nonbacktracking vertex lists with an optional incoming edge, §4.1–4.2. -/
noncomputable section
namespace C710.Directed

open Orbit Numeric Finset NoSquare
open scoped ENNReal

abbrev Cuts := Finset (Sym2 Point)
variable {D : Cuts} {x y z : Point} {p : Option Point} {t : ℝ}

/-- N04, R14, lines 547–551 and 640. The allowed neighbours after deletions. -/
def near (D : Cuts) (x : Point) := (PathCount.neighbors nn x).filter (fun y => s(x,y) ∉ D)

def exits (D : Cuts) (p : Option Point) (x : Point) :=
  (near D x).filter (fun y => some y ≠ p)

theorem mem_near : y ∈ near D x ↔ y-x ∈ nnSteps ∧ s(x,y) ∉ D := by
  rw [near,mem_filter,PathCount.mem_neighbors,graph_adj nn.nonzero nn.symmetric]

theorem reverse (h : y ∈ near D x) : x ∈ near D y := by
  rw [mem_near] at h ⊢
  rw [← neg_sub,Sym2.eq_swap]
  exact ⟨nn.symmetric _ h.1,h.2⟩

@[simp] theorem free : exits D none x = near D x := by simp [exits]
@[simp] theorem restricted : exits D (some z) x = (near D x).erase z := by
  ext y
  simp [exits,and_comm]

theorem full (x : Point) : near ∅ x = steps.image (fun u => u+x) := by
  simp [near,PathCount.neighbors,steps]

theorem degree_bound (D : Cuts) (x : Point) : (near D x).card ≤ 20 := by
  apply (card_filter_le _ _).trans
  rw [PathCount.card_neighbors,nnSteps,degree_eq_count,radius_one_count]

/-- Lists contain each visited site after the initial site. -/
def routes (D : Cuts) : ℕ → Option Point → Point → Point → Finset (List Point)
  | 0, _, x, y => if x = y then {[]} else ∅
  | n+1, p, x, y => (exits D p x).biUnion fun z =>
      (routes D n (some x) z y).image (List.cons z)

theorem route_cons {n : ℕ} {l : List Point} :
    z :: l ∈ routes D (n+1) p x y ↔ z ∈ exits D p x ∧ l ∈ routes D n (some x) z y := by
  simp [routes]

theorem route_card (D : Cuts) (n : ℕ) (p : Option Point) (x y : Point) :
    (routes D (n+1) p x y).card =
      ∑ z ∈ exits D p x, (routes D n (some x) z y).card := by
  rw [routes, card_biUnion]
  · exact sum_congr rfl fun z _ => card_image_of_injective _
      (show Function.Injective (List.cons z) from fun _ _ h => (List.cons.inj h).2)
  intro a _ b _ hab
  apply disjoint_left.mpr
  intro l hl hl'
  obtain ⟨_,_,rfl⟩ := mem_image.mp hl
  obtain ⟨_,_,he⟩ := mem_image.mp hl'
  exact hab (List.cons.inj he.symm).1

theorem card_bound (D : Cuts) (n : ℕ) (p : Option Point) (x y : Point) :
    (routes D (n+1) p x y).card ≤ (exits D p x).card * 19^n := by
  induction n generalizing p x with
  | zero =>
    rw [route_card, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro z _
    simp only [routes,pow_zero]
    split <;> simp
  | succ n ih =>
    rw [route_card, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro z hz
    have hm := reverse (mem_filter.mp hz).1
    apply (ih (some x) z).trans
    rw [restricted,card_erase_of_mem hm,pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (degree_bound D z) 1)

def count (D : Cuts) (n : ℕ) (p : Option Point) (x y : Point) : ℝ :=
  (routes D n p x y).card

theorem count_bound (D : Cuts) (n : ℕ) (p : Option Point) (x y : Point) :
    count D n p x y ≤ 20 * 19^n := by
  unfold count
  cases n with
  | zero => simp only [routes]; split <;> norm_num
  | succ m =>
    have he : (exits D p x).card ≤ 20 := (card_filter_le _ _).trans (degree_bound D x)
    exact_mod_cast (card_bound D m p x y).trans
      (Nat.mul_le_mul he (Nat.pow_le_pow_right (by decide : 0 < 19) (Nat.le_succ m)))

def value (D : Cuts) (t : ℝ) (p : Option Point) (x y : Point) : ℝ :=
  ∑' n, t^n * count D n p x y

def B (D : Cuts) (t : ℝ) (x y : Point) := value D t none x y

def mass (D : Cuts) (t : ℝ) (x y : Point) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal t ^ n * (routes D n none x y).card

theorem major (ht : 0 ≤ t) (D : Cuts) (n : ℕ) (p : Option Point) (x y : Point) :
    t^n * count D n p x y ≤ 20 * (19*t)^n := by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (count_bound D n p x y) (pow_nonneg ht n)).trans_eq
    (by ring)

theorem geom (ht : 0 ≤ t) (hq : t < q) : Summable fun n : ℕ => 20 * (19*t)^n :=
  (summable_geometric_of_lt_one (by positivity : 0 ≤ 19*t)
    (by unfold q v at hq; linarith)).mul_left 20

theorem summable (ht : 0 ≤ t) (hq : t < q) (D : Cuts) (p : Option Point) (x y : Point) :
    Summable fun n => t^n * count D n p x y :=
  Summable.of_nonneg_of_le (by intro n; unfold count; positivity)
    (fun n => major ht D n p x y) (geom ht hq)

theorem mass_eq (ht : 0 ≤ t) (hq : t < q) (D : Cuts) (x y : Point) :
    mass D t x y = ENNReal.ofReal (B D t x y) := by
  rw [B,value,ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold count; positivity)
    (summable ht hq D none x y)]
  simp [mass,ENNReal.ofReal_mul (pow_nonneg ht _),ENNReal.ofReal_pow ht,count]

theorem strip (ht : 0 ≤ t) (hq : t < q) (D : Cuts) (p : Option Point) (x y : Point) :
    value D t p x y = (if x = y then 1 else 0) +
      t * ∑ z ∈ exits D p x, value D t (some x) z y := by
  rw [value,(summable ht hq D p x y).tsum_eq_zero_add]
  congr 1
  · simp only [count,routes]; split <;> simp
  simp only [value]
  rw [← Summable.tsum_finsetSum (fun z _ => summable ht hq D (some x) z y),
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [count,route_card,Nat.cast_sum,pow_succ',← mul_sum,mul_assoc]

theorem split (ht : 0 ≤ t) (hq : t < q) (hz : z ∈ near D x) (y : Point) :
    B D t x y = value D t (some z) x y + t * value D t (some x) z y := by
  rw [B,strip ht hq,strip ht hq D (some z),free,restricted,
    ← sum_erase_add _ _ hz,mul_add,add_assoc]

/-- N04, R14, lines 547–551 and 640. Eliminate both oriented edge states.
The degree in the correction is local, including at the puncture. -/
theorem local_equation (ht : 0 ≤ t) (hq : t < q) (D : Cuts) (x y : Point) :
    (1+((near D x).card-1:ℝ)*t^2) * B D t x y =
      (1-t^2)*(if x = y then 1 else 0) + t * ∑ z ∈ near D x, B D t z y := by
  have he (z) (hz : z ∈ near D x) : B D t z y =
      (1-t^2)*value D t (some x) z y + t*B D t x y := by
    rw [split ht hq (reverse hz),split ht hq hz]
    ring
  have hb := strip ht hq D none x y
  rw [free] at hb
  change B D t x y = _ at hb
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linear_combination (1-t^2)*hb

end C710.Directed
