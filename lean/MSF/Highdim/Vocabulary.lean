import Mathlib
import MSF.ModelChecks

/-! This file contains a verbatim subset of the older library's vocabulary, copied
so that this repository stands alone. The supporting lemmas are also copied verbatim. -/

noncomputable section
namespace WP2
open MeasureTheory Set Filter
open scoped BigOperators Classical

abbrev Site (d : ℕ) := Fin d → ℤ
abbrev Bond (d : ℕ) := Site d × Fin d
abbrev Wgt (d : ℕ) := Bond d → unitInterval

def law (d : ℕ) : Measure (Wgt d) :=
  Measure.infinitePi (fun _ : Bond d => (volume : Measure unitInterval))

def prob {d : ℕ} (e : Set (Wgt d)) : ℝ := ((law d) e).toReal

def step {d : ℕ} (x : Site d) (i : Fin d) : Site d :=
  fun j => x j + if j = i then 1 else 0

def adj {d : ℕ} (x y : Site d) : Prop :=
  (∃ i, step x i = y) ∨ ∃ i, step y i = x

def weight {d : ℕ} (ω : Wgt d) (x y : Site d) : ℝ := by
  classical
  exact if h : ∃ i, step x i = y then (ω (x, h.choose) : ℝ)
    else if h' : ∃ i, step y i = x then (ω (y, h'.choose) : ℝ) else 0

def opened {d : ℕ} (ω : Wgt d) (p : ℝ) (x y : Site d) : Prop :=
  adj x y ∧ weight ω x y ≤ p

def rad {d : ℕ} (x : Site d) : ℕ := Finset.univ.sup (fun i => (x i).natAbs)
def box {d : ℕ} (x : Site d) (R : ℕ) : Set (Site d) := {y | rad (y-x) ≤ R}
def bd {d : ℕ} (x : Site d) (R : ℕ) : Set (Site d) := {y | rad (y-x) = R}

structure Walk (d : ℕ) where
  len : ℕ
  atSite : ℕ → Site d

def Walk.inside {d : ℕ} (P : Walk d) (D : Set (Site d))
    (ok : Site d → Site d → Prop) : Prop :=
  (∀ i ≤ P.len, P.atSite i ∈ D) ∧
    ∀ i < P.len, adj (P.atSite i) (P.atSite (i+1)) ∧ ok (P.atSite i) (P.atSite (i+1))

def sameBond {d : ℕ} (x y u v : Site d) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

def connected {d : ℕ} (D : Set (Site d)) (ok : Site d → Site d → Prop)
    (x y : Site d) : Prop :=
  ∃ P : Walk d, P.atSite 0 = x ∧ P.atSite P.len = y ∧ P.inside D ok

def cluster {d : ℕ} (ω : Wgt d) (p : ℝ) (D : Set (Site d)) (x : Site d) :=
  {y | connected D (opened ω p) x y}

def twoPoint {d : ℕ} (D : Set (Site d)) (p : ℝ) (x y : Site d) : ℝ :=
  prob {ω | y ∈ cluster ω p D x}

def pc (d : ℕ) : ℝ :=
  sInf {p ∈ Set.Icc (0 : ℝ) 1 | 0 < prob {ω : Wgt d | (cluster ω p univ 0).Infinite}}

/-- Delete the tested bond before looking for a competing route. -/
def alternative {d : ℕ} (ω : Wgt d) (x y u v : Site d) : Prop :=
  opened ω (weight ω x y) u v ∧ ¬ sameBond x y u v

def forest {d : ℕ} (ω : Wgt d) (x y : Site d) : Prop :=
  adj x y ∧ ¬ connected univ (alternative ω x y) x y

def wired {d : ℕ} (ω : Wgt d) (x y : Site d) : Prop :=
  forest ω x y ∧
    ¬ (({v | connected univ (alternative ω x y) x v} : Set (Site d)).Infinite ∧
       ({v | connected univ (alternative ω x y) y v} : Set (Site d)).Infinite)

/-- On the null event of ties use any minimizer. On exhaustion repeat the root. -/
def nextEdge {d : ℕ} (ω : Wgt d) (D seen : Set (Site d)) (u : Site d) :
    Site d × Site d := by
  classical
  let eligible := fun e : Site d × Site d =>
    e.1 ∈ seen ∧ e.2 ∈ D ∧ e.2 ∉ seen ∧ adj e.1 e.2
  exact if h : ∃ e, eligible e ∧ ∀ e', eligible e' → weight ω e.1 e.2 ≤ weight ω e'.1 e'.2
    then h.choose else (u,u)

def visited {d : ℕ} (ω : Wgt d) (D : Set (Site d)) (u : Site d) : ℕ → Set (Site d)
  | 0 => {u}
  | n+1 => let s := visited ω D u n
           insert (nextEdge ω D s u).2 s

def primEdge {d : ℕ} (ω : Wgt d) (D : Set (Site d)) (u : Site d) (n : ℕ) :=
  nextEdge ω D (visited ω D u n) u

def primAt {d : ℕ} (ω : Wgt d) (D : Set (Site d)) (u : Site d) : ℕ → Site d
  | 0 => u
  | n+1 => (primEdge ω D u n).2

def invasion {d : ℕ} (ω : Wgt d) (u : Site d) : Set (Site d) :=
  Set.range (primAt ω univ u)

def invasionBonds {d : ℕ} (ω : Wgt d) (u : Site d) : Set (Bond d) :=
  {e | ∃ n, let a := primEdge ω univ u n; sameBond a.1 a.2 e.1 (step e.1 e.2)}

def g (d : ℕ) (x : Site d) := prob {ω | x ∈ invasion ω 0}
def tau (d : ℕ) (x : Site d) := prob {ω | connected univ (forest ω) 0 x}
def k {d : ℕ} (x : Site d) : ℝ := (1 + (rad x : ℝ)) ^ (2 - (d : ℝ))
def w {d : ℕ} (x : Site d) : ℝ := (1 + (rad x : ℝ)) ^ (-2 : ℤ)

def m (d : ℕ) (lam : ℝ) (x : Site d) := prob {ω : Wgt d |
  x ≠ 0 ∧ ∃ n, let e := primEdge ω univ 0 n; e.2 = x ∧ pc d + lam * w x < weight ω e.1 e.2}

open scoped Classical

def latticeConv {d : ℕ} (u v : Site d → ℝ) (x : Site d) : ℝ :=
  ∑' y : Site d, u (x - y) * v y

/-- The lattice kernel has quadratic mass on every finite row of radius less than R. -/
theorem lattice_kernel_row_mass {d : ℕ} (hd : 1 ≤ d) (x : Site d) (S : Finset (Site d))
    (R : ℕ) (hR : ∀ y ∈ S, rad (x - y) < R) :
    ∑ y ∈ S, k (x - y) ≤ (2 * d * 2 ^ (d - 1) : ℕ) * (R : ℝ) ^ 2 := by
  classical
  let B (t : ℕ) := Fintype.piFinset fun i : Fin d => Finset.Icc (x i - t) (x i + t)
  have memB (t : ℕ) (y : Site d) : y ∈ B t ↔ rad (x - y) ≤ t := by
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, rad, Finset.sup_le_iff,
      Finset.mem_univ, true_implies, Pi.sub_apply]
    apply forall_congr' fun i => ?_
    omega
  have cardB (t : ℕ) : (B t).card = (2 * t + 1) ^ d := by
    simp only [B, Fintype.card_piFinset, Int.card_Icc]
    have h (i : Fin d) : (x i + (t : ℤ) + 1 - (x i - t)).toNat = 2 * t + 1 := by omega
    simp [h]
  let layer (t : ℕ) := S.filter fun y => rad (x - y) = t
  have layer_le (t : ℕ) : (layer t).card ≤ 2 * d * (2 * (1 + t)) ^ (d - 1) := by
    cases t with
    | zero =>
      have hincl : layer 0 ⊆ B 0 := fun y hy =>
        (memB 0 y).2 (Finset.mem_filter.mp hy).2.le
      have h := (Finset.card_le_card hincl).trans_eq (cardB 0)
      simp at h
      exact h.trans (show 0 < 2 * d * (2 * (1 + 0)) ^ (d - 1) by positivity)
    | succ n =>
      have hmono : B n ⊆ B (n + 1) := fun y hy =>
        (memB _ y).2 (((memB _ y).1 hy).trans n.le_succ)
      have hincl : layer (n + 1) ⊆ B (n + 1) \ B n := by
        intro y hy
        have he := (Finset.mem_filter.mp hy).2
        exact Finset.mem_sdiff.mpr ⟨(memB _ y).2 he.le, fun hy' => by
          have := (memB _ y).1 hy'; omega⟩
      have h := Finset.card_le_card hincl
      rw [Finset.card_sdiff_of_subset hmono, cardB, cardB] at h
      have hdiff : (2 * (n + 1) + 1) ^ d - (2 * n + 1) ^ d ≤
          2 * d * (2 * n + 3) ^ (d - 1) := by
        grind [abs_pow_sub_pow_le (α := ℤ) (2 * n + 3) (2 * n + 1) d]
      exact (h.trans hdiff).trans (by gcongr; omega)
  let A := 2 * d * 2 ^ (d - 1)
  let f (t : ℕ) := (1 + (t : ℝ)) ^ (2 - (d : ℝ))
  have hbound (t : ℕ) : (layer t).card * f t ≤ (A : ℝ) * (1 + t) := by
    have hc : (layer t).card ≤ A * (1 + t) ^ (d - 1) := by
      simpa [A, mul_pow, mul_assoc] using layer_le t
    calc
      (layer t).card * f t ≤ ((A * (1 + t) ^ (d - 1) : ℕ) : ℝ) * f t := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.rpow_nonneg (by positivity) _)
      _ = (A : ℝ) * (1 + t) := by
        dsimp only [f]
        push_cast
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity),
          Nat.cast_sub hd]
        norm_num
  have hm (y : Site d) (hy : y ∈ S) : rad (x - y) ∈ Finset.range R :=
    Finset.mem_range.mpr (hR y hy)
  calc
    ∑ y ∈ S, k (x - y) = ∑ t ∈ Finset.range R, (layer t).card * f t := by
      simpa [layer, f, k] using (Finset.sum_fiberwise_of_maps_to' hm f).symm
    _ ≤ ∑ t ∈ Finset.range R, (A : ℝ) * R := by
      refine Finset.sum_le_sum fun t ht => (hbound t).trans ?_
      gcongr
      exact_mod_cast (show 1 + t ≤ R by have := Finset.mem_range.mp ht; omega)
    _ = _ := by simp [A, sq]; ring

end WP2

namespace WP2.ModelChecks
open MeasureTheory Set
open scoped Classical NNReal BigOperators

variable {d : ℕ}

theorem rad_le_iff (x : Site d) (R : ℕ) : rad x ≤ R ↔ ∀ i, (x i).natAbs ≤ R := by
  simp [rad, Finset.sup_le_iff]

theorem rad_eq_norm (x : Site d) : (rad x : ℝ) = ‖x‖ := by
  rw [Pi.norm_def, rad]
  change (((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ≥0) : ℝ) = _
  congr 1
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder (fun n : ℕ => (n : ℝ≥0))
    (fun _ _ h => Nat.cast_le.mpr h) (by change ((0 : ℕ) : ℝ≥0) = 0; simp)]
  simp [Function.comp_def, NNReal.natCast_natAbs]

theorem mem_box_iff (x y : Site d) (R : ℕ) :
    y ∈ box x R ↔ ‖y - x‖ ≤ (R : ℝ) := by
  change rad (y-x) ≤ R ↔ _
  rw [← rad_eq_norm]
  exact_mod_cast Iff.rfl

end WP2.ModelChecks

namespace WP2.FaceMass
open MeasureTheory Set
open scoped BigOperators Classical

def finiteBox {d : ℕ} (x : Site d) (r : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun j => Finset.Icc (x j - r) (x j + r)

@[simp] theorem mem_finiteBox {d : ℕ} (x y : Site d) (r : ℕ) :
    y ∈ finiteBox x r ↔ y ∈ box x r := by
  change _ ↔ rad (y-x) ≤ r
  simp only [finiteBox, Fintype.mem_piFinset, Finset.mem_Icc, ModelChecks.rad_le_iff, Pi.sub_apply]
  apply forall_congr' fun j => ?_
  omega

-- Copied from MSF/FaceMass.lean.
@[simp] theorem coe_finiteBox {d : ℕ} (x : Site d) (r : ℕ) :
    (finiteBox x r : Set (Site d)) = box x r := Set.ext fun y => mem_finiteBox x y r

theorem card_finiteBox {d : ℕ} (x : Site d) (r : ℕ) :
    (finiteBox x r).card = (2*r+1)^d := by
  simp only [finiteBox, Fintype.card_piFinset, Int.card_Icc]
  have h (j : Fin d) : (x j + (r : ℤ) + 1 - (x j - r)).toNat = 2*r+1 := by omega
  simp [h]


/-- Copied verbatim from the older development (FaceMass), for result 26. -/
private theorem kernel_three_halves_rows {d : ℕ} (hd : 6 < d) :
    ∃ J : ℝ, 0 < J ∧ ∀ (S : Finset (Site d)) (z : Site d),
      ∑ x ∈ S, k (z-x) ^ (3/2 : ℝ) ≤ J := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let r : ℝ := (2 - d) * (3/2) / d
  have hd₆ : (6 : ℝ) < d := by exact_mod_cast hd
  have hr : r < -1 := (div_lt_iff₀ hd').mpr (by linarith)
  let g (j : ℤ) : ℝ := (1 + (j.natAbs : ℝ)) ^ r
  have hg (j : ℤ) : 0 ≤ g j := Real.rpow_nonneg (by positivity) _
  have hs : Summable g := by
    have hn := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hr)
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [g, add_comm] using hn
  let J := (∑' j, g j) ^ d
  have hJ : 0 ≤ J := pow_nonneg (tsum_nonneg hg) _
  refine ⟨J + 1, by linarith, fun S z => ?_⟩
  have hcoord (x : Site d) : k x ^ (3/2 : ℝ) ≤ ∏ i, g (x i) := calc
    _ = ((1 + (rad x : ℝ)) ^ r) ^ d := by
      rw [k, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      exact (div_mul_cancel₀ _ hd'.ne').symm
    _ = ∏ _i : Fin d, (1 + (rad x : ℝ)) ^ r := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (by
        gcongr
        exact (ModelChecks.rad_le_iff x _).mp le_rfl i) (by linarith)
  have hsum (U : Finset (Site d)) : ∑ x ∈ U, k x ^ (3/2 : ℝ) ≤ J := by
    let T (i : Fin d) := U.image (fun x => x i)
    have hUT : U ⊆ Fintype.piFinset T := fun x hx =>
      Fintype.mem_piFinset.mpr fun _ => Finset.mem_image_of_mem _ hx
    calc
      _ ≤ ∑ x ∈ U, ∏ i, g (x i) := Finset.sum_le_sum fun x _ => hcoord x
      _ ≤ ∑ x ∈ Fintype.piFinset T, ∏ i, g (x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hUT (fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _)
      _ = ∏ i, ∑ j ∈ T i, g j := (Finset.prod_univ_sum T (fun _ j => g j)).symm
      _ ≤ ∏ _i : Fin d, ∑' j, g j := Finset.prod_le_prod₀
        (fun _ _ => Finset.sum_nonneg fun _ _ => hg _)
        fun i _ => hs.sum_le_tsum (T i) (fun j _ => hg j)
      _ = J := by simp [J]
  have hrow := hsum (S.image (fun x => z-x))
  rw [Finset.sum_image (by intro x hx y hy h; exact sub_right_injective h)] at hrow
  linarith


end WP2.FaceMass

namespace WP2.PrefixAssembly
open Set MeasureTheory ProbabilityTheory Filter

theorem largeContact_factor_le_exp {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b)
    (ht : c + b < 1) (k : ℕ) :
    ((1 - (c+b)) / (1 - (c+b/2))) ^ k ≤ Real.exp (-b/2 * k) := by
  have hden : 0 < 1 - (c+b/2) := by linarith
  have hquot : (1 - (c+b)) / (1 - (c+b/2)) ≤ 1 - b/2 := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hb.le hc, sq_nonneg b]
  have hbase : (1 - (c+b)) / (1 - (c+b/2)) ≤ Real.exp (-b/2) :=
    hquot.trans (by linarith [Real.add_one_le_exp (-b/2)])
  calc
    _ ≤ (Real.exp (-b/2)) ^ k := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr ht.le) hden.le) hbase _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end WP2.PrefixAssembly

namespace WP2.SlabCore

open MeasureTheory Set
open scoped BigOperators Classical

/-- At scale `t`, an energy budget `A*t` on at least `δ*t` vertices retains
at least half the vertices at row threshold `2*A/δ`. -/
theorem half_rows_of_energy {ι : Type*} (V : Finset ι) (K : ι → ι → ℝ)
    {A δ t : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hK : ∀ x ∈ V, ∀ y ∈ V, 0 ≤ K x y)
    (hsize : δ * t ≤ (V.card : ℝ)) (henergy : ∑ x ∈ V, ∑ y ∈ V, K x y ≤ A * t) :
    ∃ T ⊆ V, V.card ≤ 2 * T.card ∧ ∀ x ∈ T, ∑ y ∈ V, K x y ≤ 2 * A / δ := by
  classical
  let row (x : ι) := ∑ y ∈ V, K x y
  let M := 2 * A / δ
  let T := V.filter (fun x => row x ≤ M)
  have hTV : T ⊆ V := Finset.filter_subset _ _
  have hM : 0 < M := by dsimp [M]; positivity
  have hbad : ((V \ T).card : ℝ) * M ≤ A * t := calc
    ((V \ T).card : ℝ) * M = ∑ _x ∈ V \ T, M := by simp
    _ ≤ ∑ x ∈ V \ T, row x := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hxV, hxT⟩ := Finset.mem_sdiff.mp hx
      exact le_of_lt (lt_of_not_ge fun h => hxT (Finset.mem_filter.mpr ⟨hxV, h⟩))
    _ ≤ ∑ x ∈ V, row x := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun x hx _ => Finset.sum_nonneg (hK x hx))
    _ ≤ A * t := henergy
  have htwice : 2 * ((V \ T).card : ℝ) ≤ (V.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hM).mp
    calc
      2 * ((V \ T).card : ℝ) * M ≤ 2 * (A * t) := by linarith
      _ = δ * t * M := by dsimp [M]; field_simp
      _ ≤ (V.card : ℝ) * M := mul_le_mul_of_nonneg_right hsize hM.le
  have hnat : 2 * (V \ T).card ≤ V.card := by exact_mod_cast htwice
  have hpartition := Finset.card_sdiff_add_card_eq_card hTV
  exact ⟨T, hTV, by omega, fun x hx => (Finset.mem_filter.mp hx).2⟩

end WP2.SlabCore

namespace WP2.PrefixCore
open MeasureTheory Set
open scoped Classical BigOperators

-- Copied from MSF/PrefixCore.lean.
/-- The lattice sites of the paper's finite box. -/
def boxSites (d R : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ))

-- Copied from MSF/PrefixCore.lean.
@[simp] theorem coe_boxSites (d R : ℕ) : (boxSites d R : Set (Site d)) = box 0 R := by
  ext x
  change x ∈ Finset.Icc (fun _ => -(R : ℤ)) (fun _ => (R : ℤ)) ↔ rad (x - 0) ≤ R
  rw [sub_zero, rad, Finset.mem_Icc, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_const]
  change (∀ i, -(R : ℤ) ≤ x i) ∧ (∀ i, x i ≤ (R : ℤ)) ↔ ∀ i, (x i).natAbs ≤ R
  simp only [← Int.ofNat_le, Int.natCast_natAbs, abs_le, forall_and]

end WP2.PrefixCore

namespace WP2.PointwiseWiring
open Set MeasureTheory Filter
open scoped BigOperators Classical
open WP2.PrefixCore (boxSites)

-- Copied from MSF/PointwiseWiring.lean.
/-- Number of lattice sites in the closed sup-norm box. -/
theorem boxSites_card (d r : ℕ) : (boxSites d r).card = (2*r+1)^d := by
  unfold boxSites
  rw [Pi.card_Icc]
  simp only [Int.card_Icc]
  have h : ((r : ℤ) + 1 + r).toNat = 2 * r + 1 := by omega
  simp [h]

end WP2.PointwiseWiring

namespace WP2.AbsorbAssembly
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal Topology

variable {d : ℕ}

-- Copied from MSF/AbsorbAssembly.lean.
private def shellRadius (x : Site d) : ℕ := rad x + 1

-- Copied from MSF/AbsorbAssembly.lean.
private def shellCount (d : ℕ) : ℝ := (2 * d * 2^(d-1) : ℕ)

-- Copied from MSF/AbsorbAssembly.lean.
private theorem shellRadius_pos (x : Site d) : 0 < shellRadius x := Nat.succ_pos _

-- Copied from MSF/AbsorbAssembly.lean.
open PrefixCore (boxSites) in
private theorem count_layer (hd : 1 ≤ d) (S : Finset (Site d)) (t : ℕ) (ht : 0 < t) :
    ((S.filter (fun z => shellRadius z = t)).card : ℝ) ≤ shellCount d * (t : ℝ)^(d-1) := by
  classical
  have memB (z : Site d) (j : ℕ) : z ∈ boxSites d j ↔ rad z ≤ j := by
    change z ∈ (boxSites d j : Set _) ↔ _
    rw [PrefixCore.coe_boxSites]
    change rad (z-0) ≤ j ↔ _
    rw [sub_zero]
  have bd : (S.filter (fun z => shellRadius z = t)).card ≤ 2*d*(2*t)^(d-1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    cases j with
    | zero =>
      have sub : S.filter (fun z => shellRadius z = 1) ⊆ boxSites d 0 := by
        intro z hz
        apply (memB ..).2
        have h := (Finset.mem_filter.mp hz).2
        simpa [shellRadius] using h
      have h := (Finset.card_le_card sub).trans_eq (PointwiseWiring.boxSites_card d 0)
      simp at h
      exact h.trans (show 0 < 2*d*(2*1)^(d-1) by positivity)
    | succ j =>
      have mono : boxSites d j ⊆ boxSites d (j+1) := fun z hz =>
        (memB ..).2 (((memB ..).1 hz).trans j.le_succ)
      have sub : S.filter (fun z => shellRadius z = j+1+1) ⊆
          boxSites d (j+1) \ boxSites d j := by
        intro z hz
        have h := (Finset.mem_filter.mp hz).2
        dsimp [shellRadius] at h
        exact Finset.mem_sdiff.mpr ⟨(memB ..).2 (by omega),fun h' => by
          have := (memB ..).1 h'; omega⟩
      have card := Finset.card_le_card sub
      rw [Finset.card_sdiff_of_subset mono, PointwiseWiring.boxSites_card,
        PointwiseWiring.boxSites_card] at card
      have diff : (2*(j+1)+1)^d - (2*j+1)^d ≤ 2*d*(2*j+3)^(d-1) := by
        grind [abs_pow_sub_pow_le (α := ℤ) (2*j+3) (2*j+1) d]
      exact (card.trans diff).trans (by gcongr; omega)
  simpa [shellCount,mul_pow,mul_assoc] using
    (show ((S.filter (fun z => shellRadius z = t)).card : ℝ) ≤ ((2*d*(2*t)^(d-1) : ℕ) : ℝ) by exact_mod_cast bd)

end WP2.AbsorbAssembly

namespace MSF.Sprinkling

open MeasureTheory ProbabilityTheory Set WP2
open scoped ENNReal

-- Copied from MSF/Sprinkling.lean.
/-- Upper threshold written in terms of a conditional sprinkling parameter. -/
def upperCut (c q : unitInterval) : unitInterval :=
  ⟨(c : ℝ) + (1 - c) * q,
    add_nonneg c.2.1 (mul_nonneg (sub_nonneg.mpr c.2.2) q.2.1),
    by nlinarith [mul_nonneg (sub_nonneg.mpr c.2.2) (sub_nonneg.mpr q.2.2)]⟩

-- Copied from MSF/Sprinkling.lean.
theorem le_upperCut (c q : unitInterval) : c ≤ upperCut c q := by
  change (c : ℝ) ≤ c + (1 - c) * q
  linarith [mul_nonneg (sub_nonneg.mpr c.2.2) q.2.1]

-- Copied from MSF/Sprinkling.lean.
private theorem mul_le_critical (c q : unitInterval) : c * q ≤ c := by
  change (c : ℝ) * q ≤ c
  nlinarith [mul_nonneg c.2.1 (sub_nonneg.mpr q.2.2)]

-- Copied from MSF/Sprinkling.lean.
/-- Critical indicator of a single uniform edge label. -/
def criticalBit (c u : unitInterval) : Bool := decide (u ≤ c)

-- Copied from MSF/Sprinkling.lean.
/-- The independent candidate bit, read at fraction `q` of whichever interval contains the label. -/
def sprinkleBit (c q u : unitInterval) : Bool :=
  decide (u ≤ c * q ∨ (c < u ∧ u ≤ upperCut c q))

-- Copied from MSF/Sprinkling.lean.
theorem measurable_criticalBit (c : unitInterval) : Measurable (criticalBit c) := by
  apply measurable_to_bool
  convert (measurableSet_Iic : MeasurableSet (Iic c)) using 1
  ext x
  simp [criticalBit]

-- Copied from MSF/Sprinkling.lean.
theorem measurable_sprinkleBit (c q : unitInterval) : Measurable (sprinkleBit c q) := by
  apply measurable_to_bool
  convert (measurableSet_Iic.union measurableSet_Ioc :
      MeasurableSet (Iic (c * q) ∪ Ioc c (upperCut c q))) using 1
  ext x
  simp [sprinkleBit]

-- Copied from MSF/Sprinkling.lean.
theorem measurable_bits (c q : unitInterval) :
    Measurable (fun u => (criticalBit c u, sprinkleBit c q u)) :=
  (measurable_criticalBit c).prodMk (measurable_sprinkleBit c q)

-- Copied from MSF/Sprinkling.lean.
/-- In critical/candidate order the four preimages are intervals of the label space. -/
private def bitCell (c q : unitInterval) : Bool → Bool → Set unitInterval
  | false, false => Ioi (upperCut c q)
  | false, true  => Ioc c (upperCut c q)
  | true, false  => Ioc (c * q) c
  | true, true   => Iic (c * q)

-- Copied from MSF/Sprinkling.lean.
private theorem bits_preimage_singleton (c q : unitInterval) (a s : Bool) :
    (fun u => (criticalBit c u, sprinkleBit c q u)) ⁻¹' {(a,s)} = bitCell c q a s := by
  ext u
  have h₁ := mul_le_critical c q
  have h₂ := le_upperCut c q
  cases a <;> cases s <;>
    simp [criticalBit, sprinkleBit, bitCell, Prod.mk.injEq] <;> grind

-- Copied from MSF/Sprinkling.lean.
/-- One uniform label produces independent Bernoulli critical and candidate bits. -/
theorem map_bits (c q : unitInterval) :
    (volume : Measure unitInterval).map (fun u => (criticalBit c u, sprinkleBit c q u)) =
      (bernoulliMeasure true false c).prod (bernoulliMeasure true false q) := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  rintro ⟨a,s⟩
  rw [map_measureReal_apply (measurable_bits c q) (measurableSet_singleton _),
    bits_preimage_singleton, ← singleton_prod_singleton, measureReal_prod_prod]
  have h₁ : 0 ≤ 1 - (upperCut c q : ℝ) := sub_nonneg.mpr (upperCut c q).2.2
  have h₂ : 0 ≤ (upperCut c q : ℝ) - c := sub_nonneg.mpr (le_upperCut c q)
  have h₃ : 0 ≤ (c : ℝ) - (c : ℝ) * q := sub_nonneg.mpr (mul_le_critical c q)
  have h₄ : 0 ≤ (c : ℝ) * q := mul_nonneg c.2.1 q.2.1
  cases a <;> cases s <;>
    simp [bitCell, measureReal_def, h₁, h₂, h₃, h₄, unitInterval.coe_symm_eq]
  all_goals try dsimp only [upperCut]
  all_goals ring

-- Copied from MSF/Sprinkling.lean.
theorem map_criticalBit (c : unitInterval) :
    (volume : Measure unitInterval).map (criticalBit c) = bernoulliMeasure true false c := by
  have h := congrArg (fun μ : Measure (Bool × Bool) => μ.map Prod.fst) (map_bits c c)
  simpa [Measure.map_map measurable_fst (measurable_bits c c), Function.comp_def] using h

end MSF.Sprinkling
