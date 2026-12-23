module

public import Insertion.ParityCosts

@[expose] public section


/-! Lines 450–456 and 491–506. Sum the positive diagram bounds by
parity. Keep both odd budgets for the two lower bootstrap functions. -/
noncomputable section
namespace C710.HKS

open Filter Topology Finset Lace Criterion Bootstrap Symbol
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}
  {a : ℕ → Site d → ℝ} {f : Site d → ℝ}

def weight (k : Frequency d) (x : Site d) : ℝ := 1-Real.cos (phase k x)

theorem weight_nonneg (k : Frequency d) (x : Site d) : 0 ≤ weight k x :=
  sub_nonneg.mpr (Real.cos_le_one _)

structure Row (S : Set (Site d)) (f : Site d → ℝ) (b v : ℝ) : Prop where
  mass : ∀ s : Finset (Site d), ∑ x ∈ s, f x ≤ b
  loss : ∀ k ∈ torusBox d, ∀ s : Finset (Site d),
    ∑ x ∈ s, f x * weight k x ≤ v*(1-stepSymbol S k)

/-- The four positive order estimates of lines 453–456, 491–498.
HKS (5.30)–(5.34) with the step-set replacements in (5.98), (5.115).
The parity costs start at orders 2 and 3 respectively. -/
structure Orders (S : Set (Site d)) (a : ℕ → Site d → ℝ) : Prop where
  zero : Row S (a 0) (Cost.B/2) (Cost.v₀/2)
  one : Row S (a 1) (Cost.C^2*Cost.r) Cost.first
  even : ∀ n, Row S (a (2*(n+1))) (Cost.C^2*Cost.r*Cost.ρ*(Cost.ρ^2)^n) (Cost.evenCost n)
  odd : ∀ n, Row S (a (2*(n+1)+1)) (Cost.C^2*Cost.r*Cost.ρ^2*(Cost.ρ^2)^n) (Cost.oddCost n)

theorem Row.mono {b v c u : ℝ} (h : Admissible S) (hne : S.Nonempty)
    (hr : Row S f b v) (hb : b ≤ c) (hv : v ≤ u) : Row S f c u :=
  ⟨fun s => (hr.mass s).trans hb,fun k hk s => (hr.loss k hk s).trans
    (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (abs_le.mp (step_abs_le h.finite hne k)).2))⟩

theorem cap {g : ℕ → ℝ} {c t : ℝ} (hs : Summable g)
    (h₀ : g 0 ≤ c) (ht : ∀ n : ℕ, g (n+1) ≤ t*(1/500)^n) :
    ∑' n, g n ≤ c+t*(500/499) := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/500) (by norm_num)
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs)]
  refine add_le_add h₀ ?_
  convert ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum ht (hg.mul_left t).summable using 1
  rw [(hg.mul_left t).tsum_eq]
  norm_num

theorem combine {b v c u : ℝ} (hn : ∀ n x, 0 ≤ a n x)
    (h₀ : Row S (a 0) b v) (hr : ∀ n : ℕ, Row S (a (n+1)) (c*(1/500)^n) (u*(1/500)^n)) :
    (∀ x, Summable fun n => a n x) ∧
    Row S (fun x => ∑' n, a n x) (b+c*(500/499)) (v+u*(500/499)) := by
  have hs (x) : Summable fun n => a n x := by
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun n => hn _ _) (fun n => ?_)
      ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/500) (by norm_num)).mul_left c).summable
    simpa using (hr n).mass {x}
  refine ⟨hs,fun s => ?_,fun k hk s => ?_⟩
  · have he := hasSum_sum (s := s) (f := fun x n => a n x) (fun x _ => (hs x).hasSum)
    rw [← he.tsum_eq]
    exact cap he.summable (h₀.mass s) (fun n => (hr n).mass s)
  · have he := hasSum_sum (s := s) (f := fun x n => a n x * weight k x)
      (fun x _ => (hs x).hasSum.mul_right (weight k x))
    rw [← he.tsum_eq]
    refine (cap (t := u*(1-stepSymbol S k)) he.summable (h₀.loss k hk s) ?_).trans
      (le_of_eq (by ring))
    exact fun n => ((hr n).loss k hk s).trans (le_of_eq (by ring))

/-- The first two bounds apply to the signed kernel. The two remaining
bounds charge the absolute value with a single split of 0.181. -/
structure Budget (S : Set (Site d)) (f : Site d → ℝ) : Prop where
  negative : Row S (fun x => -f x) (55/10000) (678/10000)
  absolute : Row S (fun x => |f x|) (7/1000) (174/1000)

theorem Orders.budget (h : Admissible S) (hne : S.Nonempty)
    (hn : ∀ n x, 0 ≤ a n x) (ha : Orders S a) : Budget S (kernel a) := by
  obtain ⟨hp,h0,_,h1,hv,hw,_⟩ := Cost.substitution
  obtain ⟨hs,he⟩ := combine (a := fun i => a (2*i)) (fun _ => hn _)
    (ha.zero.mono h hne h0 hv) (fun n => (ha.even n).mono h hne
      (Cost.tail_prices n).1 (Cost.tail_prices n).2.2.1)
  have oddMass (n : ℕ) : Cost.C^2*Cost.r*Cost.ρ^2*(Cost.ρ^2)^n ≤ 1/10^6*(1/500)^n := by
    have hu := mul_le_mul h1 hp (sq_nonneg _) (by norm_num)
    exact mul_le_mul (hu.trans (by norm_num))
      (pow_le_pow_left₀ (sq_nonneg _) (by linarith : Cost.ρ^2 ≤ 1/500) n)
      (by positivity) (by norm_num)
  obtain ⟨ht,ho⟩ := combine (a := fun i => a (2*i+1)) (fun _ => hn _)
    (ha.one.mono h hne h1 hw) (fun n => (ha.odd n).mono h hne
      (oddMass n) (Cost.tail_prices n).2.2.2)
  let E := fun x => ∑' i, a (2*i) x
  let O := fun x => ∑' i, a (2*i+1) x
  have hE (x) : 0 ≤ E x := tsum_nonneg fun _ => hn _ _
  have hO (x) : 0 ≤ O x := tsum_nonneg fun _ => hn _ _
  have hk (x) : kernel a x = E x - O x := by
    have hp : HasSum (fun i => signed a (2*i) x) (E x) := by
      simpa [signed,pow_mul,E] using (hs x).hasSum
    have hq : HasSum (fun i => signed a (2*i+1) x) (-O x) := by
      simpa [signed,pow_succ,pow_mul,O] using (ht x).hasSum.neg
    rw [sub_eq_add_neg]
    exact (HasSum.even_add_odd (f := fun i => signed a i x) hp hq).tsum_eq
  have hneg (x) : -kernel a x ≤ O x := by rw [hk]; linarith [hE x]
  have habs (x) : |kernel a x| ≤ E x + O x := by
    rw [hk]; exact abs_le.mpr (by constructor <;> linarith [hE x,hO x])
  have hplus : Row S (fun x => E x+O x)
      ((1235/10^6+58/10^6*(500/499))+(5394/10^6+1/10^6*(500/499)))
      ((30187/10^6+75820/10^6*(500/499))+(66473/10^6+1256/10^6*(500/499))) := by
    constructor
    · intro s
      rw [sum_add_distrib]
      exact add_le_add (he.mass s) (ho.mass s)
    intro k hm s
    simpa only [add_mul,sum_add_distrib,E,O] using add_le_add (he.loss k hm s) (ho.loss k hm s)
  have trans {f g : Site d → ℝ} {b v c u : ℝ} (hr : Row S g b v) (hle : ∀ x, f x ≤ g x)
      (hb : b ≤ c) (hv : v ≤ u) : Row S f c u := by
    have hu := hr.mono h hne hb hv
    exact ⟨fun s => (sum_le_sum fun x _ => hle x).trans (hu.mass s),fun k hm s =>
      (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hle x) (weight_nonneg k x)).trans
        (hu.loss k hm s)⟩
  exact ⟨trans ho hneg (by norm_num) (by norm_num),trans hplus habs (by norm_num) (by norm_num)⟩

end C710.HKS
