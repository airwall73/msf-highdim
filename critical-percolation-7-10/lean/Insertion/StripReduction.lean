module

public import Insertion.StripEnvelope
public import Insertion.StripBalance
public import Insertion.StripKernelOrder

@[expose] public section


/-! M14–M19, 1558–1575. Price the two residual first orders and
all four higher-order columns by products of connections. All limits
are taken on the physical side, so no summability of an iterated
majorant on unrestricted site sets is required. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Filter Topology

def rootProducts (p : unitInterval) (V : Finset Point) (n : ℕ) (y : Point) :=
  products p V (n+1) root 0 y

def directedProducts (p : unitInterval) (V : Finset Point) (n : ℕ) (i : Dir) (y : Point) :=
  products p V (n+1) (start i) (edge i) y +
    ∑ b ∈ V, upperLink p root 0 (rev i) 0 b * products p V n (incoming (rev i) 0) b y

theorem directed_products (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (V : Finset Point) (n : ℕ) (i : Dir) (y : Point) :
    directedCost p V n i y ≤ directedProducts p V n i y := by
  refine add_le_add (products_le hp hb _ _ _ _ _) (sum_le_sum fun b _ => ?_)
  have he := link_le hp hb root 0 (rev i) 0 b
  exact mul_le_mul he (products_le hp hb _ _ _ _ _) (propagate_nn _ _ _ _ _ _)
    ((link_nn _ _ _ _ _ _).trans he)

theorem physical_products (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (n : ℕ) (s : Finset Point) (i : Dir) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ V in atTop,
    (∑ x ∈ s, |(actual hp (n+1)).xi.fn x| * 1) < (∑ x ∈ s, rootProducts p V n x * 1) + δ ∧
    (∑ x ∈ s, |((actual hp (n+1)).directed i).fn x| * 1) <
      (∑ x ∈ s, directedProducts p V n i x * 1) + δ ∧
    (∑ x ∈ s, |(actual hp (n+1)).xi.fn x| * R x) < (∑ x ∈ s, rootProducts p V n x * R x) + δ ∧
    (∑ x ∈ s, |((actual hp (n+1)).directed i).fn x| * displaced i x) <
      (∑ x ∈ s, directedProducts p V n i x * displaced i x) + δ := by
  filter_upwards [finite_prices hp hb n s i hd] with V hV
  have ht {f g : Point → ℝ} (h : f ≤ g) (w : Point → ℝ) (hw : 0 ≤ w) :
      (∑ x ∈ s, f x*w x) + δ ≤ (∑ x ∈ s, g x*w x) + δ :=
    add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hw x)) le_rfl
  have hr : rootCost p V n ≤ rootProducts p V n := fun x => products_le hp hb _ _ _ _ _
  have hd' : directedCost p V n i ≤ directedProducts p V n i := directed_products hp hb V n i
  exact ⟨hV.1.trans_le (ht hr (fun _ => 1) (fun _ => zero_le_one)),
    hV.2.1.trans_le (ht hd' (fun _ => 1) (fun _ => zero_le_one)),
    hV.2.2.1.trans_le (ht hr R R_nn),
    hV.2.2.2.trans_le (ht hd' (displaced i) (fun _ => sq_nonneg _))⟩

def partialAway (p : unitInterval) (V : Finset Point) (y : Point) :=
  ∑ k ∈ indices V, awayCut p y k

def awayProducts (p : unitInterval) (V : Finset Point) (y : Point) :=
  ∑ i, ∑ u ∈ V, if u = 0 then 0 else ∑ b ∈ V,
    upperLink p root 0 i u b * lastCost p (tagged (incoming i u) b) y b

theorem partial_limit (hp : p < pc nnSteps) (y : Point) :
    Tendsto (fun V => partialAway p V y) atTop (𝓝 (away p y)) := by
  have hn (k) : 0 ≤ awayCut p y k ∧ awayCut p y k ≤ P p root k * X p (after root k) y := by
    have ht : 0 ≤ P p root k * X p (after root k) y :=
      mul_nonneg (weight_nonneg _ _ _ _ _) measureReal_nonneg
    unfold awayCut
    split <;> simp [ht]
  have hs := (future_sum hp 0 root y).of_nonneg_of_le (fun k => (hn k).1) (fun k => (hn k).2)
  refine box_limit indices (awayCut p y) (fun _ => awayCut p y) hs ?_
    (fun k => tendsto_const_nhds) (fun _ k => ⟨(hn k).1,le_rfl⟩)
  rintro ⟨i,u,C⟩
  filter_upwards [eventually_ge_atTop (insert u C)] with V hV
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨hV (mem_insert_self _ _),mem_powerset.mpr ((subset_insert _ _).trans hV)⟩⟩

theorem partial_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (V : Finset Point) (y : Point) :
    partialAway p V y ≤ awayProducts p V y := by
  simp only [partialAway,indices,sum_product,awayProducts,awayCut]
  refine sum_le_sum fun i _ => sum_le_sum fun u hu => ?_
  by_cases he : u = 0
  · simp [he]
  simp only [ite_eq_right he]
  have ht := pass_bond hp (dominate hp hb V 0 y) root_valid (Set.empty_subset _)
    (A:={0}) (by rw [coe_singleton]; rfl) i hu
  rw [sum_singleton] at ht
  exact ht.trans (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (link_le hp hb _ _ _ _ _)
    (propagate_nn p V 0 (incoming i u) b y))

theorem residual_products (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (s : Finset Point) (w : Point → ℝ) (hw : 0 ≤ w) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ V in atTop,
      (∑ y ∈ s, away p y * w y) < (∑ y ∈ s, awayProducts p V y * w y) + δ ∧
      (∑ y ∈ s, future p 1 (start firstDir) y * w y) <
        (∑ y ∈ s, products p V 1 (start firstDir) (edge firstDir) y * w y) + δ := by
  apply (approximate (partial_limit hp) (fun V _ => partial_le hp hb V) s w hw hd).and
  refine approximate (fun y => trunc_limit hp 1 (start firstDir) y) ?_ s w hw hd
  intro V _ y
  have ht := dominate hp hb V 1 y (start firstDir) (start_valid _) (Set.empty_subset _)
    {edge firstDir} (by rw [coe_singleton]; rfl)
  rw [sum_singleton] at ht
  exact ht.trans (products_le hp hb _ _ _ _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
