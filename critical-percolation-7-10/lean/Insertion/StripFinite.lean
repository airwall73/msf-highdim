module

public import Insertion.StripSlice
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section


/-! M14–M19, lines 1558–1575. Truncate all cuts to a finite set
of sites. Both source sites and full clusters must fit. The limit
uses the summable physical history weights at fixed order. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Filter Topology
open scoped Classical

theorem box_limit {α : Type} (J : Finset Point → Finset α) (g : α → ℝ)
    (f : Finset Point → α → ℝ) (hs : Summable g)
    (hJ : ∀ k, ∀ᶠ V in atTop, k ∈ J V)
    (ht : ∀ k, Tendsto (fun V => f V k) atTop (𝓝 (g k)))
    (hb : ∀ V k, 0 ≤ f V k ∧ f V k ≤ g k) :
    Tendsto (fun V => ∑ k ∈ J V, f V k) atTop (𝓝 (∑' k, g k)) := by
  let F := fun V k => if k ∈ J V then f V k else 0
  have hl (k) : Tendsto (fun V => F V k) atTop (𝓝 (g k)) :=
    (ht k).congr' ((hJ k).mono fun V h => (ite_eq_left h).symm)
  have he (V) : (∑' k, F V k) = ∑ k ∈ J V, f V k := by
    rw [tsum_eq_sum (s:=J V) (fun k hk => ite_eq_right hk)]
    exact sum_congr rfl fun k hk => ite_eq_left hk
  simp_rw [← he]
  apply tendsto_tsum_of_dominated_convergence hs hl
  exact Eventually.of_forall fun V k => by
    obtain ⟨hn,hu⟩ := hb V k
    unfold F
    split
    · simpa [Real.norm_eq_abs,abs_of_nonneg hn] using hu
    simpa using hn.trans hu

def indices (V : Finset Point) : Finset Index := univ ×ˢ (V ×ˢ V.powerset)

def trunc (p : unitInterval) (V : Finset Point) : ℕ → Node → Point → ℝ
  | 0, q, y => X p q y
  | n+1, q, y => ∑ k ∈ indices V, P p q k * trunc p V n (after q k) y

theorem trunc_bounds (hp : p < pc nnSteps) (V : Finset Point) (n : ℕ) (q : Node) (y : Point) :
    0 ≤ trunc p V n q y ∧ trunc p V n q y ≤ future p n q y := by
  induction n generalizing q with
  | zero => exact ⟨measureReal_nonneg,le_rfl⟩
  | succ n ih =>
    rw [trunc,future]
    exact ⟨sum_nonneg (fun k _ => mul_nonneg (weight_nonneg _ _ _ _ _) (ih _).1),
      (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (ih (after q k)).2
        (show 0 ≤ P p q k from weight_nonneg _ _ _ _ _))).trans
        ((future_sum hp n q y).sum_le_tsum _ fun _ _ =>
          mul_nonneg (weight_nonneg _ _ _ _ _) (future_nn _ _ _ _))⟩

theorem trunc_limit (hp : p < pc nnSteps) (n : ℕ) (q : Node) (y : Point) :
    Tendsto (fun V => trunc p V n q y) atTop (𝓝 (future p n q y)) := by
  induction n generalizing q with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    simp only [trunc,future]
    refine box_limit indices _ _ (future_sum hp n q y) ?_
      (fun k => (ih (after q k)).const_mul _) ?_
    · rintro ⟨i,u,C⟩
      filter_upwards [eventually_ge_atTop (insert u C)] with V hV
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
        ⟨hV (mem_insert_self _ _),mem_powerset.mpr ((subset_insert _ _).trans hV)⟩⟩
    intro V k
    have hw : 0 ≤ P p q k := weight_nonneg _ _ _ _ _
    obtain ⟨hn,hu⟩ := trunc_bounds hp V n (after q k) y
    exact ⟨mul_nonneg hw hn,mul_le_mul_of_nonneg_left hu hw⟩

def truncExtra (p : unitInterval) (V : Finset Point) (n : ℕ) (i : Dir) (y : Point) :=
  ∑ C ∈ V.powerset, zeroCut p (rev i) C * trunc p V n (after root (rev i,0,C)) y

theorem extra_limit (hp : p < pc nnSteps) (n : ℕ) (i : Dir) (y : Point) :
    Tendsto (fun V => truncExtra p V n i y) atTop (𝓝 (slice hp n i y)) := by
  rw [slice_eq]
  refine box_limit powerset _ _ (history_sum hp n (Batch.extra hp i) y).summable
    (fun C => (eventually_ge_atTop C).mono fun _ h => mem_powerset.mpr h)
    (fun C => (trunc_limit hp n _ _).const_mul _) ?_
  intro V C
  have hw : 0 ≤ zeroCut p (rev i) C := weight_nonneg _ _ _ _ _
  obtain ⟨hn,hu⟩ := trunc_bounds hp V n (after root (rev i,0,C)) y
  exact ⟨mul_nonneg hw hn,mul_le_mul_of_nonneg_left hu hw⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
