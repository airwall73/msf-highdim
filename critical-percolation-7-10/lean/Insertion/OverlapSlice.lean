module

public import Insertion.OverlapZero

@[expose] public section


/-! M14, lines 1558–1569. The part of the order-one stopped event
obtained by cutting a unit square at the initial vertex. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Plaquette

variable {a b : Dir} {w : Config} {A : Vert} {x y z : Point}

/-- If a path reaches the through set at its last vertex, it is stopped.
An earlier good cutting edge would force the prefix through the set. -/
theorem early_last (hx : x ∉ A) (hy : y ∈ A) (ha : Conn (off w A) x z)
    (he : s(z,y) ∈ w) : Early w A x y := by
  refine ⟨⟨(extend Set.sdiff_subset ha).trans (link he),.inr
    (fun h => stays h hx hy)⟩,fun t u h => ?_⟩
  have hz : z ∈ side w x t u := by
    by_contra hn
    have hb := (outside h.left h.right (show off w A ⊆ w from Set.sdiff_subset) hn ha).2.1
    exact h.good.2.elim hx
      (fun hh => hh (extend Set.sdiff_subset hb))
  have ht : s(z,y) = s(t,u) := by
    by_contra hn
    exact h.cuts (Reachable.trans hz (link ⟨he,hn⟩))
  rcases Sym2.eq_iff.mp ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.good.2.elim hx (fun hh => hh ha)
  exact h.right hz

def slice (p : unitInterval) (a : Dir) (y : Point) :=
  ∑' C, zeroCut p (rev a) C * X p (after root (rev a,0,C)) y

theorem slice_sum (hp : p < pc nnSteps) (a : Dir) (y : Point) :
    Summable fun C => zeroCut p (rev a) C * X p (after root (rev a,0,C)) y :=
  (Batch.extra hp a).stop_sum y

theorem slice_lower (hp : p < pc nnSteps) (h : Window p) (a : Dir)
    {K : Finset Bond} {S T : Finset Point} (hs : 0 ∈ S)
    (hk : ∀ e ∈ K, ∀ x ∈ e, x ∈ S) (hd : Disjoint S T) (hc : S.card*T.card ≤ 4)
    (he : (K : Config) ⊆ (graph nnSteps).edgeSet) (ha : edge a ∈ T)
    (hy : ∀ w ∈ opened K, Conn w 0 y)
    {v : ℝ} (hv : 0 ≤ v) (hx : ∀ C : Cluster, y ∈ C → Disjoint T C →
      v ≤ X p (after root (rev a,0,C)) y) :
    (p:ℝ) * ((p:ℝ)^K.card * (72/100)) * v ≤ slice p a y := by
  let F := fun C : Cluster => if y ∈ C ∧ Disjoint T C then
    closed ∅ {0} 0 0 (next (rev a) 0) C else ∅
  have sub (C) : F C ⊆ closed ∅ {0} 0 0 (next (rev a) 0) C := by
    unfold F; split <;> simp
  have hf (C) : MeasurableSet (F C) := by unfold F; split; exact closed_meas _ _ _ _ _ _; exact MeasurableSet.empty
  have hs' := disjoint_sum (f:=F) p hf (fun i j hij =>
    (closed_disjoint ∅ {0} 0 0 _ hij).mono (sub i) (sub j))
  have hu : (p:ℝ)^K.card * (72/100) ≤ (law p).real (⋃ C, F C) := by
    let E : Event := {w | w ∈ opened K ∧ ∀ t ∈ T, ¬Conn w 0 t}
    apply (external h he hs hk hd hc (E:=E) (fun _ h₁ h₂ => ⟨h₁,h₂⟩)).trans
    simp only [measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_finite hp 0] with w hw
    rintro ⟨h₁,h₂⟩
    have hg : Disjoint T hw.toFinset := Finset.disjoint_left.mpr fun t ht ht' =>
      h₂ t ht (hw.mem_toFinset.mp ht')
    apply Set.mem_iUnion.mpr
    refine ⟨hw.toFinset,?_⟩
    have hn : next (rev a) 0 = edge a := by simp [next]
    simp only [F,ite_eq_left (show y ∈ hw.toFinset ∧ Disjoint T hw.toFinset from ⟨hw.mem_toFinset.mpr (hy w h₁),hg⟩),hn]
    have he' : drop w 0 (edge a) = w := Set.Subset.antisymm Set.sdiff_subset
      fun e h' => ⟨h',fun e' => h₂ _ ha (link ((Set.mem_singleton_iff.mp e') ▸ h'))⟩
    exact ⟨by simp,hw.mem_toFinset.mpr (mem_openCluster_self _ _),
      fun hj => h₂ _ ha (hw.mem_toFinset.mp hj),
      by rw [side,Set.sdiff_empty,he',hw.coe_toFinset],early_self _⟩
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu p.property.1) hv).trans
  rw [← ((hs'.mul_left (p:ℝ)).mul_right v).tsum_eq]
  apply ((hs'.mul_left _).mul_right _).summable.tsum_le_tsum _ (slice_sum hp a y)
  intro C
  by_cases hb : y ∈ C ∧ Disjoint T C
  · simp only [F,ite_eq_left hb]
    exact mul_le_mul_of_nonneg_left (hx C hb.1 hb.2) (mul_nonneg p.property.1 measureReal_nonneg)
  simp only [F,ite_eq_right hb,measureReal_empty,mul_zero,zero_mul]
  exact mul_nonneg (weight_nonneg _ _ _ _ _) measureReal_nonneg

theorem slice_price (hp : p < pc nnSteps) (D : Finset Dir) (y : Point) :
    ∑ a ∈ D, slice p a y ≤ |(actual hp 1).xi.fn y| := by
  let f := fun k : Index => P p root k * X p (after root k) y
  have hf := (tree hp none 1).stop_sum y
  have ht : Summable f := by
    simpa only [Function.comp_def,tree,Batch.grow,Batch.singleton,one_mul] using!
      hf.comp_injective (i:=fun k : Index => ((),k)) (fun _ _ h => by simpa using h)
  have he : (tree hp none 1).stopAt y = ∑' k, f k := by
    change (∑' t : Unit × Index, 1 * P p root t.2 * X p (after root t.2) y) = _
    simp only [one_mul]
    exact (Equiv.uniqueProd Index Unit).tsum_eq f
  rw [abs_xi,he,show (unitAt 1).fn y = 0 by simp [unitAt,K.delta,atom],sub_zero]
  have hn (k) : 0 ≤ f k := mul_nonneg (weight_nonneg _ _ _ _ _) measureReal_nonneg
  rw [ht.tsum_prod]
  have ho : Function.Injective rev := Function.LeftInverse.injective (g:=rev) twice
  apply le_trans _ (ht.prod.sum_le_tsum (D.image rev) (fun i _ => tsum_nonneg fun q => hn (i,q)))
  rw [sum_image ho.injOn]
  refine sum_le_sum fun i _ => ?_
  have h' := ht.prod_factor (rev i)
  rw [h'.tsum_prod]
  exact h'.prod.le_tsum 0 (fun x _ => tsum_nonneg fun c => hn _)

end Plaquette

end C710.NoBLE.Directed.Spatial.Cut
