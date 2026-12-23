module

public import Insertion.OverlapSquare

@[expose] public section


/-! M13 and M23L, lines 1556 and 1584. A lower bound for the first
outgoing weight conditional on an intact square. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Plaquette
variable {a b : Dir}

def escapes (x y : Point) : Event := {w | Early w {0} 0 x ∧ ¬Conn w 0 y}

theorem exit_lower (hp : p < pc nnSteps) (i : Dir) (x : Point) :
    (p:ℝ)*(law p).real (escapes x (next i x)) ≤ (tree hp none 0).exitAt i x := by
  change _ ≤ (Batch.singleton p root).exitAt i x
  rw [Batch.single_exit]
  change _ ≤ ∑' C, weight ∅ {0} 0 p (i,x,C)
  rw [(mass_sum ∅ {0} 0 x p i).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ p.property.1
  simp only [measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_finite hp 0] with w h
  rintro ⟨hw,hn⟩
  let y := next i x
  have hy : y ∉ side w 0 x y := fun he => hn (extend Set.sdiff_subset he)
  have hx : x ∈ side w 0 x y :=
    extend (show w ⊆ drop w x y from fun e he => ⟨he,by
      rintro eq
      rw [Set.mem_singleton_iff.mp eq] at he
      exact hn (hw.1.1.trans (link he))⟩) hw.1.1
  have hf : (side w 0 x y).Finite := h.subset fun _ b => extend Set.sdiff_subset b
  apply Set.mem_iUnion.mpr
  refine ⟨hf.toFinset,by simp,?_,?_,?_,?_⟩
  · exact hf.mem_toFinset.mpr hx
  · exact fun he => hy (hf.mem_toFinset.mp he)
  · rw [Set.sdiff_empty]; exact hf.coe_toFinset.symm
  rw [Set.sdiff_empty]
  exact (early_drop hx hy).mpr hw

theorem protect (h : Window p) (k : b ∈ cross a) {x y : Point} (hy : y ∉ sites a b)
    (he : ∀ w ∈ opened (cycle a b), Early w {0} 0 x) :
    (p:ℝ)^4*(72/100) ≤ (law p).real (opened (cycle a b) ∩ escapes x y) := by
  rw [← four k]
  apply external h (valid a b) (S:=sites a b) (T:={y}) (by simp [sites]) (vertices a b)
    (by simpa using hy)
  · rw [card_singleton,mul_one]
    unfold sites
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  exact fun w hw hn => ⟨hw,he w hw,hn _ (by simp)⟩

theorem union_price (h : Window p) {F : Event} {D : Finset Dir} (hd : D ⊆ cross a)
    (hl : ∀ b ∈ D, (p:ℝ)^4*(72/100) ≤ (law p).real (opened (cycle a b) ∩ F))
    (hm : MeasurableSet F) :
    D.card * (555/10^8:ℝ) ≤ (law p).real F := by
  let G := fun b => opened (cycle a b) ∩ F
  have H (A : Finset Dir) (ha : A ⊆ D) :
      A.card * (555/10^8:ℝ) ≤ (law p).real (⋃ b ∈ A, G b) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert b A hb ih =>
      obtain ⟨hb',ha'⟩ := insert_subset_iff.mp ha
      have hc : (A.card:ℝ) ≤ 18 := by exact_mod_cast (card_le_card (ha'.trans hd)).trans_eq (card_cross a)
      have he : (law p).real (G b ∩ ⋃ c ∈ A, G c) ≤ 18 * (5315/100000:ℝ)^7 := by
        simp only [Set.inter_iUnion]
        apply (measureReal_biUnion_finset_le _ _).trans
        have hg (c) (hca : c ∈ A) : (law p).real (G b ∩ G c) ≤ (5315/100000:ℝ)^7 := by
          have hK : (↑(cycle a b ∪ cycle a c) : Config) ⊆ (graph nnSteps).edgeSet := by
            rw [coe_union]
            exact Set.union_subset (valid _ _) (valid _ _)
          apply (measureReal_mono (show G b ∩ G c ⊆ opened (cycle a b ∪ cycle a c) by
            rintro w ⟨⟨h₁,_⟩,h₂,_⟩
            exact fun _ e => (mem_union.mp e).elim (fun z => h₁ z) (fun z => h₂ z))).trans
          rw [open_prob hK,seven (hd hb') (hd (ha' hca)) (by rintro rfl; contradiction)]
          exact pow_le_pow_left₀ p.property.1 h.hi _
        apply (sum_le_sum hg).trans
        rw [sum_const,nsmul_eq_mul]
        gcongr
      have hu := measureReal_union_add_inter (μ:=law p) (s:=G b)
        (show MeasurableSet (⋃ c ∈ A, G c) from MeasurableSet.biUnion A.countable_toSet
          fun c _ => (local_open _).measurableSet_of_finset.inter hm) (measure_ne_top _ _) (measure_ne_top _ _)
      have ht : (5275/100000:ℝ)^4*(72/100) ≤ (law p).real (G b) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.lo _) (by norm_num)).trans (hl b hb')
      rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,show (⋃ c ∈ insert b A, G c) = G b ∪ ⋃ c ∈ A, G c by
        ext; simp only [Set.mem_iUnion,mem_insert,Set.mem_union]; grind]
      linarith only [ht,hu,he,ih ha']
  apply (H D (Subset.refl _)).trans
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)

theorem edge_union (h : Window p) {D : Finset Dir} (hd : D ⊆ cross a)
    {y : Point} (hy : ∀ b ∈ D, y ∉ sites a b) :
    D.card * (555/10^8:ℝ) ≤ (law p).real (escapes (edge a) y) :=
  union_price h hd (fun b hb => protect h (hd hb) (hy b hb) (fun _ => early_edge (hd hb)))
    ((early_meas _ _ _).and (conn_meas _ _).not).setOf

theorem off_side {i : Dir} (ha : i ≠ a) (k : b ∈ cross a) (hb : b ≠ rev i) :
    next i (edge a) ∉ sites a b := by
  have he : next i (edge a) ≠ 0 := sub_ne_zero.mpr (edge_inj.ne ha.symm)
  simp only [sites,mem_insert,mem_singleton]
  rintro (h|h|h|h)
  · exact he h
  · exact ne_zero i (sub_eq_self.mp h)
  · exact corner_edge (a:=a) (b:=rev b) (mem_filter.mpr ⟨mem_univ _,axes (b:=b) k⟩) i (by
      rw [corner,opposite,← sub_eq_add_neg,← h,next,sub_sub_cancel])
  · rw [next,sub_eq_add_neg,corner] at h
    exact hb (edge_inj ((add_left_cancel h).symm.trans (opposite i).symm))

theorem edge_exit (hp : p < pc nnSteps) (h : Window p) {i : Dir} (ha : i ≠ a) :
    (p:ℝ) * (93/10^6) ≤ (tree hp none 0).exitAt i (edge a) := by
  have hh := edge_union h (erase_subset (rev i) (cross a))
    (fun _ hb => off_side ha (mem_erase.mp hb).2 (mem_erase.mp hb).1)
  have hc : (17:ℝ) ≤ ((cross a).erase (rev i)).card := by
    exact_mod_cast (show 17 ≤ ((cross a).erase (rev i)).card by
      by_cases he : rev i ∈ cross a
      · rw [card_erase_of_mem he,card_cross]
      rw [erase_eq_of_notMem he,card_cross]; decide)
  exact (mul_le_mul_of_nonneg_left (by linarith only [hh,hc] :
    (93/10^6:ℝ) ≤ (law p).real (escapes (edge a) (next i (edge a)))) p.property.1).trans
      (exit_lower hp i _)

theorem corner_exit (hp : p < pc nnSteps) (h : Window p) (k : b ∈ cross a) {i : Dir}
    (ha : i ≠ a) (hb : i ≠ b) :
    (p:ℝ) * (55/10^7) ≤ (tree hp none 0).exitAt i (corner a b) := by
  have he : next i (corner a b) ∉ sites a b := by
    simp only [sites,mem_insert,mem_singleton,next]
    rintro (e|e|e|e)
    · exact corner_edge k _ (sub_eq_zero.mp e)
    · rw [corner,add_sub_assoc] at e
      exact edge_inj.ne hb.symm (sub_eq_zero.mp (add_eq_left.mp e))
    · rw [corner,add_comm,add_sub_assoc] at e
      exact edge_inj.ne ha.symm (sub_eq_zero.mp (add_eq_left.mp e))
    exact ne_zero i (sub_eq_self.mp e)
  have hl := (protect h k he (fun _ => early_corner k)).trans (measureReal_mono Set.inter_subset_right)
  have ht := pow_le_pow_left₀ (by norm_num) h.lo 4
  exact (mul_le_mul_of_nonneg_left (by linarith only [hl,ht] :
    (55/10^7:ℝ) ≤ (law p).real (escapes (corner a b) (next i (corner a b)))) p.property.1).trans
      (exit_lower hp i _)

theorem edge_zero (hp : p < pc nnSteps) (h : Window p) (a : Dir) :
    (999/10^7:ℝ) ≤ |(actual hp 0).xi.fn (edge a)| := by
  have ha : rev a ≠ a := by rcases a with ⟨u,i⟩; cases u <;> simp [rev]
  have hh := edge_union h (Subset.refl (cross a)) (fun b hb =>
    off_side ha hb (by rw [twice]; rintro rfl; exact axes hb rfl))
  rw [card_cross] at hh
  rw [abs_xi,show tree hp none 0 = Batch.singleton p root by rfl,Batch.single_stop]
  simp only [unitAt,ite_true,K.delta,atom,ite_eq_right (ne_zero a),sub_zero]
  exact (le_trans (by norm_num) hh).trans (measureReal_mono (by
    intro w hw; change Early (w \ ∅) _ _ _; rw [Set.sdiff_empty]; exact hw.1))

theorem corner_zero (hp : p < pc nnSteps) (h : Window p) (k : b ∈ cross a) :
    (77/10^7:ℝ) ≤ |(actual hp 0).xi.fn (corner a b)| := by
  rw [abs_xi,show tree hp none 0 = Batch.singleton p root by rfl,Batch.single_stop]
  simp only [unitAt,ite_true,K.delta,atom,ite_eq_right (corner_ne k),sub_zero]
  refine le_trans ?_ (measureReal_mono (μ:=law p)
    (show opened (cycle a b) ⊆ stop ∅ {0} 0 (corner a b) from ?_))
  · rw [open_prob (valid a b),four k]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.lo 4)
  intro w hw
  change Early (w \ ∅) _ _ _
  rw [Set.sdiff_empty]
  exact early_corner k hw

end Plaquette

end C710.NoBLE.Directed.Spatial.Cut
