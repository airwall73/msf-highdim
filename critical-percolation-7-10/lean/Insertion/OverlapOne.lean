module

public import Insertion.OverlapSlice

@[expose] public section


/-! M14, lines 1558–1569. Two different orientations contribute at a
square corner. At a neighbour there are eighteen different first cuts. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Plaquette
variable {a b : Dir}

theorem card_two (x y : Point) : ({x,y} : Finset Point).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem open_away {x y : Point} {w : Config} (hx : x ≠ 0) (hy : y ≠ 0) (e : s(x,y) ∈ w) :
    s(x,y) ∈ off w {0} := ⟨e,fun h => by simpa [Sym2.mem_iff,hx.symm,hy.symm] using (touch_one _ _).mp h⟩

theorem via (p : unitInterval) (a : Dir) (C : Cluster) (y : Point) :
    X p (after root (rev a,0,C)) y =
    (law p).real {w | Early (off w {0}) (C : Vert) (edge a) y} := by
  simp only [X,after,root,next,opposite,sub_neg_eq_add,zero_add,Set.union_empty]
  rfl

theorem corner_part (hp : p < pc nnSteps) (h : Window p) (k : b ∈ cross a) :
    (385/10^8:ℝ) ≤ slice p a (corner a b) := by
  let K : Finset Bond := {s(0,edge b),s(edge b,corner a b)}
  have hk : K.card = 2 := by simp [K,card_insert_of_notMem,(ne_zero _).symm,(corner_ne k).symm]
  refine le_trans ?_ (slice_lower hp h a (K:=K) (S:={0,edge b,corner a b}) (T:={edge a})
    (by simp) ?_ ?_ ?_ ?_ (by simp) ?_ p.property.1 ?_)
  · rw [hk]
    have he := pow_le_pow_left₀ (by norm_num) h.lo 4
    nlinarith only [he]
  · intro e he
    simp only [K,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl <;> intro x hx <;> rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp
  · simp [ne_zero,diff k,(corner_edge k _).symm]
  · rw [card_singleton,mul_one]
    exact (card_insert_le _ _).trans ((Nat.succ_le_succ (card_two _ _)).trans (by decide))
  · apply Set.Subset.trans _ (valid a b)
    simp [K,cycle,ringSet,Set.subset_def]
  · exact fun w hw => (link (x:=0) (y:=edge b) (hw (by simp [K]))).trans (link (hw (by simp [K])))
  intro C hc hd
  rw [via]
  have ha : edge a ∉ C := Finset.disjoint_left.mp hd (by simp)
  have H := open_prob (K:={s(edge a,corner a b)}) (by
    rw [coe_singleton]; exact Set.singleton_subset_iff.mpr (near b (edge a))) p
  rw [card_singleton,pow_one] at H
  apply H.symm.trans_le
  refine measureReal_mono ?_
  intro w hw
  exact early_last ha hc .rfl (open_away (ne_zero _) (corner_ne k) (hw (by simp)))

theorem corner_one (hp : p < pc nnSteps) (h : Window p) (k : b ∈ cross a) :
    (77/10^7:ℝ) ≤ |(actual hp 1).xi.fn (corner a b)| := by
  apply le_trans _ (slice_price hp {a,b} _)
  have he := corner_part hp h (swap k)
  rw [show corner b a = corner a b from add_comm _ _] at he
  rw [sum_pair (show a ≠ b from fun hh => axes k (congrArg Prod.snd hh))]
  linarith only [he,corner_part hp h k]

theorem edge_part (hp : p < pc nnSteps) (h : Window p) (k : b ∈ cross a) :
    (555/10^8:ℝ) ≤ slice p b (edge a) := by
  let K : Finset Bond := {s(0,edge a)}
  refine le_trans ?_ (slice_lower hp h b (K:=K) (S:={0,edge a}) (T:={edge b,corner a b})
    (by simp) ?_ ?_ (Nat.mul_le_mul (card_two _ _) (card_two _ _)) ?_ (by simp) ?_
    (sq_nonneg (p:ℝ)) ?_)
  · rw [show K.card = 1 from card_singleton _,pow_one]
    have he := pow_le_pow_left₀ (by norm_num) h.lo 4
    nlinarith only [he]
  · intro e he x hx
    obtain rfl := mem_singleton.mp he
    rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp
  · simp [ne_zero,(diff k).symm,corner_edge k,corner_ne k]
  · rw [show K = {s(0,edge a)} from rfl,coe_singleton,Set.singleton_subset_iff]; simpa using near a 0
  · exact fun _ hw => link (hw (by simp [K]))
  intro C hc hd
  rw [via]
  have hb : edge b ∉ C := Finset.disjoint_left.mp hd (by simp)
  have hn : corner a b ∉ C := Finset.disjoint_left.mp hd (by simp)
  let L : Finset Bond := {s(edge b,corner a b),s(corner a b,edge a)}
  have hl : L.card = 2 := by simp [L,card_insert_of_notMem,(diff k).symm,(corner_edge k _).symm]
  have hs : (L : Config) ⊆ (graph nnSteps).edgeSet :=
    Set.Subset.trans (by simp [L,cycle,ringSet,Set.subset_def]) (valid a b)
  have H := open_prob hs p
  rw [hl] at H
  apply H.symm.trans_le
  refine measureReal_mono ?_
  intro w hw
  refine early_last hb hc (z:=corner a b) (link ⟨open_away (ne_zero _) (corner_ne k)
    (hw (by simp [L])),?_⟩) (open_away (corner_ne k) (ne_zero _) (hw (by simp [L])))
  rintro ⟨x,hx,g⟩
  rcases Sym2.mem_iff.mp g with rfl|rfl
  · exact hb hx
  exact hn hx

theorem edge_one (hp : p < pc nnSteps) (h : Window p) (a : Dir) :
    (999/10^7:ℝ) ≤ |(actual hp 1).xi.fn (edge a)| := by
  apply le_trans _ (slice_price hp (cross a) _)
  apply le_trans _ (sum_le_sum (s:=cross a) fun _ k => edge_part hp h k)
  norm_num [card_cross]

end Plaquette

end C710.NoBLE.Directed.Spatial.Cut
