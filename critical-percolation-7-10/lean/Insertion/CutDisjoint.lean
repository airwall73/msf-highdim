module

public import Insertion.CutAugment
public import Insertion.FirstPair
public import Insertion.CutDirectedZero

@[expose] public section


/-! M13, line 1556. Match the actual stopped root event with
two disjoint finite witnesses for connection, including the atom at zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Flow
open Classical

variable {x y : Point} {w : Config} {A B : Arcs}

theorem across {S : Vert} (h : 0 < flux A S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ (a,b) ∈ A := by
  by_contra! hn
  apply (not_le.mpr h)
  refine sum_nonpos fun t ht => ?_
  unfold changeAt flag
  split_ifs with ha hb <;> norm_num
  exact (hn _ _ ha hb ht).elim

theorem connect (h : ∀ S : Vert, x ∈ S → y ∉ S → 0 < flux A S) :
    Conn ↑(A.image bond) x y := by
  let S := openCluster (↑(A.image bond) : Config) x
  by_contra hy
  obtain ⟨a,b,ha,hb,he⟩ := across (h S (mem_openCluster_self _ _) hy)
  exact hb (Reachable.trans ha (link (Finset.mem_image.mpr ⟨(a,b),he,rfl⟩)))

theorem pair (h : Early w {x} x y) : w ∈ Tails.separated x y x y := by
  obtain ⟨F,hs,ho,hn⟩ := augment h
  have hh (S : Vert) (hx : x ∈ S) (hy : y ∉ S) : flux F S = 2 := by
    simp [hn,flag,hx,hy]
  obtain ⟨A,r⟩ := route_of_crossing (R:=fun t => t ∈ F) (x:=x) (y:=y)
    (fun S hx hy => across (by rw [hh S hx hy]; norm_num))
  have hi : A ⊆ F := fun _ ht => r.allowed _ ht
  have hc (G : Arcs) (hG : G ⊆ F) : (G.image bond : Config) ⊆ w := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact hs _ (hG ht)
  refine ⟨A.image bond,(F \ A).image bond,?_,hc _ hi,hc _ sdiff_subset,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro e he hg
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp he
    obtain ⟨⟨c,d⟩,hd,eq⟩ := mem_image.mp hg
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (mem_sdiff.mp hd).2 ha
    exact ho _ (hi ha) (mem_sdiff.mp hd).1
  · exact connect fun S hx hy => by simp [r.net,flag,hx,hy]
  apply connect
  intro S hx hy
  have hu : flux (F \ A) S + flux A S = flux F S := sum_sdiff hi
  rw [hh S hx hy,r.net] at hu
  simp [flag,hx,hy] at hu
  omega

theorem double_iff (w : Config) (y : Point) :
    Early w {0} 0 y ↔ w ∈ doubleEvent y := by
  refine ⟨pair,?_⟩
  rintro ⟨A,B,hd,ha,hb,hA,hB⟩
  refine ⟨⟨extend ha hA,.inl rfl⟩,fun u v g => ?_⟩
  apply g.cuts
  by_cases he : s(u,v) ∈ A
  · exact extend (r:=(B : Config)) (fun e h => ⟨hb h,fun eq =>
      Finset.disjoint_left.mp hd he (Set.mem_singleton_iff.mp eq ▸ h)⟩) hB
  exact extend (r:=(A : Config)) (fun e h => ⟨ha h,fun eq =>
    he (Set.mem_singleton_iff.mp eq ▸ h)⟩) hA

theorem root_eq (hp : p < pc nnSteps) (y : Point) (hy : y ≠ 0) :
    |(actual hp 0).xi.fn y| = (law p).real (doubleEvent y) := by
  rw [abs_xi]
  change (Batch.singleton p root).stopAt y - (unitAt 0).fn y = _
  rw [Batch.single_stop,show (unitAt 0).fn y = 0 by simp [unitAt,K.delta,atom,hy],sub_zero]
  apply congrArg ((law p).real)
  ext w
  change Early (w \ ∅) {0} 0 y ↔ _
  rw [Set.sdiff_empty,double_iff]

theorem half_bound (hp : p < pc nnSteps) (bk : Tails.ConnectionBK nnSteps p)
    (y : Point) (hy : y ≠ 0) :
    2 * ENNReal.ofReal |(actual hp 0).xi.fn y| ≤ (smeared nnSteps p y)^2 := by
  rw [root_eq hp y hy,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact HKS.Double.half nn bk hy

/-- A finite-set formulation of the two unpaid root estimates
at line 1556. The unit atom is omitted from both sums. -/
def DoublePrices (p : unitInterval) (j : Fin 6) : Prop :=
  ∀ s : Finset Point, 0 ∉ s →
    (∑ x ∈ s, (law p).real (doubleEvent x)) ≤ Finite.lowZero j 0 ∧
    (∑ x ∈ s, (law p).real (doubleEvent x)*euclidean x^2) ≤ Finite.lowZero j 2

theorem double_prices_iff (hp : p < pc nnSteps) :
    DoublePrices p j ↔ Charge (actual hp 0).xi (Finite.lowZero j 0) (Finite.lowZero j 2) := by
  have h₀ : |(actual hp 0).xi.fn 0| = 0 := by simp [abs_xi,at_zero,unitAt,K.delta,atom]
  have he (s : Finset Point) (hs : 0 ∉ s) :
      (∑ x ∈ s, |(actual hp 0).xi.fn x|) = ∑ x ∈ s, (law p).real (doubleEvent x) :=
    sum_congr rfl fun x hx => root_eq hp x (fun h => hs (h ▸ hx))
  have hf (s : Finset Point) (hs : 0 ∉ s) :
      (∑ x ∈ s, |(actual hp 0).xi.fn x| * euclidean x^2) =
      ∑ x ∈ s, (law p).real (doubleEvent x)*euclidean x^2 :=
    sum_congr rfl fun x hx => by rw [root_eq hp x (fun h => hs (h ▸ hx))]
  have erase_zero (s : Finset Point) (f : Point → ℝ) (hz : f 0 = 0) :
      ∑ x ∈ s, f x = ∑ x ∈ s.erase 0, f x := by
    apply (sum_subset (erase_subset _ _) ?_).symm
    intro x hx he
    by_cases h : x = 0
    · exact h.symm ▸ hz
    exact (he (mem_erase.mpr ⟨h,hx⟩)).elim
  constructor
  · intro H
    refine ⟨(actual hp 0).xi.sum.abs.tsum_le_of_sum_le ?_,?_⟩
    · intro s
      rw [erase_zero s (fun x => |(actual hp 0).xi.fn x|) h₀,he _ (notMem_erase _ _)]
      exact (H _ (notMem_erase _ _)).1
    intro s
    rw [erase_zero s (fun x => |(actual hp 0).xi.fn x| * euclidean x^2) (by simp [h₀]),hf _ (notMem_erase _ _)]
    exact (H _ (notMem_erase _ _)).2
  intro H s hs
  rw [← he _ hs,← hf _ hs]
  exact ⟨(((actual hp 0).xi.sum.abs).sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans H.size,
    H.trace s⟩

end Flow

end C710.NoBLE.Directed.Spatial.Cut
