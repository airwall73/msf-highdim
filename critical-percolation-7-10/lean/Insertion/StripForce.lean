module

public import Insertion.StripPrune

@[expose] public section


/-! M14–M17, lines 1175–1205 and 1558–1575. Removing a vertex
can destroy a disjoint product only if it destroys one of the two
factors in the chosen witnesses. Price the two possibilities. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical

theorem hit_mono {F G : Witness.Family} (hp : F ⊆ G) (p : unitInterval) :
    hit p F ≤ hit p G := measureReal_mono (Witness.mono Set.univ hp)

theorem force_join {F G : Witness.Family} (z : Point) :
    occurs (needs (Witness.join F G) z) ⊆
      occurs (Witness.join (needs F z) G) ∪ occurs (Witness.join F (needs G z)) := by
  rintro w ⟨D,⟨⟨A,hA,B,hB,hd,rfl⟩,hn⟩,hw⟩
  have ha : (A:Config) ⊆ w := fun _ h => (hw (mem_union_left _ h)).1
  have hb : (B:Config) ⊆ w := fun _ h => (hw (mem_union_right _ h)).1
  by_cases he : off A {z} ∈ occurs F
  · refine .inr (joined_mem.mpr ⟨A,hA,B,⟨hB,?_⟩,hd,ha,hb⟩)
    rintro ⟨b,hb',ht⟩
    obtain ⟨a,ha',hs⟩ := he
    exact hn (joined_mem.mpr ⟨a,ha',b,hb',hd.mono (fun _ h => (hs h).1.1) (fun _ h => (ht h).1.1),
      fun _ h => ⟨mem_union_left _ (hs h).1.1,(hs h).1.2⟩,
      fun _ h => ⟨mem_union_right _ (ht h).1.1,(ht h).1.2⟩⟩)
  exact .inl (joined_mem.mpr ⟨A,⟨hA,he⟩,B,hB,hd,ha,hb⟩)

theorem force_reach {B : Config} {x y z : Point} :
    occurs (needs (reach B x y) z) ⊆ occurs (Witness.join (reach B x z) (reach B z y)) := by
  rintro w ⟨D,⟨⟨ht,hc⟩,hn⟩,hw⟩
  have hh : Through D {z} x y := by
    refine ⟨hc,.inr ?_⟩
    rintro ⟨a⟩
    obtain ⟨hs,ha⟩ := Tails.witness a
    exact hn ⟨_,⟨fun _ h => ht (hs h).1,ha⟩,fun _ h => ⟨hs h,Set.mem_univ _⟩⟩
  obtain ⟨u,rfl,A,E,hd,ha,he,hu,hv⟩ := Last.split_arm hh
  exact joined_mem.mpr ⟨_,⟨ha.trans ht,hu⟩,_,⟨he.trans ht,hv⟩,hd,
    fun _ h => (hw (ha h)).1,fun _ h => (hw (he h)).1⟩

structure MarkPrice where
  plain : ℝ
  marked : Point → ℝ

def prices (p : unitInterval) (F : Witness.Family) (c : MarkPrice) :=
  hit p F ≤ c.plain ∧ ∀ z, hit p (needs F z) ≤ c.marked z

def combine (c d : MarkPrice) : MarkPrice :=
  ⟨c.plain*d.plain,fun z => min (c.plain*d.plain)
    (c.marked z*d.plain + c.plain*d.marked z)⟩

def singleLine (p : unitInterval) (B : Config) (x y : Point) : MarkPrice :=
  ⟨restricted p B x y,fun z => restricted p B x z * restricted p B z y⟩

theorem prices.line (hb : (p:ℝ) ≤ 1/2) (B : Config) (x y : Point) :
    prices p (reach B x y) (singleLine p B x y) := by
  refine ⟨reach_le _ _ _ _,fun z => (measureReal_mono force_reach).trans ((bk hb _ _).trans ?_)⟩
  exact mul_le_mul (reach_le _ _ _ _) (reach_le _ _ _ _) (hit_nn _ _) (res_nn _ _ _ _)

theorem prices.product (hb : (p:ℝ) ≤ 1/2) {F G : Witness.Family} {c d : MarkPrice}
    (hf : prices p F c) (hg : prices p G d) :
    prices p (Witness.join F G) (combine c d) := by
  have hc := (hit_nn p F).trans hf.1
  have hn : hit p (Witness.join F G) ≤ c.plain*d.plain :=
    (bk hb F G).trans (mul_le_mul hf.1 hg.1 (hit_nn _ _) hc)
  refine ⟨hn,fun z => le_min ((hit_mono (fun _ h => h.1) p).trans hn) ?_⟩
  apply (measureReal_mono (force_join z)).trans
  apply (measureReal_union_le _ _).trans
  exact add_le_add ((bk hb _ _).trans (mul_le_mul (hf.2 z) hg.1 (hit_nn _ _)
    ((hit_nn _ _).trans (hf.2 z)))) ((bk hb _ _).trans
      (mul_le_mul hf.1 (hg.2 z) (hit_nn _ _) hc))

end C710.NoBLE.Directed.Spatial.Cut.Strip
