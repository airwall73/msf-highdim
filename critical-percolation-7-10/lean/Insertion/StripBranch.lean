module

public import Insertion.StripForce

@[expose] public section


/-! M14–M17 (1175–1205 and 1558–1575). If a vertex is required
by a double event it suffices to mark one of the two interchangeable
arms. This avoids a factor of two in the attachment estimate. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical

theorem force_twin (a y z : Point) :
    occurs (needs (twin a y) z) ⊆
      occurs (Witness.join (needs (reach ∅ a y) z) (reach ∅ a y)) := by
  rintro w ⟨D,⟨hD,hn⟩,hw⟩
  obtain ⟨A,B,hd,hA,hB,h₁,h₂⟩ := Flow.pair hD
  have ha : A ∈ reach ∅ a y := ⟨by simp,h₁⟩
  have hb : B ∈ reach ∅ a y := ⟨by simp,h₂⟩
  have hs : (A:Config) ⊆ w := fun _ h => (hw (hA h)).1
  have ht : (B:Config) ⊆ w := fun _ h => (hw (hB h)).1
  by_cases he : off A {z} ∈ occurs (reach ∅ a y)
  · refine joined_mem.mpr ⟨B,⟨hb,?_⟩,A,ha,hd.symm,ht,hs⟩
    rintro ⟨b,⟨_,hc⟩,hu⟩
    obtain ⟨c,⟨_,hg⟩,hv⟩ := he
    have hd' : Disjoint c b := hd.mono (fun _ h => (hv h).1.1) (fun _ h => (hu h).1.1)
    apply hn
    refine ⟨_,two_paths hd' hg hc,?_⟩
    intro e h
    refine ⟨?_,Set.mem_univ _⟩
    rcases mem_union.mp h with h|h
    · exact ⟨hA (hv h).1.1,(hv h).1.2⟩
    exact ⟨hB (hu h).1.1,(hu h).1.2⟩
  exact joined_mem.mpr ⟨A,⟨ha,he⟩,B,hb,hd,hs,ht⟩

def twinLine (p : unitInterval) (a u : Point) : MarkPrice :=
  ⟨X p root (u-a),fun z => min (X p root (u-a))
    (restricted p ∅ a z * restricted p ∅ z u * restricted p ∅ a u)⟩

theorem prices.double (hb : (p:ℝ) ≤ 1/2) (a u : Point) :
    prices p (twin a u) (twinLine p a u) := by
  have he : hit p (twin a u) ≤ X p root (u-a) := by
    rw [← Gate.recenter]
    refine measureReal_mono ?_
    rintro w ⟨D,h,ht⟩
    exact Gate.monotone h (fun _ hh => (ht hh).1)
  refine ⟨he,fun z => le_min ((hit_mono (fun _ h => h.1) p).trans he)
    ((measureReal_mono (force_twin a u z)).trans ((bk hb _ _).trans ?_))⟩
  have ht := (prices.line hb ∅ a u).2 z
  exact mul_le_mul ht (reach_le _ _ _ _) (hit_nn _ _) ((hit_nn _ _).trans ht)

def commonLine (p : unitInterval) (q : Node) (a u : Point) :=
  combine (singleLine p q.block q.origin a) (twinLine p a u)

def splitLine (p : unitInterval) (q : Node) (u a v : Point) :=
  let r := singleLine p q.block
  combine (r q.origin v) (combine (combine (r v a) (r a u)) (r v u))

theorem prices.common (hb : (p:ℝ) ≤ 1/2) (q : Node) (a u : Point) :
    prices p (meeting q a u) (commonLine p q a u) :=
  prices.product hb (prices.line hb _ _ _) (prices.double hb _ _)

theorem prices.split (hb : (p:ℝ) ≤ 1/2) (q : Node) (u a v : Point) :
    prices p (fork q u a v) (splitLine p q u a v) := by
  have hr := prices.line hb q.block
  exact prices.product hb (hr _ _) (prices.product hb
    (prices.product hb (hr _ _) (hr _ _)) (hr _ _))

end C710.NoBLE.Directed.Spatial.Cut.Strip
