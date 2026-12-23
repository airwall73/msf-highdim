module

public import Insertion.ChainSeed

@[expose] public section


/-! M17–M19 (1159–1205, 1571–1575). Three ways of pricing
a new mark. A previous vertex needs no attachment path. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open Filter Topology
variable {A : Finset Point} {H : Feed} {s d c : ℝ}

def previous (p : unitInterval) (A : Finset Point) (H : Feed) (u r : Point) :=
  (p:ℝ)*∑ i, ∑ b ∈ A, if b = r ∧ b ≠ next i u then H i u b else 0

structure Response (p : unitInterval) (A : Finset Point) (H : Feed) (s d c : ℝ) : Prop where
  nn : 0 ≤ H
  sp : 0 ≤ s
  dp : 0 ≤ d
  cp : 0 ≤ c
  same : ∀ B u, (p:ℝ)*∑ i, arrive p A H B u u i ≤ s
  other : ∀ B u z, z ≠ u → (p:ℝ)*∑ i, arrive p A H B u z i ≤ d
  old : ∀ u r, previous p A H u r ≤ c

theorem self_res (p : unitInterval) (B : Config) (x : Point) : restricted p B x x = 1 := by
  rw [restricted,show {w : Config | Conn (w \ B) x x} = Set.univ from
    Set.eq_univ_of_forall fun _ => Reachable.rfl,probReal_univ]

theorem previous_le (hn : 0 ≤ H) (p : unitInterval) (A : Finset Point) (u r : Point) :
    previous p A H u r ≤ (p:ℝ)*∑ i, arrive p A H ∅ u r i := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun b _ => ?_) p.property.1
  split
  · rename_i he
    rw [ite_eq_right he.2,he.1,self_res,one_mul]
  split
  · exact le_rfl
  exact mul_nonneg (res_nn _ _ _ _) (hn _ _ _)

theorem leg_response (h : Zone p j) (hw : pinned p j) {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (A : Finset Point) :
    Response p A (legPair p m t) (samePair j m t)
      (max (samePair j m t) (offPair j m t)) (max (samePair j m t) (offPair j m t)) := by
  have he (B : Config) (u : Point) : (p:ℝ)*∑ i, arrive p A (legPair p m t) B u u i ≤
      samePair j m t := by
    rw [mul_sum]
    have hh := sum_le_sum (s:=univ) fun i _ => legPair_same h hw hm ht A B u i
    rw [sum_const,nsmul_eq_mul,dir_count] at hh
    exact hh.trans_eq (by ring)
  have hh := legPair_nn p hm ht
  have hs : 0 ≤ samePair j m t := by
    refine le_trans ?_ (he ∅ 0)
    refine mul_nonneg p.property.1 (sum_nonneg fun i _ => sum_nonneg fun b _ => ?_)
    split
    · exact le_rfl
    exact mul_nonneg (res_nn _ _ _ _) (hh _ _ _)
  have hd := hs.trans (le_max_left _ (offPair j m t))
  exact ⟨hh,hs,hd,hd,he,fun B u z _ => legPair_any h hw hm ht A B u z,
    fun u r => (previous_le hh p A u r).trans (legPair_any h hw hm ht A ∅ u r)⟩

def perVisit (s d : ℝ) (u z : Point) := if z = u then s else d

theorem Response.visit (hh : Response p A H s d c) (B : Config) (u z : Point) :
    (p:ℝ) * ∑ i, arrive p A H B u z i ≤ perVisit s d u z := by
  rw [perVisit]
  split
  · subst z
    exact hh.same _ _
  exact hh.other _ _ _ (by assumption)

def useLine (p : unitInterval) (A : Finset Point) (H : Feed)
    (q : Node) (u : Point) (e : MarkPrice) :=
  ∑ i, ∑ b ∈ A, if b = next i u then 0 else (p:ℝ) * charged p e q (next i u) b * H i u b

def viaPoint (p : unitInterval) (q : Node) (u : Point) (e : MarkPrice) (i : Dir) (b z : Point) :=
  pointPrice e q.origin z *
    (if b = next i u then 0 else restricted p (q.block ∪ touch {next i u}) z b)

theorem via_sum (h : Zone p j) (q : Node) (u : Point) {e : MarkPrice}
    {F : Witness.Family} (he : prices p F e) (i : Dir) (b : Point) :
    Summable (viaPoint p q u e i b) := by
  unfold viaPoint
  by_cases hb : b = next i u
  · simp [hb]
  simp only [ite_eq_right hb]
  exact (tau_shift h.sub b).1.of_nonneg_of_le
    (fun z => mul_nonneg ((hit_nn _ _).trans (he.point _ _)) (res_nn _ _ _ _))
    fun z => (mul_le_of_le_one_left (res_nn _ _ _ _) (min_le_left _ _)).trans
      ((res_tau p _ _ _).trans (measureReal_mono fun _ hh => Reachable.symm hh))

end C710.NoBLE.Directed.Spatial.Cut.Strip
