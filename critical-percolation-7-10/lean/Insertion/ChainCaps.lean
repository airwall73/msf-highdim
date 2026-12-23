module

public import Insertion.ChainDirected

@[expose] public section


/-! M17–M19 (1571–1575). Scalar bounds for the two mass
entrances and the two anchored displacement entrances. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
variable {M D : ℝ} {A : Finset Point} {H F G : Feed}

structure MassCaps (p : unitInterval) (A : Finset Point) (H : Feed) (M : ℝ) : Prop where
  nn : 0 ≤ H
  price : 0 ≤ M
  same : ∀ i, stripCharge p A H i ≤ 42/1000 * M
  any : ∀ (B : Config) (u z : Point), (p:ℝ)*∑ i, arrive p A H B u z i ≤ 138/100 * M

def flatQuote (p : unitInterval) (hm : 0 ≤ M) : Quote p (138/100 * M) 0 0 :=
  ⟨fun _ => 0,le_rfl,fun _ => le_rfl,fun _ => by simp,by positivity⟩

theorem MassCaps.rows (hm : MassCaps p A H M) (h : Zone p j) (hw : pinned p j)
    (hz : 0 ∈ A) :
    transfer A (outgoing p) H ≤ M ∧ transfer A (directRow p) H ≤ 37/500*M := by
  have hg (a : Point) : admission p A H (flatQuote p hm.price) a := by
    intro B u z
    simpa only [Quote.atSite,flatQuote,mul_zero,add_zero] using hm.any B u z
  have hn := hm.price
  constructor
  · apply ((flatQuote p hn).initial h hz hm.nn (hg _)).trans
    have ht := sum_le_sum (s:=univ) fun i _ => hm.same i
    rw [sum_const,nsmul_eq_mul,dir_count] at ht
    unfold rootBill
    push_cast at ht
    linarith only [ht,hn]
  apply ((flatQuote p hn).directed h hw hz hm.nn (hg _)).trans
  unfold deletedBill bondBill insideBill
  linarith only [hm.same (rev firstDir),hn]

structure TraceCaps (p : unitInterval) (A : Finset Point) (F G : Feed) (D : ℝ) : Prop where
  nn : ∀ a, 0 ≤ combineCost a F G
  price : 0 ≤ D
  same : ∑ i, stripCharge p A (combineCost 0 F G) i ≤ 14/10 * D
  unit : stripCharge p A (combineCost east F G) (rev firstDir) ≤ 58/1000 * D
  any : ∃ q : Quote p (225/100 * D) (7/10 * D) (22/10 * D),
    ∀ a, admission p A (combineCost a F G) q a

theorem TraceCaps.rows (ht : TraceCaps p A F G D) (h : Zone p j) (hw : pinned p j)
    (hz : 0 ∈ A) :
    transfer A (outgoing p) (combineCost 0 F G) ≤ 2*D ∧
    transfer A (directRow p) (combineCost east F G) ≤ 37/500*2*D := by
  obtain ⟨q,ha⟩ := ht.any
  constructor
  · apply (q.initial h hz (ht.nn _) (ha _)).trans
    unfold rootBill
    linarith only [ht.same,ht.price]
  apply (q.directed h hw hz (ht.nn _) (ha _)).trans
  unfold deletedBill bondBill insideBill
  linarith only [ht.unit,ht.price]

theorem compare_caps (h : Zone p j) (hw : pinned p j) (hz : 0 ∈ A) {f : Profiles}
    (hc : localTest p j A f)
    (hm : MassCaps p A f.mass (Finite.Floor.base j))
    (hg : TraceCaps p A f.mass f.init (mark j))
    (ht : MassCaps p A f.slope (mark j)) : comparison p j A := by
  obtain ⟨a,b⟩ := hm.rows h hw hz
  obtain ⟨c,d⟩ := hg.rows h hw hz
  obtain ⟨e,g⟩ := ht.rows h hw hz
  exact ⟨f,hc,by simpa only [frontTest,one_mul] using And.intro a (And.intro c e),b,d,g⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
