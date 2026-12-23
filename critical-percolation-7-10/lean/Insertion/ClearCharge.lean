module

public import Insertion.ClearHome
public import Insertion.ClearRemote
public import Insertion.ClearSplit

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Combine the separate bounds by taking the larger of the two allowed locations. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

namespace Clear
open Local
open Toll (exchange)
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

theorem off_eq (j : Fin 6) (k l : ℝ) (hw : r ≠ w) :
    max (homeBill j r w k l) (remoteBill j r w k l) = bothSides j k l := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  simp only [bothSides,homeBill,remoteBill,homeOld,homeSplit,remotePath,remoteLoad,Arc.loadRate,
    Arc.regular,Arc.high,Arc.rareCost,Arc.size,Arc.previousBill,Arc.carried,Arc.branch,Arc.seed,
    Arc.first,Arc.second,front,firstSum,secondSum,ite_eq_right he,ite_eq_right hw]

theorem estimate (q : SpreadCost p A H k l) (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hg : g = r ∨ g = w) (hn : 0 ≤ H) (K Z : Finset Point) (B : Config) :
    visit p A (impulse p A H g K Z) B r w ≤
      if w = r then Arc.diag j k l else bothSides j k l := by
  by_cases he : w = r
  · apply (Arc.estimate q h hr ha hg hn K Z B).trans
    simp only [Arc.bound_eq,ite_eq_left he,le_refl]
  have hw := Ne.symm he
  rw [ite_eq_right he,← off_eq j k l hw]
  have hh := sum_nonneg (s:=univ) fun i _ =>
    arrive_pos (impulse_nonneg h hn A g K Z) p A B r w i
  have ht := sum_le_sum (s:=univ) fun i _ => Arc.collect q h ha hn r w g K Z B i
  rcases hg with hg|hg
  · apply le_trans _ (le_max_left _ _)
    have hs : ∑ i, arrive p A (impulse p A H g K Z) B r w i ≤
        20 * (1009/1000*Arc.loadRate j r w k l + homeOld j r w k l + homeSplit j r w k l/2) := by
      apply ht.trans
      have hne : g ≠ w := fun heq => hw (hg.symm.trans heq)
      have hc := old_sum (w:=w) h hr ha hg A q.k0 q.l0
      have hx := home_path q h hr ha hne (.inl hg) A (differences A A) (differences Z A)
      have hb := branch_total q hne (.inl hg) h hr ha hn K Z
      simp only [Arc.ticket,sum_add_distrib,← sum_div]
      linarith only [hc,hx,hb]
    exact (mul_le_mul h.rate hs hh (by norm_num)).trans_eq (by unfold homeBill zMax; ring)
  apply le_trans _ (le_max_right _ _)
  have hs : ∑ i, arrive p A (impulse p A H g K Z) B r w i ≤
      20 * (remotePath j r w k l + Arc.previousBill j r w k l + Arc.branch j r w k l/2) := by
    apply ht.trans
    have hc := Arc.old_sum (r:=r) h hr ha (.inr hg) A q.k0 q.l0
    have hx := path_sum q h hw ha hg A (differences A A) (differences Z A)
    have hb := Arc.branch_total (r:=r) q (.inr hg) h hr ha hn K Z
    simp only [Arc.ticket,sum_add_distrib,← sum_div]
    linarith only [hc,hx,hb]
  exact (mul_le_mul h.rate hs hh (by norm_num)).trans_eq (by unfold remoteBill zMax; ring)

end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
